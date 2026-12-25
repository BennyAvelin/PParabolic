/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.EpsilonYoung
import PParabolic.Existence.Rothe.Variational.EulerDual
import PParabolic.Equation.Operator.FluxLpContinuity
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialForwardSmoothCutoffIdentity
import PParabolic.Comparison.DifferenceEnergy.VectorSections
public import PParabolic.Comparison.DifferenceEnergy.LpSections
public import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonFutureGradientIdentities
import PParabolic.Comparison.DifferenceEnergy.SourceLpAverages
public import PParabolic.Capacity.Infrastructure.Necessity.FiniteCubeUnionHeightTestParent
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardRieszComposition
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardGradient
import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialConstructedTerminalCutoff
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity
open Wiener.Comparison Wiener.LocalEnergy.Weak

private theorem height_comparison_actual_contact_and_collars
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let U := PParabolic.Capacity.continuation d
    let C : Fin N → Set (PParabolic.Space n) := fun j =>
      Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
    (∀ j z, z ∈ C j ×ˢ Ioc (s j) (T j) →
      POne z = 1 ∧ PLambda z = lambda ∧ lambda * POne z - PLambda z = 0) ∧
    ∃ μOne μLambda : Measure U,
      IsLocallyFiniteMeasure μOne ∧ μOne.Regular ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne G ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne G φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne G φ.val z) = ∫ z : U, φ.val z.val ∂μOne) ∧
      IsLocallyFiniteMeasure μLambda ∧ μLambda.Regular ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda G ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda G φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda G φ.val z) = ∫ z : U, φ.val z.val ∂μLambda) ∧
      μOne (Subtype.val ⁻¹' d.compactSet) < ∞ ∧
      μLambda (Subtype.val ⁻¹' d.compactSet) < ∞ ∧
      (∀ j, μOne (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0 ∧
        μLambda (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0) ∧
      Tendsto (fun h : ℝ => μOne (⋃ j : Fin N, Subtype.val ⁻¹'
        (C j ×ˢ Icc (T j-2*h) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun h : ℝ => μLambda (⋃ j : Fin N, Subtype.val ⁻¹'
        (C j ×ˢ Icc (T j-2*h) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  classical
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  have hKOne : dOne.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) := hK
  have hKLambda : dLambda.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) := hK
  have hcOne := (PParabolic.Capacity.Internal.Necessity.finite_cube_union_potential_contact_terminal_mass hn p (Or.inr hp)
    dOne N x0 r s T hr hst hKOne).2.2.1
  have hcLambda := (PParabolic.Capacity.Internal.Necessity.finite_cube_union_potential_contact_terminal_mass hn p (Or.inr hp)
    dLambda N x0 r s T hr hst hKLambda).2.2.1
  obtain ⟨μOne,h1loc,h1reg,h1rep,h1top,h1finite,_h1unique,_h1collar,h1all⟩ :=
    PParabolic.Capacity.Internal.Necessity.finite_cube_union_actual_terminal_collar hn p (Or.inr hp) dOne N x0 r s T hr hst hKOne
  obtain ⟨μLambda,hLloc,hLreg,hLrep,hLtop,hLfinite,_hLunique,_hLcollar,hLall⟩ :=
    PParabolic.Capacity.Internal.Necessity.finite_cube_union_actual_terminal_collar hn p (Or.inr hp) dLambda N x0 r s T hr hst hKLambda
  refine ⟨?_, μOne, μLambda, h1loc,h1reg,?_,hLloc,hLreg,?_,?_,?_,?_,?_,?_⟩
  · intro j z hz
    have h1 := congrArg EReal.toReal (hcOne j z hz)
    have hL := congrArg EReal.toReal (hcLambda j z hz)
    simp only [dOne,dLambda,EReal.toReal_coe] at h1 hL
    exact ⟨h1,hL,by rw [h1,hL]; ring⟩
  · exact h1rep
  · exact hLrep
  · exact h1finite
  · exact hLfinite
  · exact fun j => ⟨h1top j,hLtop j⟩
  · exact h1all
  · exact hLall

private theorem forward_average_zero_until_exp_tail
    (f : ℝ → ℝ) (τ b t T M : ℝ) (hτ : 0 < τ) (hbt : b < t) (htT : t ≤ T)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi b)))
    (hbound : ∀ u ∈ Ioi b, |f u| ≤ M)
    (hzero : ∀ u ∈ Ioc t T, f u = 0) :
    |τ⁻¹ * ∫ u in Ioi t, f u * Real.exp ((t-u)/τ)| ≤
      M * Real.exp ((t-T)/τ) := by
  have hweighted := PParabolic.Capacity.Internal.Necessity.integrableOn_weighted_future_of_bounded hτ hf hbound
  have hi : IntegrableOn (fun u => f u * Real.exp ((t-u)/τ)) (Ioi t) := by
    have h := (hweighted.mono_set (Ioi_subset_Ioi hbt.le)).const_mul (Real.exp (t/τ))
    have heq : (fun u => f u * Real.exp ((t-u)/τ)) =
        (fun u => Real.exp (t/τ) * (f u * Real.exp (-u/τ))) := by
      funext u
      rw [show (t-u)/τ = t/τ + (-u/τ) by ring, Real.exp_add]
      ring
    rw [heq]
    exact h
  have hsplit : (∫ u in Ioi t, f u * Real.exp ((t-u)/τ)) =
      ∫ u in Ioi T, f u * Real.exp ((t-u)/τ) := by
    have hu := setIntegral_union (f := fun u => f u * Real.exp ((t-u)/τ))
      (s := Ioc t T) (t := Ioi T) (by
        apply disjoint_left.mpr
        intro u hu hv
        exact (not_lt_of_ge hu.2) hv) measurableSet_Ioi
      (hi.mono_set (by intro u hu; exact hu.1))
      (hi.mono_set (by intro u hu; exact htT.trans_lt hu))
    rw [Ioc_union_Ioi_eq_Ioi htT] at hu
    have hz : (∫ u in Ioc t T, f u * Real.exp ((t-u)/τ)) = 0 := by
      calc
        _ = ∫ _ in Ioc t T, (0 : ℝ) := setIntegral_congr_fun measurableSet_Ioc (fun u hu => by simp [hzero u hu])
        _ = 0 := integral_zero _ _
    linarith
  have heq : (∫ u in Ioi T, f u * Real.exp ((t-u)/τ)) =
      Real.exp ((t-T)/τ) * ∫ u in Ioi T, f u * Real.exp ((T-u)/τ) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    simp only
    have he : (t-T)/τ + (T-u)/τ = (t-u)/τ := by ring
    rw [← he, Real.exp_add]
    ring
  have havg := PParabolic.Capacity.Internal.Necessity.forward_exponential_average_abs_le hτ hf hbound (hbt.trans_le htT)
  rw [hsplit,heq]
  have hfactor : τ⁻¹ * (Real.exp ((t-T)/τ) * ∫ u in Ioi T,
      f u * Real.exp ((T-u)/τ)) =
      Real.exp ((t-T)/τ) * (τ⁻¹ * ∫ u in Ioi T, f u * Real.exp ((T-u)/τ)) := by ring
  rw [hfactor,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left havg (Real.exp_pos _).le).trans_eq (mul_comm _ _)

private theorem height_comparison_actual_forward_average_off_top
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    ∀ (τ δ : ℝ), 0 < τ → 0 ≤ δ → ∀ j x,
      x ∈ Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) →
      ∀ t ∈ Icc (s j) (T j-δ),
        |τ⁻¹ * ∫ u in Ioi t, q (x,u) * Real.exp ((t-u)/τ)| ≤
          lambda * Real.exp (-δ/τ) := by
  classical
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  have hcontact := (height_comparison_actual_contact_and_collars hn p hp d lambda hlambda
    N x0 r s T hr hst hK).1
  have hbound := PParabolic.Capacity.Internal.Necessity.compactPotential_height_difference_pointwise_bound hn p hp d lambda hlambda
  intro τ δ hτ hδ j x hx t ht
  have hxK : (x,s j) ∈ d.compactSet := by
    rw [hK]
    exact mem_iUnion.mpr ⟨j,hx,le_rfl,(hst j).le⟩
  have hxball : x ∈ PParabolic.euclideanBall d.radius := (d.subset hxK).1
  have hb : d.bottom < t := lt_of_lt_of_le (d.subset hxK).2.1 ht.1
  have hf : AEStronglyMeasurable (fun u : ℝ => q (x,u)) (volume.restrict (Ioi d.bottom)) := by
    have hm : Measurable (fun u : ℝ => (x,u)) := measurable_const.prodMk measurable_id
    have h1 := (PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_measurable p dOne).comp hm
    have hL := (PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_measurable p dLambda).comp hm
    exact ((h1.const_mul lambda).sub hL).aestronglyMeasurable
  have hqbound : ∀ u ∈ Ioi d.bottom, |q (x,u)| ≤ lambda := by
    intro u hu
    exact hbound (x,u) ⟨hxball,hu⟩
  have hzero : ∀ u ∈ Ioc t (T j), q (x,u) = 0 := by
    intro u hu
    have h := hcontact j (x,u) ⟨hx,lt_of_le_of_lt ht.1 hu.1,hu.2⟩
    exact h.2.2
  have htT : t ≤ T j := by linarith [ht.2]
  have htail := forward_average_zero_until_exp_tail (fun u => q (x,u)) τ d.bottom t (T j)
    lambda hτ hb htT hf hqbound hzero
  have hexp : Real.exp ((t-T j)/τ) ≤ Real.exp (-δ/τ) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_div_iff_of_pos_right hτ).mpr
    linarith [ht.2]
  exact htail.trans (mul_le_mul_of_nonneg_left hexp hlambda.1.le)
private theorem forward_exponential_tail_tendsto_zero (δ M : ℝ) (hδ : 0 < δ) :
    Tendsto (fun τ : ℝ => M * Real.exp (-δ/τ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hi : Tendsto (fun τ : ℝ => δ * τ⁻¹) (𝓝[>] (0:ℝ)) atTop :=
    (tendsto_inv_nhdsGT_zero : Tendsto (fun τ : ℝ => τ⁻¹) (𝓝[>] (0:ℝ)) atTop).const_mul_atTop hδ
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hi).const_mul M
  simpa only [mul_zero, Function.comp_def, neg_div, div_eq_mul_inv, neg_mul] using he
private theorem height_comparison_forward_source_pairing_tendsto
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (μ : Measure (PParabolic.Capacity.continuation d)) (hreg : μ.Regular)
    (hsupp : μ.support ⊆ Subtype.val ⁻¹' d.compactSet)
    (hfinite : μ (Subtype.val ⁻¹' d.compactSet) < ∞)
    (htop : ∀ j, μ (Subtype.val ⁻¹'
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ ({T j} : Set ℝ))) = 0) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    Tendsto (fun τ : ℝ => ∫ z : PParabolic.Capacity.continuation d, τ⁻¹ * (∫ u in Ioi z.val.2,
      q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    ∀ w : PParabolic.Capacity.continuation d → ℝ, Measurable w → (∀ z, |w z| ≤ 1) →
      Tendsto (fun τ : ℝ => ∫ z : PParabolic.Capacity.continuation d, w z * (τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))) ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  classical
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let C : Fin N → Set (PParabolic.Space n) := fun j =>
    Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
  let K : Set (PParabolic.Capacity.continuation d) := Subtype.val ⁻¹' d.compactSet
  let E : Set (PParabolic.Capacity.continuation d) := ⋃ j : Fin N, Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))
  let avg : ℝ → PParabolic.Capacity.continuation d → ℝ := fun τ z =>
    τ⁻¹ * ∫ u in Ioi z.val.2, q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)
  let _ : μ.Regular := hreg
  have hsae : ∀ᵐ z ∂μ, z ∈ μ.support := μ.support_mem_ae_of_regular
  have hKae : ∀ᵐ z ∂μ, z ∈ K := hsae.mono (fun z hz => hsupp hz)
  have hre : μ.restrict K = μ := Measure.restrict_eq_self_of_ae_mem hKae
  have hμfin : μ univ < ∞ := by
    rw [← hre, Measure.restrict_apply MeasurableSet.univ]
    simpa only [univ_inter] using hfinite
  let _ : IsFiniteMeasure μ := ⟨hμfin⟩
  have hEzero : μ E = 0 := measure_iUnion_null htop
  have hnotE : ∀ᵐ z ∂μ, z ∉ E := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hEzero
  have hU := height_comparison_actual_forward_average_off_top hn p hp d lambda hlambda N x0 r s T hr hst hK
  have hM : ∀ τ > 0, ∀ z ∈ K, |avg τ z| ≤ lambda := by
    intro τ hτ z hz
    have hz' : z.val ∈ ⋃ j : Fin N, C j ×ˢ Icc (s j) (T j) := by
      change z.val ∈ d.compactSet at hz
      rw [hK] at hz
      exact hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz'
    have h := hU τ 0 hτ le_rfl j z.val.1 hj.1 z.val.2 (by simpa using hj.2)
    simpa [avg,q,dOne,dLambda] using h
  have hpoint : ∀ᵐ z ∂μ, Tendsto (fun τ => avg τ z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    filter_upwards [hKae,hnotE] with z hzK hzE
    have hz' : z.val ∈ ⋃ j : Fin N, C j ×ˢ Icc (s j) (T j) := by
      change z.val ∈ d.compactSet at hzK
      rw [hK] at hzK
      exact hzK
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz'
    have hne : z.val.2 ≠ T j := by
      intro he
      apply hzE
      exact mem_iUnion.mpr ⟨j,hj.1,he⟩
    have hδ : 0 < T j-z.val.2 := sub_pos.mpr (lt_of_le_of_ne hj.2.2 hne)
    have hbound : ∀ᶠ τ in 𝓝[>] (0:ℝ), ‖avg τ z‖ ≤ lambda * Real.exp (-(T j-z.val.2)/τ) := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have ht : z.val.2 ∈ Icc (s j) (T j-(T j-z.val.2)) := by constructor <;> linarith [hj.2.1]
      have h := hU τ (T j-z.val.2) hτ hδ.le j z.val.1 hj.1 z.val.2 ht
      simpa [avg,q,dOne,dLambda,Real.norm_eq_abs] using h
    have hz : Tendsto (fun τ : ℝ => ‖avg τ z‖) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (forward_exponential_tail_tendsto_zero (T j-z.val.2) lambda hδ)
        (Eventually.of_forall fun _ => norm_nonneg _) hbound
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hz
  have hmeas : ∀ᶠ τ in 𝓝[>] (0:ℝ), AEStronglyMeasurable (avg τ) μ := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hc := (PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_continuous_all_intervals hn p hp d
      lambda τ hlambda hτ N x0 r s T hr hK (fun _ => 1) continuous_const).1
    exact hc.domRestrict.measurable.aestronglyMeasurable
  have hdom : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ᵐ z ∂μ, ‖avg τ z‖ ≤ lambda := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    filter_upwards [hKae] with z hz
    simpa only [Real.norm_eq_abs] using hM τ hτ z hz
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (l := 𝓝[>] (0:ℝ)) (F := avg) (f := fun _ => (0:ℝ)) (fun _ => lambda)
    hmeas hdom (integrable_const lambda) hpoint
  refine ⟨?_, ?_⟩
  · simpa [avg,q,dOne,dLambda] using hlim
  · intro w hw hwbound
    have hm : ∀ᶠ τ in 𝓝[>] (0:ℝ), AEStronglyMeasurable (fun z => w z * avg τ z) μ :=
      hmeas.mono (fun _ ht => hw.aestronglyMeasurable.mul ht)
    have hd : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ᵐ z ∂μ, ‖w z * avg τ z‖ ≤ lambda := by
      filter_upwards [hdom] with τ hτ
      filter_upwards [hτ] with z hz
      rw [Real.norm_eq_abs, abs_mul]
      calc
        |w z| * |avg τ z| ≤ 1 * |avg τ z| :=
          mul_le_mul_of_nonneg_right (hwbound z) (abs_nonneg _)
        _ ≤ lambda := by simpa [Real.norm_eq_abs] using hz
    have hp' : ∀ᵐ z ∂μ, Tendsto (fun τ => w z * avg τ z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      filter_upwards [hpoint] with z hz
      simpa only [mul_zero] using hz.const_mul (w z)
    have hwlim := tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (l := 𝓝[>] (0:ℝ)) (F := fun τ z => w z * avg τ z) (f := fun _ => (0:ℝ))
      (fun _ => lambda) hm hd (integrable_const lambda) hp'
    simpa [avg,q,dOne,dLambda] using hwlim

private theorem height_comparison_actual_riesz_pairing_tendsto
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let U := PParabolic.Capacity.continuation d
    ∃ μOne μLambda : Measure U,
      IsLocallyFiniteMeasure μOne ∧ μOne.Regular ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne G ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne G φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne G φ.val z) = ∫ z : U, φ.val z.val ∂μOne) ∧
      IsLocallyFiniteMeasure μLambda ∧ μLambda.Regular ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda G ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda G φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda G φ.val z) = ∫ z : U, φ.val z.val ∂μLambda) ∧
      Tendsto (fun τ : ℝ => ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μOne) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun τ : ℝ => ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μLambda) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ w : U → ℝ, Measurable w → (∀ z, |w z| ≤ 1) →
        Tendsto (fun τ : ℝ => ∫ z : U, w z * (τ⁻¹ * (∫ u in Ioi z.val.2,
          q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))) ∂μOne) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
        Tendsto (fun τ : ℝ => ∫ z : U, w z * (τ⁻¹ * (∫ u in Ioi z.val.2,
          q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))) ∂μLambda) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  classical
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  have hKOne : dOne.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) := hK
  have hKLambda : dLambda.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) := hK
  obtain ⟨μOne,h1,_hu1⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_source_riesz_support_and_mass hn p hp dOne
  obtain ⟨μLambda,hL,_huL⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_source_riesz_support_and_mass hn p hp dLambda
  obtain ⟨ν1,_h1loc,_h1reg,_h1rep,h1top,_h1finite,h1uniq,_h1collar,_h1all⟩ :=
    PParabolic.Capacity.Internal.Necessity.finite_cube_union_actual_terminal_collar hn p (Or.inr hp) dOne N x0 r s T hr hst hKOne
  obtain ⟨νL,_hLloc,_hLreg,_hLrep,hLtop,_hLfinite,hLuniq,_hLcollar,_hLall⟩ :=
    PParabolic.Capacity.Internal.Necessity.finite_cube_union_actual_terminal_collar hn p (Or.inr hp) dLambda N x0 r s T hr hst hKLambda
  have heq1 : μOne = ν1 := h1uniq μOne h1.1 h1.2.1 h1.2.2.1
  have heqL : μLambda = νL := hLuniq μLambda hL.1 hL.2.1 hL.2.2.1
  have ht1 : ∀ j, μOne (Subtype.val ⁻¹'
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ ({T j} : Set ℝ))) = 0 := by
    rw [heq1]
    exact h1top
  have htL : ∀ j, μLambda (Subtype.val ⁻¹'
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ ({T j} : Set ℝ))) = 0 := by
    rw [heqL]
    exact hLtop
  refine ⟨μOne,μLambda,h1.1,h1.2.1,h1.2.2.1,hL.1,hL.2.1,hL.2.2.1,?_,?_,?_⟩
  · exact (height_comparison_forward_source_pairing_tendsto hn p hp d lambda hlambda N x0 r s T hr hst hK
      μOne h1.2.1 h1.2.2.2.2 h1.2.2.2.1 ht1).1
  · exact (height_comparison_forward_source_pairing_tendsto hn p hp d lambda hlambda N x0 r s T hr hst hK
      μLambda hL.2.1 hL.2.2.2.2 hL.2.2.2.1 htL).1
  · intro w hw hb
    exact ⟨(height_comparison_forward_source_pairing_tendsto hn p hp d lambda hlambda N x0 r s T hr hst hK
      μOne h1.2.1 h1.2.2.2.2 h1.2.2.2.1 ht1).2 w hw hb,
      (height_comparison_forward_source_pairing_tendsto hn p hp d lambda hlambda N x0 r s T hr hst hK
      μLambda hL.2.1 hL.2.2.2.2 hL.2.2.2.1 htL).2 w hw hb⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem forward_exponential_kernel_tail_mass (τ δ : ℝ) (hτ : 0 < τ) :
    τ⁻¹ * ∫ s in Ioi δ, Real.exp (-s/τ) = Real.exp (-δ/τ) := by
  have hm := PParabolic.Capacity.Internal.Necessity.forward_exponential_kernel_mass_one hτ δ
  have he : (∫ s in Ioi δ, Real.exp ((δ-s)/τ)) =
      Real.exp (δ/τ) * ∫ s in Ioi δ, Real.exp (-s/τ) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro s _
    simp only
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he] at hm
  have hp : Real.exp (δ/τ) ≠ 0 := (Real.exp_pos _).ne'
  have hinv : (Real.exp (δ/τ))⁻¹ = Real.exp (-δ/τ) := by
    rw [neg_div, Real.exp_neg]
  calc
    τ⁻¹ * ∫ s in Ioi δ, Real.exp (-s/τ) =
      (Real.exp (δ/τ))⁻¹ * (τ⁻¹ * (Real.exp (δ/τ) * ∫ s in Ioi δ, Real.exp (-s/τ))) := by
        field_simp
    _ = Real.exp (-δ/τ) := by rw [hm, mul_one, hinv]

private theorem forward_exponential_kernel_tail_tendsto (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun τ : ℝ => τ⁻¹ * ∫ s in Ioi δ, Real.exp (-s/τ))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := forward_exponential_tail_tendsto_zero δ 1 hδ
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  simpa using (forward_exponential_kernel_tail_mass τ δ hτ).symm
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener

theorem _root_.PParabolic.Capacity.Internal.Necessity.lintegral_eNorm_rpow_eq_eLpNorm_rpow
    {A X : Type*} [MeasurableSpace A] [NormedAddCommGroup X]
    {μ : Measure A} (p : PParabolic.Exponent) {f : A → X}
    (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, ‖f x‖ₑ ^ p.val ∂μ) = (eLpNorm f p.q μ) ^ p.val := by
  rw [eLpNorm_eq_eLpNorm' p.q_ne_zero p.q_lt_top.ne hf, p.q_toReal]
  exact lintegral_rpow_eNorm_eq_rpow_eLpNorm' p.pos

private theorem probability_average_energy_le
    {A B X : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure A) [SFinite μ] (ν : Measure B) [IsProbabilityMeasure ν]
    (p : PParabolic.Exponent) {F : A × B → X} (hF : AEStronglyMeasurable F (μ.prod ν)) :
    (∫⁻ t, ‖∫ s, F (t,s) ∂ν‖ₑ ^ p.val ∂μ) ≤
      ∫⁻ s, ∫⁻ t, ‖F (t,s)‖ₑ ^ p.val ∂μ ∂ν := by
  calc
    _ ≤ ∫⁻ t, ∫⁻ s, ‖F (t,s)‖ₑ ^ p.val ∂ν ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hF.prodMk_left] with t ht
      have hn : ‖∫ s, F (t,s) ∂ν‖ₑ ≤ eLpNorm (fun s => F (t,s)) p.q ν :=
        (eNorm_integral_le_lintegral_eNorm _).trans
          (lintegral_eNorm_le_eLpNorm_one.trans
            (eLpNorm_le_eLpNorm_of_exponent_le (show 1 ≤ p.q from Fact.out)))
      rw [PParabolic.Capacity.Internal.Necessity.lintegral_eNorm_rpow_eq_eLpNorm_rpow p ht]
      exact ENNReal.rpow_le_rpow hn p.pos.le
    _ = _ := lintegral_lintegral_swap (hF.enorm.pow_const _)
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener

private theorem probability_average_energy_near_far
    {A B X : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure A) [SFinite μ] (ν : Measure B) [IsProbabilityMeasure ν]
    (p : PParabolic.Exponent) {F : A × B → X} (hF : AEStronglyMeasurable F (μ.prod ν))
    (S : Set B) (hS : MeasurableSet S) (C M : ℝ≥0∞)
    (hglobal : ∀ s, (∫⁻ t, ‖F (t,s)‖ₑ ^ p.val ∂μ) ≤ M)
    (hnear : ∀ s ∉ S, (∫⁻ t, ‖F (t,s)‖ₑ ^ p.val ∂μ) ≤ C) :
    (∫⁻ t, ‖∫ s, F (t,s) ∂ν‖ₑ ^ p.val ∂μ) ≤ C + M * ν S := by
  calc
    _ ≤ ∫⁻ s, ∫⁻ t, ‖F (t,s)‖ₑ ^ p.val ∂μ ∂ν :=
      probability_average_energy_le μ ν p hF
    _ ≤ ∫⁻ s, C + S.indicator (fun _ => M) s ∂ν := by
      apply lintegral_mono
      intro s
      by_cases hs : s ∈ S
      · simpa only [indicator_of_mem hs] using (hglobal s).trans (le_add_left le_rfl)
      · simpa only [indicator_of_notMem hs, add_zero] using hnear s hs
    _ = C + M * ν S := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_indicator hS, lintegral_const]
      simp
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener

private theorem probability_averages_energy_tendsto_zero
    {A B X ι : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure A) [SFinite μ] (l : Filter ι)
    (ν : ι → Measure B) (hprob : ∀ᶠ i in l, IsProbabilityMeasure (ν i))
    (p : PParabolic.Exponent) (F : ι → A × B → X) (M : ℝ≥0∞) (hM : M ≠ ∞)
    (hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) (μ.prod (ν i)))
    (hglobal : ∀ᶠ i in l, ∀ s, (∫⁻ t, ‖F i (t,s)‖ₑ ^ p.val ∂μ) ≤ M)
    (hconcentration : ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Set B, MeasurableSet S ∧
      Tendsto (fun i => ν i S) l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ s ∉ S, (∫⁻ t, ‖F i (t,s)‖ₑ ^ p.val ∂μ) ≤ ε) :
    Tendsto (fun i => ∫⁻ t, ‖∫ s, F i (t,s) ∂(ν i)‖ₑ ^ p.val ∂μ) l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨S,hS,hfar,hnear⟩ := hconcentration (ε/2) (ENNReal.half_pos hε.ne')
  have hfar' : Tendsto (fun i => M * ν i S) l (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ((ENNReal.continuous_const_mul hM).continuousAt.tendsto.comp hfar)
  have hsmall : ∀ᶠ i in l, M * ν i S ≤ ε/2 :=
    ENNReal.tendsto_nhds_zero.mp hfar' (ε/2) (ENNReal.half_pos hε.ne')
  filter_upwards [hF,hglobal,hnear,hsmall,hprob] with i hi hiM hiC hiS hiProb
  let _ : IsProbabilityMeasure (ν i) := hiProb
  exact (probability_average_energy_near_far μ (ν i) p hi S hS (ε/2) M hiM hiC).trans
    (by simpa only [add_comm, ENNReal.add_halves] using add_le_add_left hiS (ε/2))
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener

private theorem probability_averages_eLpNorm_tendsto_zero
    {A B X ι : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure A) [SFinite μ] (l : Filter ι)
    (ν : ι → Measure B) (hprob : ∀ᶠ i in l, IsProbabilityMeasure (ν i))
    (p : PParabolic.Exponent) (F : ι → A × B → X) (M : ℝ≥0∞) (hM : M ≠ ∞)
    (hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) (μ.prod (ν i)))
    (hglobal : ∀ᶠ i in l, ∀ s, (∫⁻ t, ‖F i (t,s)‖ₑ ^ p.val ∂μ) ≤ M)
    (hconcentration : ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Set B, MeasurableSet S ∧
      Tendsto (fun i => ν i S) l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ s ∉ S, (∫⁻ t, ‖F i (t,s)‖ₑ ^ p.val ∂μ) ≤ ε) :
    Tendsto (fun i => eLpNorm (fun t => ∫ s, F i (t,s) ∂(ν i)) p.q μ) l (𝓝 0) := by
  have h := probability_averages_energy_tendsto_zero μ l ν hprob p F M hM hF hglobal hconcentration
  have hr := (ENNReal.continuous_rpow_const (y := 1/p.val)).continuousAt.tendsto.comp h
  simp only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr p.pos)] at hr
  apply hr.congr'
  filter_upwards [hF, hprob] with i hi hiProb
  let _ : IsProbabilityMeasure (ν i) := hiProb
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero p.q_lt_top.ne
    hi.integral_prod_right', p.q_toReal]
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem forward_exponential_probability_tail (τ : ℝ) (hτ : 0 < τ) :
    let k : ℝ → ℝ := (Ioi 0).indicator (fun s => τ⁻¹ * Real.exp (-s/τ))
    let ν : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (k s))
    IsProbabilityMeasure ν ∧ ν (Iic 0) = 0 ∧
      ∀ δ : ℝ, 0 ≤ δ → ν (Ioi δ) = ENNReal.ofReal (Real.exp (-δ/τ)) := by
  dsimp only
  let k : ℝ → ℝ := (Ioi 0).indicator (fun s => τ⁻¹ * Real.exp (-s/τ))
  let ν : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (k s))
  have hbase : IntegrableOn (fun s : ℝ => τ⁻¹ * Real.exp (-s/τ)) (Ioi 0) :=
    (PParabolic.Capacity.Internal.Necessity.integrableOn_exp_neg_div hτ 0).const_mul _
  have hk : Integrable k := (integrable_indicator_iff measurableSet_Ioi).mpr hbase
  have hn : ∀ s, 0 ≤ k s := by
    intro s
    by_cases hs : 0 < s
    · have hs' : s ∈ Ioi (0:ℝ) := hs
      simpa only [k, indicator_of_mem hs'] using mul_nonneg (inv_pos.mpr hτ).le (Real.exp_pos (-s/τ)).le
    · simp [k,hs]
  have hmass : (∫ s, k s) = 1 := by
    rw [show k = (Ioi 0).indicator (fun s => τ⁻¹ * Real.exp (-s/τ)) from rfl,
      integral_indicator measurableSet_Ioi, integral_const_mul]
    simpa using PParabolic.Capacity.Internal.Necessity.forward_exponential_kernel_mass_one hτ 0
  have hprob : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = volume.withDensity (fun s => ENNReal.ofReal (k s)) from rfl,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hk (Eventually.of_forall hn), hmass, ENNReal.ofReal_one]
  have hnegative : ν (Iic 0) = 0 := by
    rw [show ν = volume.withDensity (fun s => ENNReal.ofReal (k s)) from rfl,
      withDensity_apply _ measurableSet_Iic]
    calc
      _ = ∫⁻ _s in Iic (0:ℝ), (0 : ℝ≥0∞) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
        have hs' : s ∉ Ioi (0:ℝ) := not_lt_of_ge (show s ≤ 0 from hs)
        simp only [k, indicator_of_notMem hs', ENNReal.ofReal_zero]
      _ = 0 := lintegral_zero
  refine ⟨hprob,hnegative,?_⟩
  intro δ hδ
  change ν (Ioi δ) = _
  rw [show ν = volume.withDensity (fun s => ENNReal.ofReal (k s)) from rfl,
    withDensity_apply _ measurableSet_Ioi]
  have he : (∫⁻ s in Ioi δ, ENNReal.ofReal (k s)) =
      ∫⁻ s in Ioi δ, ENNReal.ofReal (τ⁻¹ * Real.exp (-s/τ)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [show k s = τ⁻¹ * Real.exp (-s/τ) from indicator_of_mem (lt_of_le_of_lt hδ hs) _]
  rw [he]
  have hi : IntegrableOn (fun s : ℝ => τ⁻¹ * Real.exp (-s/τ)) (Ioi δ) :=
    (PParabolic.Capacity.Internal.Necessity.integrableOn_exp_neg_div hτ δ).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall
    (fun s => mul_nonneg (inv_pos.mpr hτ).le (Real.exp_pos _).le))]
  rw [integral_const_mul, forward_exponential_kernel_tail_mass τ δ hτ]
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem forward_exponential_probability_concentrates (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun τ : ℝ => (volume.withDensity (fun s => ENNReal.ofReal
      ((Ioi 0).indicator (fun u => τ⁻¹ * Real.exp (-u/τ)) s))) (Ioo (-δ) δ)ᶜ)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have he := forward_exponential_tail_tendsto_zero (δ/2) 1 (by linarith)
  have htail : Tendsto (fun τ : ℝ => ENNReal.ofReal (Real.exp (-(δ/2)/τ)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc := ENNReal.continuous_ofReal.continuousAt.tendsto.comp he
    simpa only [Function.comp_def, one_mul, ENNReal.ofReal_zero] using hc
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail
  · exact Eventually.of_forall (fun _ => bot_le)
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    let ν : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal
      ((Ioi 0).indicator (fun u => τ⁻¹ * Real.exp (-u/τ)) s))
    have hneg : ν (Iic 0) = 0 := (forward_exponential_probability_tail τ hτ).2.1
    have ht : ν (Ioi (δ/2)) = ENNReal.ofReal (Real.exp (-(δ/2)/τ)) :=
      (forward_exponential_probability_tail τ hτ).2.2 (δ/2) (by linarith)
    have hsub : (Ioo (-δ) δ)ᶜ ⊆ Iic 0 ∪ Ioi (δ/2) := by
      intro s hs
      by_cases h : s ≤ 0
      · exact Or.inl h
      · right
        have hs' : ¬ (-δ < s ∧ s < δ) := hs
        change δ/2 < s
        have hs0 : 0 < s := lt_of_not_ge h
        have hds : δ ≤ s := le_of_not_gt (fun hsδ => hs' ⟨by linarith,hsδ⟩)
        linarith
    calc
      ν (Ioo (-δ) δ)ᶜ ≤ ν (Iic 0 ∪ Ioi (δ/2)) := measure_mono hsub
      _ ≤ ν (Iic 0) + ν (Ioi (δ/2)) := measure_union_le _ _
      _ = ENNReal.ofReal (Real.exp (-(δ/2)/τ)) := by rw [hneg,ht,zero_add]
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.time_translate_sub_aestronglyMeasurable
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X]
    (μ : Measure α) [SFinite μ] {f : α × ℝ → X}
    (hf : AEStronglyMeasurable f (μ.prod volume)) (s : ℝ) :
    AEStronglyMeasurable (fun z => f (z.1,z.2+s)-f z) (μ.prod volume) :=
  (hf.comp_measurePreserving
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving
      μ s)).sub hf

private theorem forward_exponential_translate_difference_tendsto
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure α) [SFinite μ] (p : PParabolic.Exponent) {f : α × ℝ → X}
    (hf : MemLp f p.q (μ.prod volume))
    (htranslate : Tendsto (fun s : ℝ => eLpNorm (fun z => f (z.1,z.2+s)-f z)
      p.q (μ.prod volume)) (𝓝 0) (𝓝 0))
    (hjoint : ∀ᶠ τ : ℝ in 𝓝[>] (0:ℝ), AEStronglyMeasurable
      (fun w : (α × ℝ) × ℝ => f (w.1.1,w.1.2+w.2)-f w.1)
      ((μ.prod volume).prod (volume.withDensity (fun s => ENNReal.ofReal
        ((Ioi 0).indicator (fun u => τ⁻¹ * Real.exp (-u/τ)) s))))) :
    Tendsto (fun τ : ℝ => eLpNorm (fun z : α × ℝ => ∫ s,
      f (z.1,z.2+s)-f z ∂(volume.withDensity (fun u => ENNReal.ofReal
        ((Ioi 0).indicator (fun v => τ⁻¹ * Real.exp (-v/τ)) u))))
      p.q (μ.prod volume)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let ν : ℝ → Measure ℝ := fun τ => volume.withDensity (fun s => ENNReal.ofReal
      ((Ioi 0).indicator (fun u => τ⁻¹ * Real.exp (-u/τ)) s))
  let F : ℝ → (α × ℝ) × ℝ → X := fun _ w => f (w.1.1,w.1.2+w.2)-f w.1
  let M : ℝ≥0∞ := (2 * eLpNorm f p.q (μ.prod volume)) ^ p.val
  have hM : M ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg p.pos.le
    (ENNReal.mul_ne_top (by norm_num) hf.eLpNorm_ne_top)
  have he (τ s : ℝ) : (∫⁻ z, ‖F τ (z,s)‖ₑ ^ p.val ∂(μ.prod volume)) =
      (eLpNorm (fun z => f (z.1,z.2+s)-f z) p.q (μ.prod volume)) ^ p.val :=
    PParabolic.Capacity.Internal.Necessity.lintegral_eNorm_rpow_eq_eLpNorm_rpow p
      (PParabolic.Capacity.Internal.Necessity.time_translate_sub_aestronglyMeasurable μ hf.aestronglyMeasurable s)
  have hbound (s : ℝ) : eLpNorm (fun z => f (z.1,z.2+s)-f z) p.q (μ.prod volume) ≤
      2 * eLpNorm f p.q (μ.prod volume) := by
    have hp := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μ s
    have heq : (f ∘ (fun z : α × ℝ => (z.1,z.2+s))) - f =
        (fun z => f (z.1,z.2+s)-f z) := by funext z; rfl
    rw [← heq]
    calc
      _ ≤ eLpNorm (f ∘ (fun z : α × ℝ => (z.1,z.2+s))) p.q (μ.prod volume) +
          eLpNorm f p.q (μ.prod volume) := eLpNorm_sub_le (show 1 ≤ p.q from Fact.out)
      _ = _ := by rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hp, two_mul]
  have hglobal : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ s,
      (∫⁻ z, ‖F τ (z,s)‖ₑ ^ p.val ∂(μ.prod volume)) ≤ M := by
    apply Eventually.of_forall
    intro τ s
    rw [he τ s]
    exact ENNReal.rpow_le_rpow (hbound s) p.pos.le
  have hpow : Tendsto (fun s : ℝ => (eLpNorm (fun z => f (z.1,z.2+s)-f z)
      p.q (μ.prod volume)) ^ p.val) (𝓝 0) (𝓝 0) := by
    have hc := (ENNReal.continuous_rpow_const (y := p.val)).continuousAt.tendsto.comp htranslate
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos p.pos] using hc
  have hconc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ S : Set ℝ, MeasurableSet S ∧
      Tendsto (fun τ => ν τ S) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ s ∉ S,
        (∫⁻ z, ‖F τ (z,s)‖ₑ ^ p.val ∂(μ.prod volume)) ≤ ε := by
    intro ε hε
    have hsmall := ENNReal.tendsto_nhds_zero.mp hpow ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hsmall
    refine ⟨(Ioo (-δ) δ)ᶜ, measurableSet_Ioo.compl,
      forward_exponential_probability_concentrates δ hδ,?_⟩
    apply Eventually.of_forall
    intro τ s hs
    have hs' : s ∈ Ioo (-δ) δ := by simpa using hs
    have hball : s ∈ Metric.ball (0:ℝ) δ := by
      change dist s 0 < δ
      rw [Real.dist_eq, sub_zero]
      exact abs_lt.mpr hs'
    rw [he τ s]
    exact hd hball
  have hprob : ∀ᶠ τ in 𝓝[>] (0:ℝ), IsProbabilityMeasure (ν τ) := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact (forward_exponential_probability_tail τ hτ).1
  have h := probability_averages_eLpNorm_tendsto_zero (μ.prod volume) (𝓝[>] (0:ℝ))
    ν hprob p F M hM hjoint hglobal hconc
  exact h
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Filter Set Wiener
open scoped ENNReal Topology
namespace Wiener
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
private theorem timeShiftMeasurable {α : Type*} [MeasurableSpace α] :
    Measurable (fun z : (α × ℝ) × ℝ => (z.1.1, z.1.2 + z.2)) := by
  let f : (α × ℝ) × ℝ → α × ℝ := fun z => (z.1.1, z.1.2 + z.2)
  have hfirst : Measurable (fun z : (α × ℝ) × ℝ => z.1.1) :=
    measurable_fst.comp measurable_fst
  have hsecond : Measurable (fun z : (α × ℝ) × ℝ => z.1.2 + z.2) :=
    (measurable_snd.comp measurable_fst).add measurable_snd
  exact Measurable.prod (f := f) hfirst hsecond

omit [NormedSpace ℝ X] in
private theorem vectorTimeShift_aestronglyMeasurable {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (ν : Measure ℝ) [SFinite ν]
    (f : α × ℝ → X) (hf : AEStronglyMeasurable f (μ.prod volume)) :
    AEStronglyMeasurable
      (fun z : (α × ℝ) × ℝ => f (z.1.1, z.1.2 + z.2))
      ((μ.prod volume).prod ν) := by
  let f₀ : α × ℝ → X := AEStronglyMeasurable.mk f hf
  have hEq : f =ᵐ[μ.prod volume] f₀ := hf.ae_eq_mk
  have hbad : (μ.prod volume) {z : α × ℝ | f z ≠ f₀ z} = 0 := by
    simpa [ne_eq] using (ae_iff.mp hEq)
  obtain ⟨N, hbadN, hNm, hN0⟩ := exists_measurable_superset_of_null hbad
  have hnotN : ∀ᵐ z ∂μ.prod volume, z ∉ N := by
    apply ae_iff.mpr
    simpa using hN0
  let shear : (α × ℝ) × ℝ → α × ℝ := fun z => (z.1.1, z.1.2 + z.2)
  have hshearMeas : Measurable shear := timeShiftMeasurable
  have hpreSwap : MeasurableSet {w : ℝ × (α × ℝ) | shear (w.2, w.1) ∉ N} := by
    exact hNm.compl.preimage (hshearMeas.comp measurable_swap)
  have hnotPreSwap : ∀ᵐ w ∂ν.prod (μ.prod volume), shear (w.2, w.1) ∉ N := by
    apply (Measure.ae_prod_iff_ae_ae hpreSwap).2
    filter_upwards [] with r
    have htr : MeasurePreserving (fun z : α × ℝ => (z.1, z.2 + r))
        (μ.prod volume) (μ.prod volume) := by
      have h := MeasureTheory.MeasurePreserving.prod
        (MeasureTheory.MeasurePreserving.id μ)
        (measurePreserving_add_right (μ := (volume : Measure ℝ)) r)
      change MeasurePreserving (fun z : α × ℝ => (z.1, z.2 + r))
        (μ.prod volume) (μ.prod volume) at h
      exact h
    exact htr.quasiMeasurePreserving.ae hnotN
  have hnotPre : ∀ᵐ z ∂(μ.prod volume).prod ν, shear z ∉ N := by
    have hswapBack : MeasurePreserving Prod.swap
        ((μ.prod volume).prod ν) (ν.prod (μ.prod volume)) :=
      MeasureTheory.Measure.measurePreserving_swap
        (μ := μ.prod (volume : Measure ℝ)) (ν := ν)
    simpa [Function.comp_def, Prod.swap] using
      hswapBack.quasiMeasurePreserving.ae hnotPreSwap
  have hEqShift :
      (fun z : (α × ℝ) × ℝ => f (shear z)) =ᵐ[(μ.prod volume).prod ν]
        fun z => f₀ (shear z) := by
    filter_upwards [hnotPre] with z hz
    by_contra hneq
    exact hz (hbadN hneq)
  have hf₀strong : StronglyMeasurable f₀ := hf.stronglyMeasurable_mk
  have hcomp : StronglyMeasurable (fun z : (α × ℝ) × ℝ => f₀ (shear z)) :=
    hf₀strong.comp_measurable hshearMeas
  exact hcomp.aestronglyMeasurable.congr hEqShift.symm


end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener

private theorem forward_exponential_translate_difference_strong
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure α) [SFinite μ] (p : PParabolic.Exponent) {f : α × ℝ → X}
    (hf : MemLp f p.q (μ.prod volume))
    (htranslate : Tendsto (fun s : ℝ => eLpNorm (fun z => f (z.1,z.2+s)-f z)
      p.q (μ.prod volume)) (𝓝 0) (𝓝 0)) :
    Tendsto (fun τ : ℝ => eLpNorm (fun z : α × ℝ => ∫ s,
      f (z.1,z.2+s)-f z ∂(volume.withDensity (fun u => ENNReal.ofReal
        ((Ioi 0).indicator (fun v => τ⁻¹ * Real.exp (-v/τ)) u))))
      p.q (μ.prod volume)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply Necessity.forward_exponential_translate_difference_tendsto μ p hf htranslate
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  let ν : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal
    ((Ioi 0).indicator (fun u => τ⁻¹ * Real.exp (-u/τ)) s))
  let _ : IsProbabilityMeasure ν := (Necessity.forward_exponential_probability_tail τ hτ).1
  have hm := vectorTimeShift_aestronglyMeasurable μ ν f hf.aestronglyMeasurable
  exact hm.sub hf.aestronglyMeasurable.comp_fst
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener

private theorem probability_time_shear_memLp
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure α) [SFinite μ] (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (p : PParabolic.Exponent) {f : α × ℝ → X} (hf : MemLp f p.q (μ.prod volume)) :
    MemLp (fun w : (α × ℝ) × ℝ => f (w.1.1,w.1.2+w.2)) p.q
      ((μ.prod volume).prod ν) := by
  let g : (α × ℝ) × ℝ → X := fun w => f (w.1.1,w.1.2+w.2)
  have hm : AEStronglyMeasurable g ((μ.prod volume).prod ν) :=
    vectorTimeShift_aestronglyMeasurable μ ν f hf.aestronglyMeasurable
  have henergy : (∫⁻ w, ‖g w‖ₑ ^ p.val ∂(μ.prod volume).prod ν) =
      (eLpNorm f p.q (μ.prod volume)) ^ p.val := by
    rw [lintegral_prod _ (hm.enorm.pow_const _), lintegral_lintegral_swap (hm.enorm.pow_const _)]
    have he (s : ℝ) : (∫⁻ z, ‖g (z,s)‖ₑ ^ p.val ∂(μ.prod volume)) =
        (eLpNorm f p.q (μ.prod volume)) ^ p.val := by
      have htr := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μ s
      change (∫⁻ z, ‖(f ∘ (fun z : α × ℝ => (z.1,z.2+s))) z‖ₑ ^ p.val ∂(μ.prod volume)) = _
      rw [PParabolic.Capacity.Internal.Necessity.lintegral_eNorm_rpow_eq_eLpNorm_rpow p
        (hf.aestronglyMeasurable.comp_measurePreserving htr),
        eLpNorm_comp_measurePreserving hf.aestronglyMeasurable htr]
    simp only [he, lintegral_const, measure_univ, mul_one]
  apply (memLp_iff_lintegral_rpow_eNorm_lt_top p.q_ne_zero p.q_lt_top.ne hm).mpr
  rw [p.q_toReal, henergy]
  exact ENNReal.rpow_lt_top_of_nonneg p.pos.le hf.eLpNorm_ne_top
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener

private theorem forward_exponential_difference_equals_future_ae
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (μ : Measure α) [SFinite μ] (p : PParabolic.Exponent) {f : α × ℝ → X}
    (hf : MemLp f p.q (μ.prod volume)) (τ : ℝ) (hτ : 0 < τ) :
    (fun z : α × ℝ => ∫ s, f (z.1,z.2+s)-f z ∂(volume.withDensity (fun u => ENNReal.ofReal
      ((Ioi 0).indicator (fun v => τ⁻¹ * Real.exp (-v/τ)) u)))) =ᵐ[μ.prod volume]
    fun z => (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • f (z.1,u)) - f z := by
  let k : ℝ → ℝ := (Ioi 0).indicator (fun s => τ⁻¹ * Real.exp (-s/τ))
  let ν : Measure ℝ := volume.withDensity (fun s => ENNReal.ofReal (k s))
  let _ : IsProbabilityMeasure ν := (Necessity.forward_exponential_probability_tail τ hτ).1
  have hn : ∀ s, 0 ≤ k s := by
    intro s
    by_cases hs : s ∈ Ioi (0:ℝ)
    · simpa only [k, indicator_of_mem hs] using mul_nonneg (inv_pos.mpr hτ).le (Real.exp_pos (-s/τ)).le
    · simp [k,hs]
  have hkm : Measurable k := by
    exact (continuous_const.mul (Real.continuous_exp.comp (continuous_id.neg.div_const τ))).measurable.indicator measurableSet_Ioi
  let g : (α × ℝ) × ℝ → X := fun w => f (w.1.1,w.1.2+w.2)
  have hg : MemLp g p.q ((μ.prod volume).prod ν) := probability_time_shear_memLp μ ν p hf
  have hgint : Integrable (fun w => ‖g w‖ ^ p.val) ((μ.prod volume).prod ν) := by
    simpa only [p.q_toReal] using hg.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hs : ∀ᵐ z ∂μ.prod volume, Integrable (fun s => f (z.1,z.2+s)) ν := by
    filter_upwards [hg.aestronglyMeasurable.prodMk_left, hgint.prod_right_ae] with z hm hi
    have hlp : MemLp (fun s => f (z.1,z.2+s)) p.q ν :=
      (integrable_norm_rpow_iff hm p.q_ne_zero p.q_lt_top.ne).mp (by simpa only [p.q_toReal] using hi)
    exact hlp.integrable (show 1 ≤ p.q from Fact.out)
  filter_upwards [hs] with z hz
  have he : (∫ s, f (z.1,z.2+s) ∂ν) =
      ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • f (z.1,u) := by
    rw [show ν = volume.withDensity (fun s => ENNReal.ofReal (k s)) from rfl,
      integral_withDensity_eq_integral_toReal_smul hkm.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hn _)]
    exact PParabolic.Capacity.Internal.forward_exponential_increment_eq_future τ f z.1 z.2
  change (∫ s, f (z.1,z.2+s)-f z ∂ν) = _
  rw [integral_sub hz (integrable_const (f z)), integral_const, Measure.real_def,
    measure_univ, ENNReal.toReal_one, one_smul, he]
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener

private theorem forward_exponential_future_strong_of_translation
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (μ : Measure α) [SFinite μ] (p : PParabolic.Exponent) {f : α × ℝ → X}
    (hf : MemLp f p.q (μ.prod volume))
    (htranslate : Tendsto (fun s : ℝ => eLpNorm (fun z => f (z.1,z.2+s)-f z)
      p.q (μ.prod volume)) (𝓝 0) (𝓝 0)) :
    Tendsto (fun τ : ℝ => eLpNorm (fun z : α × ℝ =>
      (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • f (z.1,u)) - f z)
      p.q (μ.prod volume)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht := forward_exponential_translate_difference_strong μ p hf htranslate
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact eLpNorm_congr_ae (forward_exponential_difference_equals_future_ae μ p hf τ hτ)
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener

private theorem tendsto_product_time_translate_sub_of_sections
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) [SigmaFinite μ] (p : PParabolic.Exponent)
    {f : α × ℝ → E} {F : ℝ → Lp E p.q μ}
    (hf : MemLp f p.q (μ.prod volume)) (hF : MemLp F p.q volume)
    (hs : ∀ᵐ t ∂volume, (F t : α → E) =ᵐ[μ] fun x => f (x,t)) :
    Tendsto (fun s : ℝ => eLpNorm (fun z => f (z.1,z.2-s)-f z)
      p.q (μ.prod volume)) (𝓝 0) (𝓝 0) := by
  have hprod (s : ℝ) : MemLp (fun z => f (z.1,z.2-s)-f z) p.q (μ.prod volume) := by
    have hh := hf.comp_measurePreserving
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μ (-s))
    have he : (f ∘ (fun z : α × ℝ => (z.1,z.2 + -s))) - f =
        (fun z => f (z.1,z.2-s)-f z) := by
      funext z
      simp only [Pi.sub_apply, Function.comp_apply, sub_eq_add_neg]
    rw [← he]
    exact hh.sub hf
  have htime (s : ℝ) : MemLp (fun t => F (t-s)-F t) p.q volume :=
    (PParabolic.Analysis.Internal.memLp_translate p hF s).sub hF
  have heq (s : ℝ) :
      (eLpNorm (fun z => f (z.1,z.2-s)-f z) p.q (μ.prod volume)).toReal =
      (eLpNorm (fun t => F (t-s)-F t) p.q volume).toReal := by
    have hsec : ∀ᵐ t ∂volume, ((F (t-s)-F t : Lp E p.q μ) : α → E) =ᵐ[μ]
        fun x => f (x,t-s)-f (x,t) := by
      have hshift := (measurePreserving_sub_right volume s).quasiMeasurePreserving.ae hs
      filter_upwards [hshift,hs] with t ht hs'
      exact (Lp.coeFn_sub _ _).trans (ht.sub hs')
    have h := PParabolic.Comparison.Internal.norm_toLp_sections μ p (hprod s) (htime s) hsec
    simpa only [Lp.norm_toLp] using h
  have hlim := PParabolic.Analysis.Internal.tendsto_eLpNorm_translate_sub p hF
  have hreal : Tendsto (fun s : ℝ =>
      (eLpNorm (fun t => F (t-s)-F t) p.q volume).toReal) (𝓝 0) (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff (fun s => (htime s).eLpNorm_ne_top)).mpr hlim
  have hp : Tendsto (fun s : ℝ =>
      (eLpNorm (fun z => f (z.1,z.2-s)-f z) p.q (μ.prod volume)).toReal) (𝓝 0) (𝓝 0) :=
    hreal.congr' (Eventually.of_forall fun s => (heq s).symm)
  exact (ENNReal.tendsto_toReal_zero_iff (fun s => (hprod s).eLpNorm_ne_top)).mp hp
private theorem tendsto_product_time_forward_translate_sub_of_sections
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) [SigmaFinite μ] (p : PParabolic.Exponent)
    {f : α × ℝ → E} {F : ℝ → Lp E p.q μ}
    (hf : MemLp f p.q (μ.prod volume)) (hF : MemLp F p.q volume)
    (hs : ∀ᵐ t ∂volume, (F t : α → E) =ᵐ[μ] fun x => f (x,t)) :
    Tendsto (fun s : ℝ => eLpNorm (fun z => f (z.1,z.2+s)-f z)
      p.q (μ.prod volume)) (𝓝 0) (𝓝 0) := by
  have hn : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0:ℝ)
  have ht := (tendsto_product_time_translate_sub_of_sections μ p hf hF hs).comp hn
  simpa only [Function.comp_def, neg_zero, sub_neg_eq_add] using ht
private theorem tendsto_zero_extended_gradient_forward_translate
    {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (b T : ℝ)
    (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hg : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) :
    let f := (univ ×ˢ Ioo b T).indicator g
    Tendsto (fun s : ℝ => eLpNorm (fun z => f (z.1,z.2+s)-f z)
      p.q ((volume.restrict D).prod volume)) (𝓝 0) (𝓝 0) := by
  dsimp only
  obtain ⟨F,hF,hs⟩ := PParabolic.Comparison.Internal.exists_source_global_Lp_profile p D b T g hg
  have hf := PParabolic.Comparison.Internal.memLp_zero_time_extension D b T p.q g hg
  exact tendsto_product_time_forward_translate_sub_of_sections (volume.restrict D) p hf hF hs
private theorem compactPotential_actual_gradient_forward_translate
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) P G ∧
      Integrable (fun z => ‖G z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
      ∀ T : ℝ, d.bottom < T →
        let f := (univ ×ˢ Ioo d.bottom T).indicator G
        Tendsto (fun s : ℝ => eLpNorm (fun z => f (z.1,z.2+s)-f z)
          p.q ((volume.restrict (PParabolic.euclideanBall d.radius)).prod volume)) (𝓝 0) (𝓝 0) := by
  dsimp only
  obtain ⟨G,hG,henergy⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_actual_global_gradient_energy hn p hp d
  refine ⟨G,hG,henergy,?_⟩
  intro T _hT
  have hsub : PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T ⊆ PParabolic.Capacity.continuation d := by
    intro z hz
    exact ⟨hz.1,hz.2.1⟩
  have hGLp : MemLp G p.q (volume.restrict (PParabolic.Capacity.continuation d)) :=
    (integrable_norm_rpow_iff hG.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp (by
      simpa only [p.q_toReal] using henergy)
  have hg := hGLp.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hg' : MemLp G p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall d.radius) d.bottom T) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] using hg
  exact tendsto_zero_extended_gradient_forward_translate p (PParabolic.euclideanBall d.radius) d.bottom T G hg'
private theorem product_time_translate_sub_bound
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) [SigmaFinite μ] (p : PParabolic.Exponent)
    {f : α × ℝ → E} (hf : MemLp f p.q (μ.prod volume)) (s : ℝ) :
    eLpNorm (fun z => f (z.1,z.2+s)-f z) p.q (μ.prod volume) ≤
      2 * eLpNorm f p.q (μ.prod volume) := by
  have hp := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving μ s
  have he : (f ∘ (fun z : α × ℝ => (z.1,z.2+s))) - f =
      (fun z => f (z.1,z.2+s)-f z) := by funext z; rfl
  rw [← he]
  calc
    _ ≤ eLpNorm (f ∘ (fun z : α × ℝ => (z.1,z.2+s))) p.q (μ.prod volume) +
        eLpNorm f p.q (μ.prod volume) := eLpNorm_sub_le (show 1 ≤ p.q from Fact.out)
    _ = _ := by
      rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hp, two_mul]
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem compact_potential_actual_gradient_future_strong_on_finite_slab
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) P G ∧
      Integrable (fun z => ‖G z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
      ∀ T : ℝ, d.bottom < T →
        let f := (univ ×ˢ Ioo d.bottom T).indicator G
        Tendsto (fun τ : ℝ => eLpNorm (fun z : PParabolic.Space n × ℝ =>
          (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • f (z.1,u)) - f z)
          p.q ((volume.restrict (PParabolic.euclideanBall d.radius)).prod volume))
          (𝓝[>] (0:ℝ)) (𝓝 0) := by
  dsimp only
  obtain ⟨G,hG,henergy,htrans⟩ := compactPotential_actual_gradient_forward_translate hn p hp d
  refine ⟨G,hG,henergy,?_⟩
  intro T hT
  have hsub : PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom T ⊆ PParabolic.Capacity.continuation d := by
    intro z hz
    exact ⟨hz.1,hz.2.1⟩
  have hGLp : MemLp G p.q (volume.restrict (PParabolic.Capacity.continuation d)) :=
    (integrable_norm_rpow_iff hG.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp (by
      simpa only [p.q_toReal] using henergy)
  have hg := hGLp.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hg' : MemLp G p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall d.radius) d.bottom T) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] using hg
  have hf := PParabolic.Comparison.Internal.memLp_zero_time_extension (PParabolic.euclideanBall d.radius) d.bottom T p.q G hg'
  exact forward_exponential_future_strong_of_translation (volume.restrict (PParabolic.euclideanBall d.radius))
    p hf (htrans T hT)
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener

private theorem tendsto_product_time_forward_translate_sub
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure α) [SigmaFinite μ] (p : PParabolic.Exponent) {f : α × ℝ → X}
    (hf : MemLp f p.q (μ.prod volume)) :
    Tendsto (fun s : ℝ => eLpNorm (fun z => f (z.1,z.2+s)-f z)
      p.q (μ.prod volume)) (𝓝 0) (𝓝 0) := by
  let P : ℝ → α → ℝ≥0∞ := fun s x => ∫⁻ t, ‖f (x,t+s)-f (x,t)‖ₑ ^ p.val
  let B : α → ℝ≥0∞ := fun x => (2:ℝ≥0∞)^p.val * ∫⁻ t, ‖f (x,t)‖ₑ ^ p.val
  have hshift := PParabolic.Capacity.Internal.Necessity.time_translate_sub_aestronglyMeasurable μ hf.aestronglyMeasurable
  have hPm (s : ℝ) : AEMeasurable (P s) μ :=
    ((hshift s).eNorm.pow_const _).lintegral_prod_right'
  have hBfin : ∫⁻ x, B x ∂μ ≠ ∞ := by
    rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg p.pos.le (by norm_num)),
      ← lintegral_prod _ (hf.aestronglyMeasurable.eNorm.pow_const _),
      PParabolic.Capacity.Internal.Necessity.lintegral_eNorm_rpow_eq_eLpNorm_rpow p hf.aestronglyMeasurable]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg p.pos.le (by norm_num))
      (ENNReal.rpow_ne_top_of_nonneg p.pos.le hf.eLpNorm_ne_top)
  have hbound (s : ℝ) : P s ≤ᵐ[μ] B := by
    filter_upwards [PParabolic.Comparison.Internal.ae_memLp_time_fibers μ p hf] with x hx
    have hxmeas := hx.aestronglyMeasurable
    have htr := measurePreserving_add_right (μ := (volume : Measure ℝ)) s
    have hshiftx : AEStronglyMeasurable (fun t => f (x,t+s)-f (x,t)) volume :=
      (hxmeas.comp_measurePreserving htr).sub hxmeas
    have hnorm : eLpNorm (fun t => f (x,t+s)-f (x,t)) p.q volume ≤
        2 * eLpNorm (fun t => f (x,t)) p.q volume := by
      have heq : ((fun t => f (x,t)) ∘ (fun t => t+s)) - (fun t => f (x,t)) =
          (fun t => f (x,t+s)-f (x,t)) := by funext t; rfl
      rw [← heq]
      calc
        _ ≤ eLpNorm ((fun t => f (x,t)) ∘ (fun t => t+s)) p.q volume +
            eLpNorm (fun t => f (x,t)) p.q volume :=
          eLpNorm_sub_le (show 1 ≤ p.q from Fact.out)
        _ = _ := by rw [eLpNorm_comp_measurePreserving hxmeas htr, two_mul]
    change (∫⁻ t, ‖f (x,t+s)-f (x,t)‖ₑ ^ p.val) ≤
      (2:ℝ≥0∞)^p.val * ∫⁻ t, ‖f (x,t)‖ₑ ^ p.val
    rw [PParabolic.Capacity.Internal.Necessity.lintegral_eNorm_rpow_eq_eLpNorm_rpow p hshiftx,
      PParabolic.Capacity.Internal.Necessity.lintegral_eNorm_rpow_eq_eLpNorm_rpow p hxmeas, ← ENNReal.mul_rpow_of_nonneg _ _ p.pos.le]
    exact ENNReal.rpow_le_rpow hnorm p.pos.le
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun s => P s x) (𝓝 0) (𝓝 0) := by
    filter_upwards [PParabolic.Comparison.Internal.ae_memLp_time_fibers μ p hf] with x hx
    have hn : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:ℝ)
    have ht := (PParabolic.Analysis.Internal.tendsto_eLpNorm_translate_sub p hx).comp hn
    have ht' := (ENNReal.continuous_rpow_const (y := p.val)).continuousAt.tendsto.comp ht
    have he (s : ℝ) : P s x = (eLpNorm (fun t => f (x,t+s)-f (x,t)) p.q volume)^p.val := by
      have htr := measurePreserving_add_right (μ := (volume : Measure ℝ)) s
      have hxmeas := hx.aestronglyMeasurable
      exact PParabolic.Capacity.Internal.Necessity.lintegral_eNorm_rpow_eq_eLpNorm_rpow p
        ((hxmeas.comp_measurePreserving htr).sub hxmeas)
    simpa only [Function.comp_def, neg_zero, sub_neg_eq_add,
      ENNReal.zero_rpow_of_pos p.pos, ← he] using ht'
  have hlin := tendsto_lintegral_filter_of_dominated_convergence' (μ := μ) (l := 𝓝 (0:ℝ))
    (F := P) (f := fun _ => 0) B (Eventually.of_forall hPm)
    (Eventually.of_forall hbound) hBfin hpoint
  have heq (s : ℝ) : (∫⁻ x, P s x ∂μ) =
      ∫⁻ z, ‖f (z.1,z.2+s)-f z‖ₑ ^ p.val ∂(μ.prod volume) := by
    symm
    exact lintegral_prod _ ((hshift s).eNorm.pow_const _)
  have henergy : Tendsto (fun s : ℝ => ∫⁻ z, ‖f (z.1,z.2+s)-f z‖ₑ ^ p.val ∂(μ.prod volume))
      (𝓝 0) (𝓝 0) := by
    simpa only [lintegral_zero, ← heq] using hlin
  have hr := (ENNReal.continuous_rpow_const (y := 1/p.val)).continuousAt.tendsto.comp henergy
  simp only [Function.comp_def, ENNReal.zero_rpow_of_pos (one_div_pos.mpr p.pos)] at hr
  apply hr.congr
  intro s
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal p.q_ne_zero p.q_lt_top.ne (hshift s), p.q_toReal]
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener

private theorem forward_exponential_future_strong
    {α X : Type*} [MeasurableSpace α] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (μ : Measure α) [SigmaFinite μ] (p : PParabolic.Exponent) {f : α × ℝ → X}
    (hf : MemLp f p.q (μ.prod volume)) :
    Tendsto (fun τ : ℝ => eLpNorm (fun z : α × ℝ =>
      (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • f (z.1,u)) - f z)
      p.q (μ.prod volume)) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  forward_exponential_future_strong_of_translation μ p hf
    (tendsto_product_time_forward_translate_sub μ p hf)
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem compact_potential_actual_gradient_future_strong
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) P H ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
      (∀ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) P J →
        H =ᵐ[volume.restrict (PParabolic.Capacity.continuation d)] J) ∧
      (∀ τ t : ℝ, 0 < τ → d.bottom < t →
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall d.radius)
          (fun x => τ⁻¹ * ∫ s in Ioi t, P (x,s) * Real.exp ((t-s)/τ))
          (fun x i => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • H (x,s)) i)) ∧
      Tendsto (fun τ : ℝ => eLpNorm (fun z : PParabolic.Space n × ℝ =>
        (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H (z.1,u)) - H z)
        p.q (volume.restrict (PParabolic.Capacity.continuation d))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  classical
  dsimp only
  obtain ⟨H,hRaw,hInt,hgrad,_hmem⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_actual_future_gradient_memLp hn p hp d
  refine ⟨H,hRaw,hInt,?_,hgrad,?_⟩
  · intro J hJ
    have hopen : IsOpen (PParabolic.Capacity.continuation d) := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
    obtain ⟨_,_,_,_,huniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hopen _ hRaw.1.localBochnerSobolev
    exact (huniq H hRaw.1.coherent.1 hRaw.1.coherent.2).1.symm.trans (huniq J hJ.1 hJ.2).1
  ·
    let D := PParabolic.euclideanBall (n := n) d.radius
    let S : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioi d.bottom
    let Hext : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := S.indicator H
    have hmeasure : ((volume.restrict D).prod volume).restrict S =
        volume.restrict (PParabolic.Capacity.continuation d) := by
      rw [← Measure.prod_restrict (μ := volume.restrict D) (ν := volume)
        (s := univ) (t := Ioi d.bottom)]
      simp only [Measure.restrict_univ]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl
    have hH : MemLp H p.q (volume.restrict (PParabolic.Capacity.continuation d)) := by
      apply (integrable_norm_rpow_iff hRaw.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp
      simpa only [p.q_toReal] using hInt
    have hext : MemLp Hext p.q ((volume.restrict D).prod volume) := by
      change MemLp (S.indicator H) p.q ((volume.restrict D).prod volume)
      rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioi).nullMeasurableSet,hmeasure]
      exact hH
    have hlimit := forward_exponential_future_strong (volume.restrict D) p hext
    have hle : volume.restrict (PParabolic.Capacity.continuation d) ≤ ((volume.restrict D).prod volume) := by
      rw [← hmeasure]
      exact Measure.restrict_le_self
    have heq (τ : ℝ) :
        (fun z : PParabolic.Space n × ℝ =>
          (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • Hext (z.1,u))-Hext z) =ᵐ[
            volume.restrict (PParabolic.Capacity.continuation d)]
        fun z => (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H (z.1,u))-H z := by
      have hopen : MeasurableSet (PParabolic.Capacity.continuation d) :=
        ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi).measurableSet
      filter_upwards [ae_restrict_mem hopen] with z hz
      have hzS : z ∈ S := ⟨mem_univ _,hz.2⟩
      have hextz : Hext z = H z := indicator_of_mem hzS _
      rw [hextz]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have huS : (z.1,u) ∈ S := ⟨mem_univ _,
        lt_trans (show d.bottom < z.2 from hz.2) (show z.2 < u from hu)⟩
      rw [show Hext (z.1,u) = H (z.1,u) from indicator_of_mem huS _]
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hlimit ε hε] with τ hτ
    rw [← eLpNorm_congr_ae (heq τ)]
    exact (eLpNorm_mono_measure _ hle).trans hτ
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem height_pair_actual_gradients_future_strong
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let U := PParabolic.Capacity.continuation d
    ∃ HOne HLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U POne HOne ∧
      PParabolic.IsWeakSupersolutionWith p U PLambda HLambda ∧
      Integrable (fun z => ‖HOne z‖ ^ p.val) (volume.restrict U) ∧
      Integrable (fun z => ‖HLambda z‖ ^ p.val) (volume.restrict U) ∧
      (∀ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne J →
        HOne =ᵐ[volume.restrict U] J) ∧
      (∀ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda J →
        HLambda =ᵐ[volume.restrict U] J) ∧
      (∀ τ t : ℝ, 0 < τ → d.bottom < t →
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall d.radius)
          (fun x => τ⁻¹ * ∫ s in Ioi t, POne (x,s) * Real.exp ((t-s)/τ))
          (fun x i => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • HOne (x,s)) i) ∧
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall d.radius)
          (fun x => τ⁻¹ * ∫ s in Ioi t, PLambda (x,s) * Real.exp ((t-s)/τ))
          (fun x i => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • HLambda (x,s)) i)) ∧
      Tendsto (fun τ : ℝ => eLpNorm (fun z : PParabolic.Space n × ℝ =>
        (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HOne (z.1,u)) - HOne z)
        p.q (volume.restrict U)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun τ : ℝ => eLpNorm (fun z : PParabolic.Space n × ℝ =>
        (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HLambda (z.1,u)) - HLambda z)
        p.q (volume.restrict U)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  obtain ⟨HOne,h1raw,h1energy,h1uniq,h1weak,h1lim⟩ :=
    compact_potential_actual_gradient_future_strong hn p (Or.inr hp) dOne
  obtain ⟨HLambda,hLraw,hLenergy,hLuniq,hLweak,hLlim⟩ :=
    compact_potential_actual_gradient_future_strong hn p (Or.inr hp) dLambda
  exact ⟨HOne,HLambda,h1raw,hLraw,h1energy,hLenergy,h1uniq,hLuniq,
    fun τ t hτ ht => ⟨h1weak τ t hτ ht,hLweak τ t hτ ht⟩,h1lim,hLlim⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem compact_potential_future_gradient_congr_ae
    {n : ℕ} (d : PParabolic.CapacityDatum n) (H J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hHJ : H =ᵐ[volume.restrict (PParabolic.Capacity.continuation d)] J) (τ : ℝ) :
    (fun z : PParabolic.Space n × ℝ => ∫ u in Ioi z.2,
      (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H (z.1,u)) =ᵐ[volume.restrict (PParabolic.Capacity.continuation d)]
    fun z => ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • J (z.1,u) := by
  let B := PParabolic.euclideanBall (n := n) d.radius
  let V := Ioi d.bottom
  have hs : ∀ᵐ x ∂volume.restrict B, ∀ᵐ u ∂volume.restrict V, H (x,u) = J (x,u) := by
    have h : ∀ᵐ z ∂((volume.restrict B).prod (volume.restrict V)), H z = J z := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hHJ
    exact Measure.ae_ae_of_ae_prod h
  have hsQ : ∀ᵐ z ∂volume.restrict (PParabolic.Capacity.continuation d),
      ∀ᵐ u ∂volume.restrict V, H (z.1,u) = J (z.1,u) := by
    have h := (Measure.quasiMeasurePreserving_fst
      (μ := volume.restrict B) (ν := volume.restrict V)).ae hs
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at h
    exact h
  have hopen : MeasurableSet (PParabolic.Capacity.continuation d) :=
    ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi).measurableSet
  filter_upwards [hsQ,ae_restrict_mem hopen] with z hz hzm
  have hsub : Ioi z.2 ⊆ V := by
    intro u hu
    exact (show d.bottom < z.2 from hzm.2).trans hu
  apply integral_congr_ae
  filter_upwards [hz.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))] with u hu
  rw [hu]
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem compact_potential_riesz_gradient_future_strong
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let U := PParabolic.Capacity.continuation d
    ∃ (μ : Measure U) (J H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsLocallyFiniteMeasure μ ∧ μ.Regular ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P J ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val z) = ∫ z : U, φ.val z.val ∂μ) ∧
      PParabolic.IsWeakSupersolutionWith p U P H ∧ H =ᵐ[volume.restrict U] J ∧
      (∀ τ : ℝ, (fun z : PParabolic.Space n × ℝ => ∫ u in Ioi z.2,
        (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H (z.1,u)) =ᵐ[volume.restrict U]
        fun z => ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • J (z.1,u)) ∧
      (∀ τ t : ℝ, 0 < τ → d.bottom < t →
        PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall d.radius)
          (fun x => τ⁻¹ * ∫ s in Ioi t, P (x,s) * Real.exp ((t-s)/τ))
          (fun x i => (∫ s in Ioi t, (τ⁻¹ * Real.exp ((t-s)/τ)) • H (x,s)) i)) ∧
      Tendsto (fun τ : ℝ => eLpNorm (fun z : PParabolic.Space n × ℝ =>
        (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • J (z.1,u)) - J z)
        p.q (volume.restrict U)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  dsimp only
  obtain ⟨μ,hμ,_hunique⟩ := PParabolic.Capacity.Internal.Necessity.compactPotential_source_riesz_support_and_mass hn p hp d
  obtain ⟨J,hJ,hrep⟩ := hμ.2.2.1
  obtain ⟨H,hraw,_henergy,huniq,hweak,hstrong⟩ :=
    compact_potential_actual_gradient_future_strong hn p (Or.inr hp) d
  have hHJ : H =ᵐ[volume.restrict (PParabolic.Capacity.continuation d)] J := huniq J hJ
  have havg (τ : ℝ) := compact_potential_future_gradient_congr_ae d H J hHJ τ
  refine ⟨μ,J,H,hμ.1,hμ.2.1,hJ,hrep,hraw,hHJ,havg,hweak,?_⟩
  apply hstrong.congr'
  apply Eventually.of_forall
  intro τ
  exact eLpNorm_congr_ae ((havg τ).sub hHJ)
end Wiener.Necessity
end

public section
noncomputable section
open Wiener
namespace Wiener.Necessity

private theorem height_cross_energy_young_absorption (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam E L : ℝ), 0 ≤ lam → 0 ≤ E → 0 ≤ L →
      L + lam^2*E ≤ lam*(E^(1/p.conjugate)*L^(1/p.val) +
        L^(1/p.conjugate)*E^(1/p.val)) →
      L ≤ C*(lam^p.val + lam^p.conjugate)*E := by
  let q := p.conjugate
  have hc : p.val.HolderConjugate q := Real.HolderConjugate.conjExponent p.one_lt
  have hq : 0 < q := hc.symm.pos
  let C1 : ℝ := (p.val * (1/4:ℝ))^(-q/p.val)/q
  let C2 : ℝ := (q * (1/4:ℝ))^(-p.val/q)/p.val
  have hC1 : 0 ≤ C1 := div_nonneg (Real.rpow_nonneg (mul_nonneg p.pos.le (by norm_num)) _) hq.le
  have hC2 : 0 ≤ C2 := div_nonneg (Real.rpow_nonneg (mul_nonneg hq.le (by norm_num)) _) p.pos.le
  refine ⟨2*(C1+C2+1),by positivity,?_⟩
  intro lam E L hlam hE hL hcross
  have hLp : (L^(1/p.val))^p.val = L := by
    rw [← Real.rpow_mul hL, one_div_mul_cancel p.pos.ne', Real.rpow_one]
  have hLq : (L^(1/q))^q = L := by
    rw [← Real.rpow_mul hL, one_div_mul_cancel hq.ne', Real.rpow_one]
  have hEp : (E^(1/p.val))^p.val = E := by
    rw [← Real.rpow_mul hE, one_div_mul_cancel p.pos.ne', Real.rpow_one]
  have hEq : (E^(1/q))^q = E := by
    rw [← Real.rpow_mul hE, one_div_mul_cancel hq.ne', Real.rpow_one]
  have h1 := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power p.val q (1/4) (L^(1/p.val))
    (lam * E^(1/q)) hc (by norm_num) (Real.rpow_nonneg hL _)
    (mul_nonneg hlam (Real.rpow_nonneg hE _))
  rw [hLp, Real.mul_rpow hlam (Real.rpow_nonneg hE _), hEq] at h1
  have h2 := PParabolic.Analysis.Internal.young_epsilon_reciprocal_power q p.val (1/4) (L^(1/q))
    (lam * E^(1/p.val)) hc.symm (by norm_num) (Real.rpow_nonneg hL _)
    (mul_nonneg hlam (Real.rpow_nonneg hE _))
  rw [hLq, Real.mul_rpow hlam (Real.rpow_nonneg hE _), hEp] at h2
  change L + lam^2*E ≤ lam*(E^(1/q)*L^(1/p.val) + L^(1/q)*E^(1/p.val)) at hcross
  have hbase : L ≤ 2*(C1*lam^q*E+C2*lam^p.val*E) := by
    dsimp [C1,C2] at h1 h2 ⊢
    nlinarith [sq_nonneg lam, mul_nonneg (sq_nonneg lam) hE]
  have hA : 0 ≤ lam^p.val*E := mul_nonneg (Real.rpow_nonneg hlam _) hE
  have hB : 0 ≤ lam^q*E := mul_nonneg (Real.rpow_nonneg hlam _) hE
  have hsum : C1*lam^q*E + C2*lam^p.val*E ≤ (C1+C2+1)*(lam^p.val+lam^q)*E := by
    have h1' := mul_nonneg hC1 hA
    have h2' := mul_nonneg hC2 hB
    nlinarith [hA,hB]
  change L ≤ 2*(C1+C2+1)*(lam^p.val+lam^q)*E
  nlinarith [hbase,hsum]
theorem _root_.PParabolic.Capacity.Internal.Necessity.height_cross_energy_source_young_absorption (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lam E L : ℝ), 0 ≤ lam → 0 ≤ E → 0 ≤ L →
      L + lam^2*E ≤ lam*(E^((p.val-1)/p.val)*L^(1/p.val) +
        L^((p.val-1)/p.val)*E^(1/p.val)) →
      L ≤ C*(lam^p.val + lam^(p.val/(p.val-1)))*E := by
  obtain ⟨C,hC,h⟩ := Wiener.Necessity.height_cross_energy_young_absorption p
  refine ⟨C,hC,?_⟩
  intro lam E L hlam hE hL hcross
  have he : 1/p.conjugate = (p.val-1)/p.val := by
    change 1/(p.val/(p.val-1)) = (p.val-1)/p.val
    field_simp
  have hcross' : L + lam^2*E ≤ lam*(E^(1/p.conjugate)*L^(1/p.val) +
        L^(1/p.conjugate)*E^(1/p.val)) := by simpa only [he] using hcross
  exact h lam E L hlam hE hL hcross'
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem height_pair_initial_zero_strip
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ PParabolic.euclideanBall d.radius,
      ∀ t ∈ Ioo d.bottom (d.bottom+ε),
        POne (x,t) = 0 ∧ PLambda (x,t) = 0 ∧ lambda * POne (x,t) - PLambda (x,t) = 0 := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
      isCompact := d.isCompact, subset := d.subset }
  let dLambda : PParabolic.CapacityDatum n :=
    { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
      compactSet := d.compactSet, radius_pos := d.radius_pos,
      bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
      isCompact := d.isCompact, subset := d.subset }
  obtain ⟨ε1,hε1,h1⟩ := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) dOne).2.2.2.2.1
  obtain ⟨εL,hεL,hL⟩ := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) dLambda).2.2.2.2.1
  refine ⟨min ε1 εL,lt_min hε1 hεL,?_⟩
  intro x hx t ht
  have ht1 : t ∈ Ioo d.bottom (d.bottom+ε1) := ⟨ht.1,by linarith [ht.2,min_le_left ε1 εL]⟩
  have htL : t ∈ Ioo d.bottom (d.bottom+εL) := ⟨ht.1,by linarith [ht.2,min_le_right ε1 εL]⟩
  have h1' := h1 x hx t ht1
  have hL' := hL x hx t htL
  simp only [dOne,dLambda] at h1' hL'
  exact ⟨h1',hL',by rw [h1',hL']; ring⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem height_pair_zero_strip_below_all_boxes
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := 1,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := by norm_num,
        isCompact := d.isCompact, subset := d.subset }
    let dLambda : PParabolic.CapacityDatum n :=
      { radius := d.radius, bottom := d.bottom, top := d.top, height := lambda,
        compactSet := d.compactSet, radius_pos := d.radius_pos,
        bottom_lt_top := d.bottom_lt_top, height_pos := hlambda.1,
        isCompact := d.isCompact, subset := d.subset }
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    ∃ ε : ℝ, 0 < ε ∧
      (∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom+ε),
        POne (x,t) = 0 ∧ PLambda (x,t) = 0 ∧ lambda * POne (x,t) - PLambda (x,t) = 0) ∧
      (∀ j, d.bottom+ε ≤ s j) := by
  classical
  dsimp only
  obtain ⟨ε,hε,hzero⟩ := height_pair_initial_zero_strip hn p hp d lambda hlambda
  have hcontact := (height_comparison_actual_contact_and_collars hn p hp d lambda hlambda
    N x0 r s T hr hst hK).1
  refine ⟨ε,hε,hzero,?_⟩
  intro j
  let C := Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
  have hx : x0 j ∈ C := by
    intro i _
    exact ⟨le_rfl,by linarith [hr j]⟩
  have hk : (x0 j,s j) ∈ d.compactSet := by
    rw [hK]
    exact mem_iUnion.mpr ⟨j,hx,le_rfl,(hst j).le⟩
  have hb : d.bottom < s j := (d.subset hk).2.1
  by_contra hno
  have hs : s j < d.bottom+ε := lt_of_not_ge hno
  let u := min (T j) (d.bottom+ε)
  have hu : s j < u := lt_min (hst j) hs
  let t := (s j+u)/2
  have hst' : s j < t := by dsimp [t]; linarith
  have htU : t < u := by dsimp [t]; linarith
  have htT : t ≤ T j := (htU.le.trans (min_le_left _ _))
  have htε : t < d.bottom+ε := htU.trans_le (min_le_right _ _)
  have htb : d.bottom < t := hb.trans hst'
  have hc := (hcontact j (x0 j,t) ⟨hx,hst',htT⟩).1
  have hz := (hzero (x0 j) (d.subset hk).1 t ⟨htb,htε⟩).1
  rw [hz] at hc
  norm_num at hc
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.terminal_cutoff_with_source_initial_cutoff
    (b ε T : ℝ) (hε : 0 < ε) (hT : b+ε < T)
    (chi : ℝ → ℝ → ℝ)
    (hsmooth : ∀ R, ContDiff ℝ (⊤ : ℕ∞) (chi R))
    (hleft : ∀ R t, t ≤ R → chi R t = 1)
    (hright : ∀ R t, R+1 ≤ t → chi R t = 0) :
    ∃ a c : ℝ, a = b+ε/8 ∧ c = T+2 ∧ b < a ∧ a < c ∧ ∃ θ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo a c ∧
      (∀ t, t ≤ b+ε/4 → θ t = 0) ∧
      (∀ t, b+ε/2 ≤ t → θ t = chi T t) ∧
      (∀ t, b+ε/2 ≤ t → t ≤ T → θ t = 1) := by
  let a := b+ε/8
  let c := T+2
  let θ : ℝ → ℝ := fun t => (1-chi 0 ((t-(b+ε/4))/(ε/4))) * chi T t
  have hdiv : 0 < ε/4 := by linarith
  have hsm : ContDiff ℝ (⊤ : ℕ∞) θ := by
    dsimp only [θ]
    exact (contDiff_const.sub ((hsmooth 0).comp
      ((contDiff_id.sub contDiff_const).div_const _))).mul (hsmooth T)
  have hzero (t : ℝ) (ht : t ≤ b+ε/4) : θ t = 0 := by
    have ht' : (t-(b+ε/4))/(ε/4) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hdiv.le
    have hchi := hleft 0 _ ht'
    simp [θ,hchi]
  have hequal (t : ℝ) (ht : b+ε/2 ≤ t) : θ t = chi T t := by
    have ht' : 0+1 ≤ (t-(b+ε/4))/(ε/4) := by
      apply (le_div_iff₀ hdiv).2
      linarith
    have hchi := hright 0 _ ht'
    simp [θ,hchi]
  have hafter (t : ℝ) (ht : T+1 ≤ t) : θ t = 0 := by
    simp [θ,hright T t ht]
  have hsupport : Function.support θ ⊆ Icc (b+ε/4) (T+1) := by
    intro t ht
    constructor
    · by_contra hn
      exact ht (hzero t (le_of_not_ge hn))
    · by_contra hn
      exact ht (hafter t (le_of_not_ge hn))
  have hts : tsupport θ ⊆ Icc (b+ε/4) (T+1) :=
    closure_minimal hsupport isClosed_Icc
  have hc : HasCompactSupport θ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport θ) hts
  have hts' : tsupport θ ⊆ Ioo a c := by
    intro t ht
    have ht' := hts ht
    constructor <;> dsimp [a,c] <;> linarith [ht'.1,ht'.2]
  refine ⟨a,c,rfl,rfl,by dsimp [a]; linarith,by dsimp [a,c]; linarith,θ,hsm,hc,hts',hzero,hequal,?_⟩
  intro t hbt htT
  rw [hequal t hbt,hleft T t htT]
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem height_pair_riesz_terminal_cutoff_compatible
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ j, d.bottom+ε ≤ s j) ∧
      ∀ R : ℝ, d.bottom+ε < R → d.top < R →
      ∀ chi : ℝ → ℝ → ℝ,
        (∀ S, ContDiff ℝ (⊤ : ℕ∞) (chi S)) →
        (∀ S t, t ≤ S → chi S t = 1) →
        (∀ S t, S+1 ≤ t → chi S t = 0) →
      ∃ a c : ℝ, d.bottom < a ∧ a < c ∧ ∃ θ : ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo a c ∧
        d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c ∧
        (∀ z ∈ d.compactSet, θ z.2 = 1) ∧
        (∀ t, t ≤ d.bottom+ε/4 → θ t = 0) ∧
        (∀ t, d.bottom+ε/2 ≤ t → θ t = chi R t) := by
  classical
  obtain ⟨ε,hε,_hzero,hboxes⟩ := height_pair_zero_strip_below_all_boxes hn p hp d lambda hlambda
    N x0 r s T hr hst hK
  refine ⟨ε,hε,hboxes,?_⟩
  intro R hR htop chi hsmooth hleft hright
  obtain ⟨a,c,ha,hc,hba,hac,θ,hθ,hθc,hθs,hzero,heq,hone⟩ :=
    PParabolic.Capacity.Internal.Necessity.terminal_cutoff_with_source_initial_cutoff d.bottom ε R hε hR chi hsmooth hleft hright
  refine ⟨a,c,hba,hac,θ,hθ,hθc,hθs,?_,?_,hzero,heq⟩
  · intro z hz
    have hball := (d.subset hz).1
    have hz' : z ∈ ⋃ j : Fin N,
        (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) := by
      rw [← hK]
      exact hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz'
    have hl : a < z.2 := by rw [ha]; linarith [hboxes j,hj.2.1]
    have hu : z.2 < c := by rw [hc]; linarith [(d.subset hz).2.2]
    exact ⟨hball,hl,hu⟩
  · intro z hz
    have hz' : z ∈ ⋃ j : Fin N,
        (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) := by
      rw [← hK]
      exact hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz'
    apply hone z.2
    · linarith [hboxes j,hj.2.1]
    · linarith [(d.subset hz).2.2]
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem source_supported_cutoff_pairing_eq
    {n : ℕ} (d : PParabolic.CapacityDatum n) (μ : Measure (PParabolic.Capacity.continuation d))
    (hreg : μ.Regular) (hsupp : μ.support ⊆ Subtype.val ⁻¹' d.compactSet)
    (θ : ℝ → ℝ) (hθ : ∀ z ∈ d.compactSet, θ z.2 = 1)
    (v : PParabolic.Capacity.continuation d → ℝ) :
    (∫ z, θ z.val.2 * v z ∂μ) = ∫ z, v z ∂μ := by
  let _ : μ.Regular := hreg
  apply integral_congr_ae
  filter_upwards [μ.support_mem_ae_of_regular] with z hz
  have hk : z.val ∈ d.compactSet := hsupp hz
  rw [hθ z.val hk,one_mul]
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem initial_strip_cutoff_cancellation
    {n : ℕ} (B : Set (PParabolic.Space n)) (b ε : ℝ) (hε : 0 < ε)
    (q : PParabolic.Space n × ℝ → ℝ) (θ ψ : ℝ → ℝ)
    (hzero : ∀ x ∈ B, ∀ t ∈ Ioo b (b+ε), q (x,t) = 0)
    (heq : ∀ t, b+ε/2 ≤ t → θ t = ψ t) :
    ∀ z ∈ B ×ˢ Ioi b,
      q z * θ z.2 = q z * ψ z.2 ∧ q z * deriv θ z.2 = q z * deriv ψ z.2 := by
  intro z hz
  by_cases ht : z.2 < b+ε
  · have hq : q z = 0 := hzero z.1 hz.1 z.2 ⟨hz.2,ht⟩
    simp [hq]
  · have ht' : b+ε/2 < z.2 := by linarith
    have hθ : θ z.2 = ψ z.2 := heq z.2 ht'.le
    have hder : deriv θ z.2 = deriv ψ z.2 := by
      apply Filter.EventuallyEq.deriv_eq
      filter_upwards [eventually_gt_nhds ht'] with t ht
      exact heq t ht.le
    rw [hθ,hder]
    exact ⟨rfl,rfl⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem compact_potential_cutoff_derivative_pairing_tendsto_zero
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) (chi : ℝ → ℝ → ℝ)
    (hder : ∀ T t, |deriv (chi T) t| ≤ 2) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    Tendsto (fun T => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo T (T+1),
      deriv (chi T) z.2 * (q z * v z)) atTop (𝓝 0) := by
  dsimp only
  apply PParabolic.Capacity.Internal.Necessity.bounded_transition_integral_tendsto_zero (PParabolic.euclideanBall d.radius)
    (PParabolic.Analysis.isBounded_euclideanBall d.radius) (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet _
    (fun T t => deriv (chi T) t) 2 (by norm_num) hder
  intro ε hε
  let δ := min 1 ε
  have hδ : 0 < δ := lt_min zero_lt_one hε
  have hδone : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε := min_le_right _ _
  filter_upwards [PParabolic.Capacity.Internal.Necessity.compact_potential_height_forward_uniform_tail hn p hp d lambda hlambda hτ δ hδ] with t ht x hx
  obtain ⟨hq,hv⟩ := ht x hx
  rw [abs_mul]
  have hprod := mul_le_mul hq hv (abs_nonneg _) hδ.le
  nlinarith
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem coherent_gradient_zero_of_open_zero
    {n : ℕ} (p : PParabolic.Exponent) (Q : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q u G)
    (hz : ∀ z ∈ Q, u z = 0) : G =ᵐ[volume.restrict Q] (fun _ => 0) := by
  have hZero : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q u (fun _ => 0) := by
    refine ⟨aestronglyMeasurable_const, ?_⟩
    intro D hD b T hbt hc hs
    have hE := PParabolic.Equation.Internal.Comparison.constant_energy p
      (PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hbt hc) b T 0
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hE) _ EventuallyEq.rfl)
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz'
    exact (hz z (hs (subset_closure hz'))).symm
  obtain ⟨H,_hHm,_hHE,_hHi,huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hQ u hu
  have hHG := (huniq G hG.1 hG.2).1
  have hH0 := (huniq (fun _ => 0) hZero.1 hZero.2).1
  exact hHG.symm.trans hH0
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem height_pair_initial_strip_coherent_gradients_zero
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let U := PParabolic.Capacity.continuation d
    ∃ ε : ℝ, 0 < ε ∧ (∀ j, d.bottom+ε ≤ s j) ∧
      (∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom+ε),
        POne (x,t) = 0 ∧ PLambda (x,t) = 0) ∧
      ∀ (G1 gradL : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne G1 → PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda gradL →
        G1 =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (d.bottom+ε))] (fun _ => 0) ∧
        gradL =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (d.bottom+ε))] (fun _ => 0) := by
  classical
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
  let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let U := PParabolic.Capacity.continuation d
  obtain ⟨ε,hε,hzero,hboxes⟩ := height_pair_zero_strip_below_all_boxes hn p hp d lambda hlambda
    N x0 r s T hr hst hK
  obtain ⟨H1,HL,hraw1,hrawL,_henergy1,_henergyL,_huniq1,_huniqL,_hweak,_hlim1,_hlimL⟩ :=
    height_pair_actual_gradients_future_strong hn p hp d lambda hlambda
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (d.bottom+ε)
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hQU : Q ⊆ U := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hlocal1 : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q POne := by
    have h := hraw1.1.localBochnerSobolev
    refine ⟨h.1.mono_measure (Measure.restrict_mono hQU le_rfl),?_⟩
    intro D hD b T hbt hc hs
    exact h.2 D hD b T hbt hc (hs.trans hQU)
  have hlocalL : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q PLambda := by
    have h := hrawL.1.localBochnerSobolev
    refine ⟨h.1.mono_measure (Measure.restrict_mono hQU le_rfl),?_⟩
    intro D hD b T hbt hc hs
    exact h.2 D hD b T hbt hc (hs.trans hQU)
  refine ⟨ε,hε,hboxes,?_,?_⟩
  · intro x hx t ht
    exact ⟨(hzero x hx t ht).1,(hzero x hx t ht).2.1⟩
  · intro G1 gradL hG1 hgradL
    have hG1Q : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q POne G1 := by
      refine ⟨hG1.1.mono_measure (Measure.restrict_mono hQU le_rfl),?_⟩
      intro D hD b T hbt hc hs
      exact hG1.2 D hD b T hbt hc (hs.trans hQU)
    have hgradLQ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q PLambda gradL := by
      refine ⟨hgradL.1.mono_measure (Measure.restrict_mono hQU le_rfl),?_⟩
      intro D hD b T hbt hc hs
      exact hgradL.2 D hD b T hbt hc (hs.trans hQU)
    exact ⟨coherent_gradient_zero_of_open_zero p Q hQ POne hlocal1 G1 hG1Q
      (fun z hz => (hzero z.1 hz.1 z.2 hz.2).1),
      coherent_gradient_zero_of_open_zero p Q hQ PLambda hlocalL gradL hgradLQ
      (fun z hz => (hzero z.1 hz.1 z.2 hz.2).2.1)⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem initial_strip_spatial_cutoff_cancellation
    {n : ℕ} (p : PParabolic.Exponent) (B : Set (PParabolic.Space n)) (hB : MeasurableSet B)
    (b ε : ℝ) (hε : 0 < ε) (G W : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (θ ψ : ℝ → ℝ)
    (hG : G =ᵐ[volume.restrict (B ×ˢ Ioo b (b+ε))] (fun _ => 0))
    (heq : ∀ t, b+ε/2 ≤ t → θ t = ψ t) :
    (fun z : PParabolic.Space n × ℝ => θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (W z)) =ᵐ[
      volume.restrict (B ×ˢ Ioi b)]
    fun z => ψ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (W z) := by
  let Q := B ×ˢ Ioo b (b+ε)
  let U := B ×ˢ Ioi b
  have hQU : Q ⊆ U := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hQm : MeasurableSet Q := hB.prod measurableSet_Ioo
  have hUm : MeasurableSet U := hB.prod measurableSet_Ioi
  have hcond : ∀ᵐ z ∂volume.restrict U, z ∈ Q → G z = 0 := by
    apply (ae_restrict_iff' hQm).mp
    rw [Measure.restrict_restrict_of_subset hQU]
    exact hG
  filter_upwards [hcond,ae_restrict_mem hUm] with z hz hzU
  by_cases ht : z.2 < b+ε
  · have hzQ : z ∈ Q := ⟨hzU.1,hzU.2,ht⟩
    have hzero := hz hzQ
    simp [hzero,PParabolic.Equation.Internal.pFlux_zero]
  · have ht' : b+ε/2 ≤ z.2 := by linarith
    rw [heq z.2 ht']
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.terminal_cutoff_integrable_pairing_tendsto
    {n : ℕ} (μ : Measure (PParabolic.Space n × ℝ)) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : Integrable f μ) (chi : ℝ → ℝ → ℝ)
    (hchi : ∀ T, ContDiff ℝ (⊤ : ℕ∞) (chi T))
    (hleft : ∀ T t, t ≤ T → chi T t = 1)
    (hright : ∀ T t, T+1 ≤ t → chi T t = 0)
    (hder : ∀ T t, |deriv (chi T) t| ≤ 2) :
    Tendsto (fun T : ℝ => ∫ z, chi T z.2 * f z ∂μ) atTop (𝓝 (∫ z, f z ∂μ)) := by
  have hbound := PParabolic.Capacity.Internal.Necessity.terminal_cutoff_abs_le_two chi hchi hleft hright hder
  apply tendsto_integral_filter_of_dominated_convergence (fun z => 2 * ‖f z‖)
  · exact Eventually.of_forall fun T =>
      ((hchi T).continuous.measurable.comp measurable_snd).aestronglyMeasurable.mul hf.1
  · apply Eventually.of_forall
    intro T
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbound T z.2) (abs_nonneg _)
  · exact hf.norm.const_mul 2
  · filter_upwards [] with z
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop z.2] with T hT
    rw [hleft T z.2 hT, one_mul]
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem continuation_gradient_future_memLp
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : MemLp G p.q (volume.restrict (PParabolic.Capacity.continuation d)))
    (τ : ℝ) (hτ : 0 < τ) :
    MemLp (fun z : PParabolic.Space n × ℝ => ∫ u in Ioi z.2,
      (τ⁻¹ * Real.exp ((z.2-u)/τ)) • G (z.1,u)) p.q
      (volume.restrict (PParabolic.Capacity.continuation d)) := by
  let D := PParabolic.euclideanBall (n := n) d.radius
  let S : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioi d.bottom
  let Gext : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := S.indicator G
  have hmeasure : ((volume.restrict D).prod volume).restrict S =
      volume.restrict (PParabolic.Capacity.continuation d) := by
    rw [← Measure.prod_restrict (μ := volume.restrict D) (ν := volume)
      (s := univ) (t := Ioi d.bottom)]
    simp only [Measure.restrict_univ]
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hext : MemLp Gext p.q ((volume.restrict D).prod volume) := by
    change MemLp (S.indicator G) p.q ((volume.restrict D).prod volume)
    rw [memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioi).nullMeasurableSet,hmeasure]
    exact hG
  have hle : volume.restrict (PParabolic.Capacity.continuation d) ≤ ((volume.restrict D).prod volume) := by
    rw [← hmeasure]
    exact Measure.restrict_le_self
  have havg := (PParabolic.Capacity.Internal.memLp_forward_exponential_future (volume.restrict D) p hext hτ).mono_measure hle
  apply (memLp_congr_ae ?_).mp havg
  have hopen : MeasurableSet (PParabolic.Capacity.continuation d) :=
    ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi).measurableSet
  filter_upwards [ae_restrict_mem hopen] with z hz
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have huS : (z.1,u) ∈ S := ⟨mem_univ _,
    lt_trans (show d.bottom < z.2 from hz.2) (show z.2 < u from hu)⟩
  rw [show Gext (z.1,u) = G (z.1,u) from indicator_of_mem huS _]
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem flux_pairing_limit_of_strong_gradient
    {n : ℕ} (p : PParabolic.Exponent) (μ : Measure (PParabolic.Space n × ℝ))
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (W : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : MemLp G p.q μ) (hH : MemLp H p.q μ)
    (hW : ∀ τ, 0 < τ → MemLp (W τ) p.q μ)
    (hlim : Tendsto (fun τ : ℝ => eLpNorm (W τ - H) p.q μ) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    Tendsto (fun τ : ℝ => ∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) (W τ z) ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z) ∂μ)) := by
  have hflux : MemLp (fun z => PParabolic.Equation.pFlux p (G z)) p.dual.q μ := PParabolic.Equation.Internal.memLp_pFlux p hG
  have hHintegral := PParabolic.Analysis.Internal.integrable_dual_inner p hflux hH
  let C : ℝ := ‖hG.toLp G‖ ^ (p.val-1)
  have hreal : Tendsto (fun τ : ℝ => (eLpNorm (W τ-H) p.q μ).toReal)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hc := (ENNReal.tendsto_toReal (show (0:ℝ≥0∞) ≠ ∞ by simp)).comp hlim
    simpa only [Function.comp_def,ENNReal.toReal_zero] using hc
  have hbound : ∀ᶠ τ in 𝓝[>] (0:ℝ),
      ‖(∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) ((W τ-H) z) ∂μ)‖ ≤
        C * (eLpNorm (W τ-H) p.q μ).toReal := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hD : MemLp (W τ-H) p.q μ := (hW τ hτ).sub hH
    have hh := PParabolic.Existence.Internal.abs_integral_pFlux_inner_le p (hG.toLp G) (hD.toLp (W τ-H))
    have he : (∫ z, inner ℝ (PParabolic.Equation.pFlux p (hG.toLp G z)) (hD.toLp (W τ-H) z) ∂μ) =
        ∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) ((W τ-H) z) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hG.coeFn_toLp,hD.coeFn_toLp] with z hzG hzD
      rw [hzG,hzD]
    rw [he] at hh
    simpa only [Real.norm_eq_abs,C,Lp.norm_toLp] using hh
  have hzero : Tendsto (fun τ : ℝ => ∫ z,
      inner ℝ (PParabolic.Equation.pFlux p (G z)) ((W τ-H) z) ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    squeeze_zero_norm' hbound (by simpa using hreal.const_mul C)
  have hsum := hzero.add_const (∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z) ∂μ)
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hWintegral := PParabolic.Analysis.Internal.integrable_dual_inner p hflux (hW τ hτ)
  have he : (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) ((W τ-H) z)) =
      (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (W τ z) - inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z)) := by
    funext z
    simp only [Pi.sub_apply,inner_sub_right]
  rw [he,integral_sub hWintegral hHintegral]
  ring
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem compact_potential_riesz_gradient_future_strong_memLp
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let U := PParabolic.Capacity.continuation d
    ∃ (μ : Measure U) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsLocallyFiniteMeasure μ ∧ μ.Regular ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P J ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val z) = ∫ z : U, φ.val z.val ∂μ) ∧
      MemLp J p.q (volume.restrict U) ∧
      (∀ τ : ℝ, 0 < τ → MemLp (fun z : PParabolic.Space n × ℝ => ∫ u in Ioi z.2,
        (τ⁻¹ * Real.exp ((z.2-u)/τ)) • J (z.1,u)) p.q (volume.restrict U)) ∧
      Tendsto (fun τ : ℝ => eLpNorm (fun z : PParabolic.Space n × ℝ =>
        (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • J (z.1,u)) - J z)
        p.q (volume.restrict U)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  dsimp only
  obtain ⟨μ,J,_H,hμloc,hμreg,hJ,hrep,_hraw,_hHJ,_havg,_hweak,hstrong⟩ :=
    compact_potential_riesz_gradient_future_strong hn p hp d
  obtain ⟨H,hraw,henergy,huniq,_hweak2,_hstrong2⟩ :=
    compact_potential_actual_gradient_future_strong hn p (Or.inr hp) d
  have hHlp : MemLp H p.q (volume.restrict (PParabolic.Capacity.continuation d)) :=
    (integrable_norm_rpow_iff hraw.1.2.1 p.q_ne_zero p.q_lt_top.ne).mp (by
      simpa only [p.q_toReal] using henergy)
  have hJlp : MemLp J p.q (volume.restrict (PParabolic.Capacity.continuation d)) :=
    hHlp.ae_eq (huniq J hJ)
  exact ⟨μ,J,hμloc,hμreg,hJ,hrep,hJlp,
    fun τ hτ => continuation_gradient_future_memLp p d J hJlp τ hτ,hstrong⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem height_pair_riesz_spatial_pairing_limits
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let U := PParabolic.Capacity.continuation d
    ∃ (μOne μLambda : Measure U) (JOne JLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsLocallyFiniteMeasure μOne ∧ μOne.Regular ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne JOne ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val z) = ∫ z : U, φ.val z.val ∂μOne) ∧
      IsLocallyFiniteMeasure μLambda ∧ μLambda.Regular ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda JLambda ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val z) = ∫ z : U, φ.val z.val ∂μLambda) ∧
      let AOne : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun τ z => ∫ u in Ioi z.2,
        (τ⁻¹ * Real.exp ((z.2-u)/τ)) • JOne (z.1,u)
      let ALambda : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun τ z => ∫ u in Ioi z.2,
        (τ⁻¹ * Real.exp ((z.2-u)/τ)) • JLambda (z.1,u)
      MemLp JOne p.q (volume.restrict U) ∧ MemLp JLambda p.q (volume.restrict U) ∧
      Tendsto (fun τ : ℝ => ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (AOne τ z))
        (𝓝[>] (0:ℝ)) (𝓝 (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (JOne z))) ∧
      Tendsto (fun τ : ℝ => ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (ALambda τ z))
        (𝓝[>] (0:ℝ)) (𝓝 (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (JLambda z))) ∧
      Tendsto (fun τ : ℝ => ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (AOne τ z))
        (𝓝[>] (0:ℝ)) (𝓝 (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (JOne z))) ∧
      Tendsto (fun τ : ℝ => ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (ALambda τ z))
        (𝓝[>] (0:ℝ)) (𝓝 (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (JLambda z))) := by
  classical
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  obtain ⟨μ1,J1,h1loc,h1reg,h1coh,h1rep,h1lp,h1avg,h1lim⟩ :=
    compact_potential_riesz_gradient_future_strong_memLp hn p hp dOne
  obtain ⟨μL,JL,hLloc,hLreg,hLcoh,hLrep,hLlp,hLavg,hLlim⟩ :=
    compact_potential_riesz_gradient_future_strong_memLp hn p hp dLambda
  let U := PParabolic.Capacity.continuation d
  let A1 : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun τ z => ∫ u in Ioi z.2,
    (τ⁻¹ * Real.exp ((z.2-u)/τ)) • J1 (z.1,u)
  let AL : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun τ z => ∫ u in Ioi z.2,
    (τ⁻¹ * Real.exp ((z.2-u)/τ)) • JL (z.1,u)
  have h11 := flux_pairing_limit_of_strong_gradient p (volume.restrict U) J1 J1 A1
    h1lp h1lp h1avg (by exact h1lim)
  have h1L := flux_pairing_limit_of_strong_gradient p (volume.restrict U) J1 JL AL
    h1lp hLlp hLavg (by exact hLlim)
  have hL1 := flux_pairing_limit_of_strong_gradient p (volume.restrict U) JL J1 A1
    hLlp h1lp h1avg (by exact h1lim)
  have hLL := flux_pairing_limit_of_strong_gradient p (volume.restrict U) JL JL AL
    hLlp hLlp hLavg (by exact hLlim)
  exact ⟨μ1,μL,J1,JL,h1loc,h1reg,h1coh,h1rep,hLloc,hLreg,hLcoh,hLrep,h1lp,hLlp,
    h11,h1L,hL1,hLL⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem flux_pairing_energy_holder
    {n : ℕ} (p : PParabolic.Exponent) (μ : Measure (PParabolic.Space n × ℝ))
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hG : MemLp G p.q μ) (hH : MemLp H p.q μ) :
    Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z)) μ ∧
    |∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z) ∂μ| ≤
      (∫ z, ‖G z‖^p.val ∂μ)^((p.val-1)/p.val) *
      (∫ z, ‖H z‖^p.val ∂μ)^(1/p.val) := by
  have hflux : MemLp (fun z => PParabolic.Equation.pFlux p (G z)) p.dual.q μ := PParabolic.Equation.Internal.memLp_pFlux p hG
  refine ⟨PParabolic.Analysis.Internal.integrable_dual_inner p hflux hH,?_⟩
  let g := hG.toLp G
  let h := hH.toLp H
  have hEg : ‖g‖^p.val = ∫ z, ‖G z‖^p.val ∂μ := by
    rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p g]
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp] with z hz
    rw [hz]
  have hEh : ‖h‖^p.val = ∫ z, ‖H z‖^p.val ∂μ := by
    rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p h]
    apply integral_congr_ae
    filter_upwards [hH.coeFn_toLp] with z hz
    rw [hz]
  have hrootG : (∫ z, ‖G z‖^p.val ∂μ)^((p.val-1)/p.val) = ‖g‖^(p.val-1) := by
    rw [← hEg, ← Real.rpow_mul (norm_nonneg g)]
    have he : p.val * ((p.val-1)/p.val) = p.val-1 := by field_simp [p.pos.ne']
    rw [he]
  have hrootH : (∫ z, ‖H z‖^p.val ∂μ)^(1/p.val) = ‖h‖ := by
    rw [← hEh, ← Real.rpow_mul (norm_nonneg h), mul_one_div_cancel p.pos.ne', Real.rpow_one]
  rw [hrootG,hrootH]
  have hh := PParabolic.Existence.Internal.abs_integral_pFlux_inner_le p g h
  have he : (∫ z, inner ℝ (PParabolic.Equation.pFlux p (g z)) (h z) ∂μ) =
      ∫ z, inner ℝ (PParabolic.Equation.pFlux p (G z)) (H z) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp,hH.coeFn_toLp] with z hzG hzH
    rw [hzG,hzH]
  rw [he] at hh
  exact hh
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem height_pair_riesz_spatial_pairing_limits_and_holder
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let U := PParabolic.Capacity.continuation d
    ∃ (μOne μLambda : Measure U) (JOne JLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsLocallyFiniteMeasure μOne ∧ μOne.Regular ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne JOne ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val z) = ∫ z : U, φ.val z.val ∂μOne) ∧
      IsLocallyFiniteMeasure μLambda ∧ μLambda.Regular ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda JLambda ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val z) = ∫ z : U, φ.val z.val ∂μLambda) ∧
      let AOne : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun τ z => ∫ u in Ioi z.2,
        (τ⁻¹ * Real.exp ((z.2-u)/τ)) • JOne (z.1,u)
      let ALambda : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun τ z => ∫ u in Ioi z.2,
        (τ⁻¹ * Real.exp ((z.2-u)/τ)) • JLambda (z.1,u)
      MemLp JOne p.q (volume.restrict U) ∧ MemLp JLambda p.q (volume.restrict U) ∧
      Tendsto (fun τ : ℝ => ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (AOne τ z))
        (𝓝[>] (0:ℝ)) (𝓝 (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (JOne z))) ∧
      Tendsto (fun τ : ℝ => ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (ALambda τ z))
        (𝓝[>] (0:ℝ)) (𝓝 (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (JLambda z))) ∧
      Tendsto (fun τ : ℝ => ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (AOne τ z))
        (𝓝[>] (0:ℝ)) (𝓝 (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (JOne z))) ∧
      Tendsto (fun τ : ℝ => ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (ALambda τ z))
        (𝓝[>] (0:ℝ)) (𝓝 (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (JLambda z))) ∧
      |∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (JLambda z)| ≤
        (∫ z in U, ‖JOne z‖^p.val)^((p.val-1)/p.val) *
          (∫ z in U, ‖JLambda z‖^p.val)^(1/p.val) ∧
      |∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (JOne z)| ≤
        (∫ z in U, ‖JLambda z‖^p.val)^((p.val-1)/p.val) *
          (∫ z in U, ‖JOne z‖^p.val)^(1/p.val) := by
  dsimp only
  obtain ⟨μ1,μL,J1,JL,h1loc,h1reg,h1coh,h1rep,hLloc,hLreg,hLcoh,hLrep,h1lp,hLlp,
    h11,h1L,hL1,hLL⟩ := height_pair_riesz_spatial_pairing_limits hn p hp d lambda hlambda
  exact ⟨μ1,μL,J1,JL,h1loc,h1reg,h1coh,h1rep,hLloc,hLreg,hLcoh,hLrep,h1lp,hLlp,
    h11,h1L,hL1,hLL,(flux_pairing_energy_holder p _ J1 JL h1lp hLlp).2,
    (flux_pairing_energy_holder p _ JL J1 hLlp h1lp).2⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem nonpositive_extended_time_limit_implies_spatial_sign
    (S X : ℝ → ℝ) (L : ℝ → EReal) (x : ℝ)
    (hS : Tendsto S (𝓝[>] (0:ℝ)) (𝓝 0))
    (hX : Tendsto X (𝓝[>] (0:ℝ)) (𝓝 x))
    (hidentity : ∀ᶠ τ in 𝓝[>] (0:ℝ), (S τ : EReal) = L τ + (X τ : EReal))
    (hsign : ∀ᶠ τ in 𝓝[>] (0:ℝ), L τ ≤ 0) :
    0 ≤ x := by
  apply le_of_tendsto_of_tendsto hS hX
  filter_upwards [hidentity,hsign] with τ hid hs
  apply EReal.coe_le_coe_iff.mp
  calc
    (S τ : EReal) = L τ + (X τ : EReal) := hid
    _ ≤ 0 + (X τ : EReal) := by simpa only [add_comm] using add_le_add_right hs (X τ : EReal)
    _ = (X τ : EReal) := zero_add _
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem terminal_pairing_identifies_extended_time
    (S x : ℝ) (K E X : ℝ → ℝ) (L : EReal)
    (hE : Tendsto E atTop (𝓝 0)) (hX : Tendsto X atTop (𝓝 x))
    (hK : Tendsto (fun T => (K T : EReal)) atTop (𝓝 L))
    (hid : ∀ᶠ T in atTop, S = K T + E T + X T) :
    L = ((S-x : ℝ) : EReal) ∧ (L ≤ 0 → S ≤ x) := by
  have hreal : Tendsto K atTop (𝓝 (S-x)) := by
    have h := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => S) atTop (𝓝 S)).sub hE).sub hX
    simp only [sub_zero] at h
    apply h.congr'
    filter_upwards [hid] with T hT
    linarith
  have hereal : Tendsto (fun T => (K T : EReal)) atTop (𝓝 ((S-x : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr hreal
  have hL : L = ((S-x : ℝ) : EReal) := tendsto_nhds_unique hK hereal
  refine ⟨hL,?_⟩
  intro hnonpos
  have hs : ((S-x : ℝ) : EReal) ≤ ((0:ℝ) : EReal) := by simpa only [EReal.coe_zero,← hL] using hnonpos
  have hreal' : S-x ≤ 0 := EReal.coe_le_coe_iff.mp hs
  linarith
end Wiener.Necessity
end

public section
noncomputable section
open Filter Wiener
open scoped Topology
namespace Wiener.Necessity

private theorem cross_energy_from_pairing_limits
    (p : PParabolic.Exponent) (lambda E₁ EL FoneL FLone : ℝ)
    (hLam : 0 ≤ lambda) (hE₁ : 0 ≤ E₁) (hEL : 0 ≤ EL)
    (S A B C D : ℝ → ℝ)
    (hS : Tendsto S (𝓝[>] (0:ℝ)) (𝓝 0))
    (hA : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 E₁))
    (hB : Tendsto B (𝓝[>] (0:ℝ)) (𝓝 FoneL))
    (hC : Tendsto C (𝓝[>] (0:ℝ)) (𝓝 FLone))
    (hD : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 EL))
    (hineq : ∀ᶠ τ in 𝓝[>] (0:ℝ),
      S τ ≤ lambda * (B τ + C τ) - D τ - lambda^2 * A τ)
    (hBbound : |FoneL| ≤ E₁^((p.val-1)/p.val)*EL^(1/p.val))
    (hCbound : |FLone| ≤ EL^((p.val-1)/p.val)*E₁^(1/p.val)) :
    EL + lambda^2*E₁ ≤ lambda*(E₁^((p.val-1)/p.val)*EL^(1/p.val) +
      EL^((p.val-1)/p.val)*E₁^(1/p.val)) ∧
    ∃ Cₚ : ℝ, 0 ≤ Cₚ ∧ EL ≤ Cₚ*(lambda^p.val + lambda^(p.val/(p.val-1)))*E₁ := by
  have hlimit : Tendsto (fun τ : ℝ => lambda * (B τ + C τ) - D τ - lambda^2 * A τ)
      (𝓝[>] (0:ℝ)) (𝓝 (lambda * (FoneL + FLone) - EL - lambda^2 * E₁)) :=
    (((tendsto_const_nhds.mul (hB.add hC)).sub hD).sub (tendsto_const_nhds.mul hA))
  have hsign := le_of_tendsto_of_tendsto hS hlimit hineq
  have hB' := le_abs_self FoneL
  have hC' := le_abs_self FLone
  have hcross : EL + lambda^2*E₁ ≤ lambda*(E₁^((p.val-1)/p.val)*EL^(1/p.val) +
      EL^((p.val-1)/p.val)*E₁^(1/p.val)) := by
    have hm : lambda * (FoneL + FLone) ≤ lambda *
        (E₁^((p.val-1)/p.val)*EL^(1/p.val) +
          EL^((p.val-1)/p.val)*E₁^(1/p.val)) :=
      mul_le_mul_of_nonneg_left (by linarith) hLam
    linarith
  refine ⟨hcross, ?_⟩
  obtain ⟨Cₚ,hCₚ,hyoung⟩ := PParabolic.Capacity.Internal.Necessity.height_cross_energy_source_young_absorption p
  exact ⟨Cₚ,hCₚ,hyoung lambda E₁ EL hLam hE₁ hEL hcross⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem height_pair_constructed_cutoff_riesz_identity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    ∃ chi : ℝ → ℝ → ℝ,
      (∀ R, ContDiff ℝ (⊤ : ℕ∞) (chi R)) ∧
      (∀ R t, t ≤ R → chi R t = 1) ∧
      (∀ R t, R+1 ≤ t → chi R t = 0) ∧
      (∀ R t, |deriv (chi R) t| ≤ 2) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, d.bottom+ε < R → d.top < R →
      ∃ a c : ℝ, d.bottom < a ∧ a < c ∧ ∃ θ : ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo a c ∧
        d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c ∧
        (∀ z ∈ d.compactSet, θ z.2 = 1) ∧
        (∀ t, t ≤ d.bottom+ε/4 → θ t = 0) ∧
        (∀ t, d.bottom+ε/2 ≤ t → θ t = chi R t) ∧
      ∀ τ : ℝ, 0 < τ →
        let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
        let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
        let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
          (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
        let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
          (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
        let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
        let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
          τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
        let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
        let D : PParabolic.Space n × ℝ → ℝ := fun z =>
          deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
        let U := PParabolic.Capacity.continuation d
        let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
        ∃ (HOne HLambda JOne JLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
          (μOne μLambda : Measure U),
          let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
            (lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HOne (z.1,u)) -
              ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HLambda (z.1,u))
          PParabolic.IsWeakSupersolutionWith p U POne HOne ∧
          PParabolic.IsWeakSupersolutionWith p U PLambda HLambda ∧
          IsLocallyFiniteMeasure μOne ∧ μOne.Regular ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne JOne ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val) (volume.restrict U) ∧
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val z) = ∫ z : U, φ.val z.val ∂μOne) ∧
          μOne.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
          IsLocallyFiniteMeasure μLambda ∧ μLambda.Regular ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda JLambda ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val) (volume.restrict U) ∧
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val z) = ∫ z : U, φ.val z.val ∂μLambda) ∧
          μLambda.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
          ((∫ z in Q, -POne z * ((-lambda) • D) z +
              inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (((-lambda) • G) z)) +
            (∫ z in Q, -PLambda z * D z + inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (G z)) =
            (∫ z : U, -lambda * v z.val ∂μOne) + ∫ z : U, v z.val ∂μLambda) := by
  obtain ⟨ρ,hρ,hρc,hρs,hρb,hρm,chi,hshape,hchi,hleft,hright,hder⟩ :=
    PParabolic.Capacity.Internal.Necessity.exists_smooth_terminal_cutoff_family
  obtain ⟨ε,hε,_hboxes,hcut⟩ := height_pair_riesz_terminal_cutoff_compatible
    hn p hp d lambda hlambda N x0 r s T hr hst hK
  refine ⟨chi,hchi,hleft,hright,hder,ε,hε,?_⟩
  intro R hR htop
  obtain ⟨a,c,hba,hac,θ,hθ,hθc,hθs,hKQ,hθK,hzero,heq⟩ :=
    hcut R hR htop chi hchi hleft hright
  refine ⟨a,c,hba,hac,θ,hθ,hθc,hθs,hKQ,hθK,hzero,heq,?_⟩
  intro τ hτ
  dsimp only
  obtain ⟨H1,HL,ψ,μ1,μL,J1,JL,h⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_regularized_riesz_pairings hn p hp d lambda τ a c
      hlambda hτ hba hac N x0 r s T hr hK hKQ θ hθ hθc hθs
  refine ⟨H1,HL,J1,JL,μ1,μL,?_⟩
  dsimp only at h ⊢
  tauto
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Wiener Wiener.LocalEnergy.Weak
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_potential_riesz_source_unique
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (μ ν : Measure (PParabolic.Capacity.continuation d))
    (hμloc : IsLocallyFiniteMeasure μ) (hμreg : μ.Regular)
    (hνloc : IsLocallyFiniteMeasure ν) (hνreg : ν.Regular)
    (hμ : ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
        (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G φ.val)
          (volume.restrict (PParabolic.Capacity.continuation d)) ∧
        (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G φ.val z) =
          ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ)
    (hν : ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
        (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G φ.val)
          (volume.restrict (PParabolic.Capacity.continuation d)) ∧
        (∫ z in PParabolic.Capacity.continuation d, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
          (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G φ.val z) =
          ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂ν) : μ = ν := by
  obtain ⟨m,_hm,huniq⟩ := (PParabolic.Capacity.Internal.Necessity.compactPotentialSource_weakRiesz hn p (Or.inr hp) d).2.2.2.2
  exact (huniq μ ⟨hμloc,hμreg,hμ⟩).trans (huniq ν ⟨hνloc,hνreg,hν⟩).symm
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Wiener Wiener.LocalEnergy.Weak
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq
    {n : ℕ} (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (P : PParabolic.Space n × ℝ → ℝ) (H J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hH : PParabolic.IsWeakSupersolutionWith p U P H)
    (hJ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P J) : H =ᵐ[volume.restrict U] J := by
  obtain ⟨_,_,_,_,huniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU _
    hH.1.localBochnerSobolev
  exact (huniq H hH.1.coherent.1 hH.1.coherent.2).1.symm.trans (huniq J hJ.1 hJ.2).1

private theorem raw_coherent_future_gradient_ae_eq
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n)
    (P : PParabolic.Space n × ℝ → ℝ) (H J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hH : PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d) P H)
    (hJ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) P J) (τ : ℝ) :
    (fun z : PParabolic.Space n × ℝ => ∫ u in Ioi z.2,
      (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H (z.1,u)) =ᵐ[volume.restrict (PParabolic.Capacity.continuation d)]
    fun z => ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • J (z.1,u) := by
  apply compact_potential_future_gradient_congr_ae d H J
  apply PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq p (PParabolic.Capacity.continuation d)
    ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi) P H J hH hJ
end Wiener.Necessity
end
public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem height_pair_cutoff_riesz_identity_fixed_sources
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let U := PParabolic.Capacity.continuation d
    ∃ μOne μLambda : Measure U,
      Tendsto (fun τ : ℝ => ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μOne) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun τ : ℝ => ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μLambda) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun τ : ℝ => (∫ z : U, -lambda * (τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))) ∂μOne) +
        ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
          q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μLambda) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    ∃ chi : ℝ → ℝ → ℝ,
      (∀ R, ContDiff ℝ (⊤ : ℕ∞) (chi R)) ∧
      (∀ R t, t ≤ R → chi R t = 1) ∧
      (∀ R t, R+1 ≤ t → chi R t = 0) ∧
      (∀ R t, |deriv (chi R) t| ≤ 2) ∧
      (∀ τ : ℝ, 0 < τ →
        let v : PParabolic.Space n × ℝ → ℝ := fun z =>
          τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
        ∃ L : EReal,
          Tendsto (fun R => ((∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (R+1),
            chi R z.2 * (q z * ((v z-q z)/τ)) : ℝ) : EReal)) atTop (𝓝 L) ∧ L ≤ 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ R : ℝ, d.bottom+ε < R → d.top < R →
      ∃ a c : ℝ, d.bottom < a ∧ a < c ∧ ∃ θ : ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo a c ∧
        d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c ∧
        (∀ z ∈ d.compactSet, θ z.2 = 1) ∧
        (∀ t, t ≤ d.bottom+ε/4 → θ t = 0) ∧
        (∀ t, d.bottom+ε/2 ≤ t → θ t = chi R t) ∧
      ∀ τ : ℝ, 0 < τ →
        let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
        let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
        let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
          (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
        let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
          (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
        let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
        let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
          τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
        let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
        let D : PParabolic.Space n × ℝ → ℝ := fun z =>
          deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
        let U := PParabolic.Capacity.continuation d
        let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
        ∃ (HOne HLambda JOne JLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
            (lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HOne (z.1,u)) -
              ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HLambda (z.1,u))
          PParabolic.IsWeakSupersolutionWith p U POne HOne ∧
          PParabolic.IsWeakSupersolutionWith p U PLambda HLambda ∧
          IsLocallyFiniteMeasure μOne ∧ μOne.Regular ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne JOne ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val) (volume.restrict U) ∧
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val z) = ∫ z : U, φ.val z.val ∂μOne) ∧
          μOne.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
          IsLocallyFiniteMeasure μLambda ∧ μLambda.Regular ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda JLambda ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val) (volume.restrict U) ∧
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val z) = ∫ z : U, φ.val z.val ∂μLambda) ∧
          μLambda.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
          MemLp D 2 (volume.restrict Q) ∧ MemLp G p.q (volume.restrict Q) ∧
          Integrable (fun z => q z * D z) (volume.restrict Q) ∧
          Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (G z)) (volume.restrict Q) ∧
          Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (G z)) (volume.restrict Q) ∧
          HOne =ᵐ[volume.restrict U] JOne ∧ HLambda =ᵐ[volume.restrict U] JLambda ∧
          ((fun z : PParabolic.Space n × ℝ => ∫ u in Ioi z.2,
            (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HOne (z.1,u)) =ᵐ[volume.restrict U]
            fun z => ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • JOne (z.1,u)) ∧
          ((fun z : PParabolic.Space n × ℝ => ∫ u in Ioi z.2,
            (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HLambda (z.1,u)) =ᵐ[volume.restrict U]
            fun z => ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • JLambda (z.1,u)) ∧
          ((∫ z in Q, -POne z * ((-lambda) • D) z +
              inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (((-lambda) • G) z)) +
            (∫ z in Q, -PLambda z * D z + inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (G z)) =
            (∫ z : U, -lambda * v z.val ∂μOne) + ∫ z : U, v z.val ∂μLambda) ∧
          ((∫ z in Q, -POne z * ((-lambda) • D) z +
              inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (((-lambda) • G) z)) +
            (∫ z in Q, -PLambda z * D z + inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (G z)) =
            (∫ z : U, -lambda * avg z.val ∂μOne) + ∫ z : U, avg z.val ∂μLambda) ∧
          ((∫ z in Q, q z * D z) - lambda *
              (∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (G z)) +
              (∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (G z)) =
            (∫ z : U, -lambda * avg z.val ∂μOne) + ∫ z : U, avg z.val ∂μLambda) := by
  dsimp only
  obtain ⟨μ1,μL,h1loc,h1reg,h1rep,hLloc,hLreg,hLrep,hlim1,hlimL,_⟩ :=
    height_comparison_actual_riesz_pairing_tendsto hn p hp d lambda hlambda N x0 r s T hr hst hK
  obtain ⟨chi,hchi,hleft,hright,hder,ε,hε,hcut⟩ :=
    height_pair_constructed_cutoff_riesz_identity hn p hp d lambda hlambda N x0 r s T hr hst hK
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
    lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  have htime : ∀ τ : ℝ, 0 < τ →
      let v : PParabolic.Space n × ℝ → ℝ := fun z =>
        τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
      ∃ L : EReal, Tendsto (fun R => ((∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (R+1),
        chi R z.2 * (q z * ((v z-q z)/τ)) : ℝ) : EReal)) atTop (𝓝 L) ∧ L ≤ 0 := by
    intro τ hτ
    dsimp only
    have h := PParabolic.Capacity.Internal.Necessity.compact_potential_forward_source_smooth_cutoff_identity hn p hp d lambda hlambda hτ
      N x0 r s T hr hst hK chi hchi hleft hright hder
    dsimp only at h
    obtain ⟨_,_,_,_,_,_,_,A,D,_,_,_,_,_,_,hKlim,hneg⟩ := h
    exact ⟨(A : EReal)-D,hKlim,hneg⟩
  have hsum := (hlim1.const_mul (-lambda)).add hlimL
  simp only [mul_zero, zero_add] at hsum
  have hsourceSum : Tendsto (fun τ : ℝ =>
      (∫ z : PParabolic.Capacity.continuation d, -lambda * (τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))) ∂μ1) +
      ∫ z : PParabolic.Capacity.continuation d, τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μL)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [integral_const_mul] using hsum
  refine ⟨μ1,μL,hlim1,hlimL,hsourceSum,chi,hchi,hleft,hright,hder,htime,ε,hε,?_⟩
  intro R hR htop
  obtain ⟨a,c,hba,hac,θ,hθ,hθc,hθs,hKQ,hθK,hzero,heq,hpair⟩ := hcut R hR htop
  refine ⟨a,c,hba,hac,θ,hθ,hθc,hθs,hKQ,hθK,hzero,heq,?_⟩
  intro τ hτ
  dsimp only at hpair ⊢
  obtain ⟨H1,HL,J1,JL,ν1,νL,hraw1,hrawL,hn1loc,hn1reg,hj1,hn1rep,hs1,
    hnLloc,hnLreg,hjL,hnLrep,hsL,hidentity⟩ := hpair τ hτ
  have heq1 : ν1 = μ1 := PParabolic.Capacity.Internal.Necessity.compact_potential_riesz_source_unique hn p hp dOne ν1 μ1
    hn1loc hn1reg h1loc h1reg ⟨J1,hj1,hn1rep⟩ h1rep
  have heqL : νL = μL := PParabolic.Capacity.Internal.Necessity.compact_potential_riesz_source_unique hn p hp dLambda νL μL
    hnLloc hnLreg hLloc hLreg ⟨JL,hjL,hnLrep⟩ hLrep
  subst ν1
  subst νL
  have hD := (PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_time_composition hn p hp d lambda hlambda hτ
    a c hba θ hθ hθc hac hθs).2.2.1.2.2
  have hgrad1 := PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq p (PParabolic.Capacity.continuation d)
    ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi) _ H1 J1 hraw1 hj1
  have hgradL := PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq p (PParabolic.Capacity.continuation d)
    ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi) _ HL JL hrawL hjL
  have havg1 := compact_potential_future_gradient_congr_ae d H1 J1 hgrad1 τ
  have havgL := compact_potential_future_gradient_congr_ae d HL JL hgradL τ
  obtain ⟨HA,HB,hrawA,hrawB,_hv,_hD,hG,_⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_smooth_approximation_all_intervals hn p hp d lambda τ a c
      hlambda hτ hba hac N x0 r s T hr hK hKQ θ hθ hθc hθs
  have hA := raw_coherent_future_gradient_ae_eq p d _ HA J1 hrawA hj1 τ
  have hB := raw_coherent_future_gradient_ae_eq p d _ HB JL hrawB hjL τ
  have hsub : PParabolic.euclideanBall d.radius ×ˢ Ioo a c ⊆ PParabolic.Capacity.continuation d := by
    intro z hz
    exact ⟨hz.1,hba.trans hz.2.1⟩
  have hA' := hA.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hB' := hB.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have h1' := havg1.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hL' := havgL.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hG' : MemLp (fun z : PParabolic.Space n × ℝ => θ z.2 •
      (lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H1 (z.1,u)) -
        ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HL (z.1,u)))
      p.q (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)) := hG.ae_eq (by
    filter_upwards [hA',hB',h1',hL'] with z hzA hzB hz1 hzL
    rw [hzA,hzB,hz1,hzL])
  have hq := (PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_memLp hn p hp d lambda hlambda hτ a c hba).1
  change MemLp q 2 (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)) at hq
  change MemLp (fun z => deriv θ z.2 *
      (τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)) + θ z.2 *
      (((τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)) - q z)/τ))
      2 (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)) at hD
  have hqD : Integrable (fun z => q z * (deriv θ z.2 *
      (τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)) + θ z.2 *
      (((τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)) - q z)/τ)))
      (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)) := by
    exact hq.integrable_mul hD
  have hJ1 := PParabolic.Capacity.Internal.Necessity.compactPotential_any_coherent_gradient_slab_memLp hn p hp dOne a c hba.le hac J1 hj1
  have hJL := PParabolic.Capacity.Internal.Necessity.compactPotential_any_coherent_gradient_slab_memLp hn p hp dLambda a c hba.le hac JL hjL
  have hflux1 := PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hJ1) hG'
  have hfluxL := PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hJL) hG'
  refine ⟨H1,HL,J1,JL,hraw1,hrawL,hn1loc,hn1reg,hj1,hn1rep,hs1,
    hnLloc,hnLreg,hjL,hnLrep,hsL,hD,hG',hqD,hflux1,hfluxL,hgrad1,hgradL,havg1,havgL,hidentity,?_,?_⟩
  let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
  have hcut1 := source_supported_cutoff_pairing_eq d μ1 hn1reg hs1 θ hθK
    (fun z => -lambda * avg z.val)
  have hcutL := source_supported_cutoff_pairing_eq d μL hnLreg hsL θ hθK
    (fun z => avg z.val)
  have hcut1' : (∫ z, -lambda * (θ z.val.2 * avg z.val) ∂μ1) =
      ∫ z, -lambda * avg z.val ∂μ1 := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hcut1
  rw [hidentity]
  change (∫ z, -lambda * (θ z.val.2 * avg z.val) ∂μ1) +
    (∫ z, θ z.val.2 * avg z.val ∂μL) = _
  rw [hcut1',hcutL]
  · let Q := PParabolic.euclideanBall (n := n) d.radius ×ˢ Ioo a c
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
    let P1 : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PL : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let Dt : PParabolic.Space n × ℝ → ℝ := fun z => deriv θ z.2 *
      (τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)) + θ z.2 *
      (((τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)) - q z)/τ)
    let Gt : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
      (lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H1 (z.1,u)) -
        ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HL (z.1,u))
    have hP1 := PParabolic.Capacity.Internal.Necessity.compactPotential_memLp_two_full_ball_slab hn p hp dOne a c hba
    have hPL := PParabolic.Capacity.Internal.Necessity.compactPotential_memLp_two_full_ball_slab hn p hp dLambda a c hba
    change MemLp P1 2 (volume.restrict Q) at hP1
    change MemLp PL 2 (volume.restrict Q) at hPL
    change MemLp Dt 2 (volume.restrict Q) at hD
    have hP1D : Integrable (fun z => P1 z * Dt z) (volume.restrict Q) := by
      exact hP1.integrable_mul hD
    have hPLD : Integrable (fun z => PL z * Dt z) (volume.restrict Q) := by
      exact hPL.integrable_mul hD
    change Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (Gt z)) (volume.restrict Q) at hflux1
    change Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (JL z)) (Gt z)) (volume.restrict Q) at hfluxL
    have hL1 : Integrable (fun z => -P1 z * ((-lambda) • Dt) z +
        inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (((-lambda) • Gt) z)) (volume.restrict Q) := by
      apply ((hP1D.const_mul lambda).add (hflux1.const_mul (-lambda))).congr
      filter_upwards [] with z
      simp only [Pi.smul_apply, smul_eq_mul, inner_smul_right, Pi.add_apply]
      ring
    have hL2 : Integrable (fun z => -PL z * Dt z + inner ℝ (PParabolic.Equation.pFlux p (JL z)) (Gt z))
        (volume.restrict Q) := by
      apply (hPLD.neg.add hfluxL).congr
      filter_upwards [] with z
      simp only [Pi.neg_apply, Pi.add_apply, neg_mul]
    change ((∫ z in Q, -P1 z * ((-lambda) • Dt) z +
        inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (((-lambda) • Gt) z)) +
      (∫ z in Q, -PL z * Dt z + inner ℝ (PParabolic.Equation.pFlux p (JL z)) (Gt z)) = _) at hidentity
    have heq : (fun z => (-P1 z * ((-lambda) • Dt) z +
          inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (((-lambda) • Gt) z)) +
        (-PL z * Dt z + inner ℝ (PParabolic.Equation.pFlux p (JL z)) (Gt z))) =
        (fun z => q z * Dt z + (-lambda * inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (Gt z) +
          inner ℝ (PParabolic.Equation.pFlux p (JL z)) (Gt z))) := by
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, inner_smul_right]
      change _ = (lambda * P1 z - PL z) * Dt z + _
      ring
    change Integrable (fun z => q z * Dt z) (volume.restrict Q) at hqD
    have hfluxsum : Integrable (fun z => -lambda * inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (Gt z) +
        inner ℝ (PParabolic.Equation.pFlux p (JL z)) (Gt z)) (volume.restrict Q) := by
      exact (hflux1.const_mul (-lambda)).add hfluxL
    rw [← integral_add hL1 hL2, heq, integral_add hqD hfluxsum,
      integral_add (hflux1.const_mul (-lambda)) hfluxL, integral_const_mul] at hidentity
    have hcut1 := source_supported_cutoff_pairing_eq d μ1 hn1reg hs1 θ hθK
      (fun z => -lambda * avg z.val)
    have hcutL := source_supported_cutoff_pairing_eq d μL hnLreg hsL θ hθK
      (fun z => avg z.val)
    have hcut1' : (∫ z, -lambda * (θ z.val.2 * avg z.val) ∂μ1) =
        ∫ z, -lambda * avg z.val ∂μ1 := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hcut1
    change _ = (∫ z, -lambda * (θ z.val.2 * avg z.val) ∂μ1) +
      (∫ z, θ z.val.2 * avg z.val ∂μL) at hidentity
    rw [hcut1',hcutL] at hidentity
    change _ = (∫ z, -lambda * avg z.val ∂μ1) + ∫ z, avg z.val ∂μL
    linarith [hidentity]
end Wiener.Necessity
end


public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem compact_potential_varying_raw_future_gradient_strong
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (H : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hH : ∀ τ : ℝ, 0 < τ → PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) (H τ)) :
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let U := PParabolic.Capacity.continuation d
    ∃ (μ : Measure U) (J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsLocallyFiniteMeasure μ ∧ μ.Regular ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P J ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val z) = ∫ z : U, φ.val z.val ∂μ) ∧
      MemLp J p.q (volume.restrict U) ∧
      Tendsto (fun τ : ℝ => eLpNorm (fun z : PParabolic.Space n × ℝ =>
        (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H τ (z.1,u)) - J z)
        p.q (volume.restrict U)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  dsimp only
  obtain ⟨μ,J,hμloc,hμreg,hJ,hrep,hJlp,_havg,hstrong⟩ :=
    compact_potential_riesz_gradient_future_strong_memLp hn p hp d
  refine ⟨μ,J,hμloc,hμreg,hJ,hrep,hJlp,?_⟩
  apply hstrong.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  apply eLpNorm_congr_ae
  filter_upwards [raw_coherent_future_gradient_ae_eq p d _ (H τ) J (hH τ hτ) hJ τ] with z hz
  exact congrArg (fun w => w - J z) hz.symm
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem height_pair_riesz_cutoff_with_zero_strip
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom+ε),
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
          ({d with height := 1, height_pos := by norm_num} : PParabolic.CapacityDatum n)) (x,t)).toReal = 0 ∧
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
          ({d with height := lambda, height_pos := hlambda.1} : PParabolic.CapacityDatum n)) (x,t)).toReal = 0) ∧ (∀ j, d.bottom+ε ≤ s j) ∧
      ∀ R : ℝ, d.bottom+ε < R → d.top < R →
      ∀ chi : ℝ → ℝ → ℝ,
        (∀ S, ContDiff ℝ (⊤ : ℕ∞) (chi S)) →
        (∀ S t, t ≤ S → chi S t = 1) →
        (∀ S t, S+1 ≤ t → chi S t = 0) →
      ∃ a c : ℝ, a = d.bottom+ε/8 ∧ c = R+2 ∧ d.bottom < a ∧ a < c ∧ ∃ θ : ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo a c ∧
        d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c ∧
        (∀ z ∈ d.compactSet, θ z.2 = 1) ∧
        (∀ t, t ≤ d.bottom+ε/4 → θ t = 0) ∧
        (∀ t, d.bottom+ε/2 ≤ t → θ t = chi R t) := by
  classical
  obtain ⟨ε,hε,hzero,hboxes⟩ := height_pair_zero_strip_below_all_boxes hn p hp d lambda hlambda
    N x0 r s T hr hst hK
  refine ⟨ε,hε,?_,hboxes,?_⟩
  · intro x hx t ht
    exact ⟨(hzero x hx t ht).1,(hzero x hx t ht).2.1⟩
  intro R hR htop chi hsmooth hleft hright
  obtain ⟨a,c,ha,hc,hba,hac,θ,hθ,hθc,hθs,hzero,heq,hone⟩ :=
    PParabolic.Capacity.Internal.Necessity.terminal_cutoff_with_source_initial_cutoff d.bottom ε R hε hR chi hsmooth hleft hright
  refine ⟨a,c,ha,hc,hba,hac,θ,hθ,hθc,hθs,?_,?_,hzero,heq⟩
  · intro z hz
    have hball := (d.subset hz).1
    have hz' : z ∈ ⋃ j : Fin N,
        (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) := by
      rw [← hK]
      exact hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz'
    have hl : a < z.2 := by rw [ha]; linarith [hboxes j,hj.2.1]
    have hu : z.2 < c := by rw [hc]; linarith [(d.subset hz).2.2]
    exact ⟨hball,hl,hu⟩
  · intro z hz
    have hz' : z ∈ ⋃ j : Fin N,
        (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) := by
      rw [← hK]
      exact hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz'
    apply hone z.2
    · linarith [hboxes j,hj.2.1]
    · linarith [(d.subset hz).2.2]

private theorem height_pair_constructed_cutoff_riesz_with_zero_strip
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    ∃ chi : ℝ → ℝ → ℝ,
      (∀ R, ContDiff ℝ (⊤ : ℕ∞) (chi R)) ∧
      (∀ R t, t ≤ R → chi R t = 1) ∧
      (∀ R t, R+1 ≤ t → chi R t = 0) ∧
      (∀ R t, |deriv (chi R) t| ≤ 2) ∧
      ∃ ε : ℝ, 0 < ε ∧ (∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom+ε),
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
          ({d with height := 1, height_pos := by norm_num} : PParabolic.CapacityDatum n)) (x,t)).toReal = 0 ∧
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
          ({d with height := lambda, height_pos := hlambda.1} : PParabolic.CapacityDatum n)) (x,t)).toReal = 0) ∧ ∀ R : ℝ, d.bottom+ε < R → d.top < R →
      ∃ a c : ℝ, a = d.bottom+ε/8 ∧ c = R+2 ∧ d.bottom < a ∧ a < c ∧ ∃ θ : ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo a c ∧
        d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c ∧
        (∀ z ∈ d.compactSet, θ z.2 = 1) ∧
        (∀ t, t ≤ d.bottom+ε/4 → θ t = 0) ∧
        (∀ t, d.bottom+ε/2 ≤ t → θ t = chi R t) ∧
      ∀ τ : ℝ, 0 < τ →
        let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
        let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
        let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
          (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
        let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
          (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
        let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
        let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
          τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
        let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
        let D : PParabolic.Space n × ℝ → ℝ := fun z =>
          deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
        let U := PParabolic.Capacity.continuation d
        let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
        ∃ (HOne HLambda JOne JLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
          (μOne μLambda : Measure U),
          let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
            (lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HOne (z.1,u)) -
              ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HLambda (z.1,u))
          PParabolic.IsWeakSupersolutionWith p U POne HOne ∧
          PParabolic.IsWeakSupersolutionWith p U PLambda HLambda ∧
          IsLocallyFiniteMeasure μOne ∧ μOne.Regular ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne JOne ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val) (volume.restrict U) ∧
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val z) = ∫ z : U, φ.val z.val ∂μOne) ∧
          μOne.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
          IsLocallyFiniteMeasure μLambda ∧ μLambda.Regular ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda JLambda ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val) (volume.restrict U) ∧
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val z) = ∫ z : U, φ.val z.val ∂μLambda) ∧
          μLambda.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
          ((∫ z in Q, -POne z * ((-lambda) • D) z +
              inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (((-lambda) • G) z)) +
            (∫ z in Q, -PLambda z * D z + inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (G z)) =
            (∫ z : U, -lambda * v z.val ∂μOne) + ∫ z : U, v z.val ∂μLambda) := by
  obtain ⟨ρ,hρ,hρc,hρs,hρb,hρm,chi,hshape,hchi,hleft,hright,hder⟩ :=
    PParabolic.Capacity.Internal.Necessity.exists_smooth_terminal_cutoff_family
  obtain ⟨ε,hε,hzero,_hboxes,hcut⟩ := height_pair_riesz_cutoff_with_zero_strip
    hn p hp d lambda hlambda N x0 r s T hr hst hK
  refine ⟨chi,hchi,hleft,hright,hder,ε,hε,hzero,?_⟩
  intro R hR htop
  obtain ⟨a,c,ha,hc,hba,hac,θ,hθ,hθc,hθs,hKQ,hθK,hzero,heq⟩ :=
    hcut R hR htop chi hchi hleft hright
  refine ⟨a,c,ha,hc,hba,hac,θ,hθ,hθc,hθs,hKQ,hθK,hzero,heq,?_⟩
  intro τ hτ
  dsimp only
  obtain ⟨H1,HL,ψ,μ1,μL,J1,JL,h⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_regularized_riesz_pairings hn p hp d lambda τ a c
      hlambda hτ hba hac N x0 r s T hr hK hKQ θ hθ hθc hθs
  refine ⟨H1,HL,J1,JL,μ1,μL,?_⟩
  dsimp only at h ⊢
  tauto

private theorem height_pair_cutoff_fixed_sources_with_zero_strip
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let U := PParabolic.Capacity.continuation d
    ∃ μOne μLambda : Measure U,
      Tendsto (fun τ : ℝ => ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μOne) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun τ : ℝ => ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μLambda) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun τ : ℝ => (∫ z : U, -lambda * (τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))) ∂μOne) +
        ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
          q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μLambda) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    ∃ chi : ℝ → ℝ → ℝ,
      (∀ R, ContDiff ℝ (⊤ : ℕ∞) (chi R)) ∧
      (∀ R t, t ≤ R → chi R t = 1) ∧
      (∀ R t, R+1 ≤ t → chi R t = 0) ∧
      (∀ R t, |deriv (chi R) t| ≤ 2) ∧
      (∀ τ : ℝ, 0 < τ →
        let v : PParabolic.Space n × ℝ → ℝ := fun z =>
          τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
        ∃ L : EReal,
          Tendsto (fun R => ((∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (R+1),
            chi R z.2 * (q z * ((v z-q z)/τ)) : ℝ) : EReal)) atTop (𝓝 L) ∧ L ≤ 0) ∧
      ∃ ε : ℝ, 0 < ε ∧ (∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom+ε),
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
          ({d with height := 1, height_pos := by norm_num} : PParabolic.CapacityDatum n)) (x,t)).toReal = 0 ∧
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
          ({d with height := lambda, height_pos := hlambda.1} : PParabolic.CapacityDatum n)) (x,t)).toReal = 0) ∧ ∀ R : ℝ, d.bottom+ε < R → d.top < R →
      ∃ a c : ℝ, a = d.bottom+ε/8 ∧ c = R+2 ∧ d.bottom < a ∧ a < c ∧ ∃ θ : ℝ → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) θ ∧ HasCompactSupport θ ∧ tsupport θ ⊆ Ioo a c ∧
        d.compactSet ⊆ PParabolic.euclideanBall d.radius ×ˢ Ioo a c ∧
        (∀ z ∈ d.compactSet, θ z.2 = 1) ∧
        (∀ t, t ≤ d.bottom+ε/4 → θ t = 0) ∧
        (∀ t, d.bottom+ε/2 ≤ t → θ t = chi R t) ∧
      ∀ τ : ℝ, 0 < τ →
        let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
        let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
        let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
          (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
        let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
          (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
        let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
        let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
          τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
        let v : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * avg z
        let D : PParabolic.Space n × ℝ → ℝ := fun z =>
          deriv θ z.2 * avg z + θ z.2 * ((avg z-q z)/τ)
        let U := PParabolic.Capacity.continuation d
        let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall d.radius ×ˢ Ioo a c
        ∃ (HOne HLambda JOne JLambda : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
            (lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HOne (z.1,u)) -
              ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HLambda (z.1,u))
          PParabolic.IsWeakSupersolutionWith p U POne HOne ∧
          PParabolic.IsWeakSupersolutionWith p U PLambda HLambda ∧
          IsLocallyFiniteMeasure μOne ∧ μOne.Regular ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne JOne ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val) (volume.restrict U) ∧
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne JOne φ.val z) = ∫ z : U, φ.val z.val ∂μOne) ∧
          μOne.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
          IsLocallyFiniteMeasure μLambda ∧ μLambda.Regular ∧
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda JLambda ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val) (volume.restrict U) ∧
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JLambda φ.val z) = ∫ z : U, φ.val z.val ∂μLambda) ∧
          μLambda.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
          MemLp D 2 (volume.restrict Q) ∧ MemLp G p.q (volume.restrict Q) ∧
          Integrable (fun z => q z * D z) (volume.restrict Q) ∧
          Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (G z)) (volume.restrict Q) ∧
          Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (G z)) (volume.restrict Q) ∧
          HOne =ᵐ[volume.restrict U] JOne ∧ HLambda =ᵐ[volume.restrict U] JLambda ∧
          ((fun z : PParabolic.Space n × ℝ => ∫ u in Ioi z.2,
            (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HOne (z.1,u)) =ᵐ[volume.restrict U]
            fun z => ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • JOne (z.1,u)) ∧
          ((fun z : PParabolic.Space n × ℝ => ∫ u in Ioi z.2,
            (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HLambda (z.1,u)) =ᵐ[volume.restrict U]
            fun z => ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • JLambda (z.1,u)) ∧
          ((∫ z in Q, -POne z * ((-lambda) • D) z +
              inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (((-lambda) • G) z)) +
            (∫ z in Q, -PLambda z * D z + inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (G z)) =
            (∫ z : U, -lambda * v z.val ∂μOne) + ∫ z : U, v z.val ∂μLambda) ∧
          ((∫ z in Q, -POne z * ((-lambda) • D) z +
              inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (((-lambda) • G) z)) +
            (∫ z in Q, -PLambda z * D z + inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (G z)) =
            (∫ z : U, -lambda * avg z.val ∂μOne) + ∫ z : U, avg z.val ∂μLambda) ∧
          ((∫ z in Q, q z * D z) - lambda *
              (∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (JOne z)) (G z)) +
              (∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (JLambda z)) (G z)) =
            (∫ z : U, -lambda * avg z.val ∂μOne) + ∫ z : U, avg z.val ∂μLambda) := by
  dsimp only
  obtain ⟨μ1,μL,h1loc,h1reg,h1rep,hLloc,hLreg,hLrep,hlim1,hlimL,_⟩ :=
    height_comparison_actual_riesz_pairing_tendsto hn p hp d lambda hlambda N x0 r s T hr hst hK
  obtain ⟨chi,hchi,hleft,hright,hder,ε,hε,hzero,hcut⟩ :=
    height_pair_constructed_cutoff_riesz_with_zero_strip hn p hp d lambda hlambda N x0 r s T hr hst hK
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
    lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  have htime : ∀ τ : ℝ, 0 < τ →
      let v : PParabolic.Space n × ℝ → ℝ := fun z =>
        τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
      ∃ L : EReal, Tendsto (fun R => ((∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (R+1),
        chi R z.2 * (q z * ((v z-q z)/τ)) : ℝ) : EReal)) atTop (𝓝 L) ∧ L ≤ 0 := by
    intro τ hτ
    dsimp only
    have h := PParabolic.Capacity.Internal.Necessity.compact_potential_forward_source_smooth_cutoff_identity hn p hp d lambda hlambda hτ
      N x0 r s T hr hst hK chi hchi hleft hright hder
    dsimp only at h
    obtain ⟨_,_,_,_,_,_,_,A,D,_,_,_,_,_,_,hKlim,hneg⟩ := h
    exact ⟨(A : EReal)-D,hKlim,hneg⟩
  have hsum := (hlim1.const_mul (-lambda)).add hlimL
  simp only [mul_zero, zero_add] at hsum
  have hsourceSum : Tendsto (fun τ : ℝ =>
      (∫ z : PParabolic.Capacity.continuation d, -lambda * (τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))) ∂μ1) +
      ∫ z : PParabolic.Capacity.continuation d, τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μL)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [integral_const_mul] using hsum
  refine ⟨μ1,μL,hlim1,hlimL,hsourceSum,chi,hchi,hleft,hright,hder,htime,ε,hε,hzero,?_⟩
  intro R hR htop
  obtain ⟨a,c,ha,hc,hba,hac,θ,hθ,hθc,hθs,hKQ,hθK,hzero,heq,hpair⟩ := hcut R hR htop
  refine ⟨a,c,ha,hc,hba,hac,θ,hθ,hθc,hθs,hKQ,hθK,hzero,heq,?_⟩
  intro τ hτ
  dsimp only at hpair ⊢
  obtain ⟨H1,HL,J1,JL,ν1,νL,hraw1,hrawL,hn1loc,hn1reg,hj1,hn1rep,hs1,
    hnLloc,hnLreg,hjL,hnLrep,hsL,hidentity⟩ := hpair τ hτ
  have heq1 : ν1 = μ1 := PParabolic.Capacity.Internal.Necessity.compact_potential_riesz_source_unique hn p hp dOne ν1 μ1
    hn1loc hn1reg h1loc h1reg ⟨J1,hj1,hn1rep⟩ h1rep
  have heqL : νL = μL := PParabolic.Capacity.Internal.Necessity.compact_potential_riesz_source_unique hn p hp dLambda νL μL
    hnLloc hnLreg hLloc hLreg ⟨JL,hjL,hnLrep⟩ hLrep
  subst ν1
  subst νL
  have hD := (PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_time_composition hn p hp d lambda hlambda hτ
    a c hba θ hθ hθc hac hθs).2.2.1.2.2
  have hgrad1 := PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq p (PParabolic.Capacity.continuation d)
    ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi) _ H1 J1 hraw1 hj1
  have hgradL := PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq p (PParabolic.Capacity.continuation d)
    ((PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi) _ HL JL hrawL hjL
  have havg1 := compact_potential_future_gradient_congr_ae d H1 J1 hgrad1 τ
  have havgL := compact_potential_future_gradient_congr_ae d HL JL hgradL τ
  obtain ⟨HA,HB,hrawA,hrawB,_hv,_hD,hG,_⟩ :=
    PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_smooth_approximation_all_intervals hn p hp d lambda τ a c
      hlambda hτ hba hac N x0 r s T hr hK hKQ θ hθ hθc hθs
  have hA := raw_coherent_future_gradient_ae_eq p d _ HA J1 hrawA hj1 τ
  have hB := raw_coherent_future_gradient_ae_eq p d _ HB JL hrawB hjL τ
  have hsub : PParabolic.euclideanBall d.radius ×ˢ Ioo a c ⊆ PParabolic.Capacity.continuation d := by
    intro z hz
    exact ⟨hz.1,hba.trans hz.2.1⟩
  have hA' := hA.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hB' := hB.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have h1' := havg1.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hL' := havgL.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hG' : MemLp (fun z : PParabolic.Space n × ℝ => θ z.2 •
      (lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H1 (z.1,u)) -
        ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HL (z.1,u)))
      p.q (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)) := hG.ae_eq (by
    filter_upwards [hA',hB',h1',hL'] with z hzA hzB hz1 hzL
    rw [hzA,hzB,hz1,hzL])
  have hq := (PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_memLp hn p hp d lambda hlambda hτ a c hba).1
  change MemLp q 2 (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)) at hq
  change MemLp (fun z => deriv θ z.2 *
      (τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)) + θ z.2 *
      (((τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)) - q z)/τ))
      2 (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)) at hD
  have hqD : Integrable (fun z => q z * (deriv θ z.2 *
      (τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)) + θ z.2 *
      (((τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)) - q z)/τ)))
      (volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo a c)) := by
    exact hq.integrable_mul hD
  have hJ1 := PParabolic.Capacity.Internal.Necessity.compactPotential_any_coherent_gradient_slab_memLp hn p hp dOne a c hba.le hac J1 hj1
  have hJL := PParabolic.Capacity.Internal.Necessity.compactPotential_any_coherent_gradient_slab_memLp hn p hp dLambda a c hba.le hac JL hjL
  have hflux1 := PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hJ1) hG'
  have hfluxL := PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hJL) hG'
  refine ⟨H1,HL,J1,JL,hraw1,hrawL,hn1loc,hn1reg,hj1,hn1rep,hs1,
    hnLloc,hnLreg,hjL,hnLrep,hsL,hD,hG',hqD,hflux1,hfluxL,hgrad1,hgradL,havg1,havgL,hidentity,?_,?_⟩
  let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
    τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
  have hcut1 := source_supported_cutoff_pairing_eq d μ1 hn1reg hs1 θ hθK
    (fun z => -lambda * avg z.val)
  have hcutL := source_supported_cutoff_pairing_eq d μL hnLreg hsL θ hθK
    (fun z => avg z.val)
  have hcut1' : (∫ z, -lambda * (θ z.val.2 * avg z.val) ∂μ1) =
      ∫ z, -lambda * avg z.val ∂μ1 := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hcut1
  rw [hidentity]
  change (∫ z, -lambda * (θ z.val.2 * avg z.val) ∂μ1) +
    (∫ z, θ z.val.2 * avg z.val ∂μL) = _
  rw [hcut1',hcutL]
  · let Q := PParabolic.euclideanBall (n := n) d.radius ×ˢ Ioo a c
    let avg : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
    let P1 : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PL : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let Dt : PParabolic.Space n × ℝ → ℝ := fun z => deriv θ z.2 *
      (τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)) + θ z.2 *
      (((τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)) - q z)/τ)
    let Gt : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
      (lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H1 (z.1,u)) -
        ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HL (z.1,u))
    have hP1 := PParabolic.Capacity.Internal.Necessity.compactPotential_memLp_two_full_ball_slab hn p hp dOne a c hba
    have hPL := PParabolic.Capacity.Internal.Necessity.compactPotential_memLp_two_full_ball_slab hn p hp dLambda a c hba
    change MemLp P1 2 (volume.restrict Q) at hP1
    change MemLp PL 2 (volume.restrict Q) at hPL
    change MemLp Dt 2 (volume.restrict Q) at hD
    have hP1D : Integrable (fun z => P1 z * Dt z) (volume.restrict Q) := by
      exact hP1.integrable_mul hD
    have hPLD : Integrable (fun z => PL z * Dt z) (volume.restrict Q) := by
      exact hPL.integrable_mul hD
    change Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (Gt z)) (volume.restrict Q) at hflux1
    change Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (JL z)) (Gt z)) (volume.restrict Q) at hfluxL
    have hL1 : Integrable (fun z => -P1 z * ((-lambda) • Dt) z +
        inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (((-lambda) • Gt) z)) (volume.restrict Q) := by
      apply ((hP1D.const_mul lambda).add (hflux1.const_mul (-lambda))).congr
      filter_upwards [] with z
      simp only [Pi.smul_apply, smul_eq_mul, inner_smul_right, Pi.add_apply]
      ring
    have hL2 : Integrable (fun z => -PL z * Dt z + inner ℝ (PParabolic.Equation.pFlux p (JL z)) (Gt z))
        (volume.restrict Q) := by
      apply (hPLD.neg.add hfluxL).congr
      filter_upwards [] with z
      simp only [Pi.neg_apply, Pi.add_apply, neg_mul]
    change ((∫ z in Q, -P1 z * ((-lambda) • Dt) z +
        inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (((-lambda) • Gt) z)) +
      (∫ z in Q, -PL z * Dt z + inner ℝ (PParabolic.Equation.pFlux p (JL z)) (Gt z)) = _) at hidentity
    have heq : (fun z => (-P1 z * ((-lambda) • Dt) z +
          inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (((-lambda) • Gt) z)) +
        (-PL z * Dt z + inner ℝ (PParabolic.Equation.pFlux p (JL z)) (Gt z))) =
        (fun z => q z * Dt z + (-lambda * inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (Gt z) +
          inner ℝ (PParabolic.Equation.pFlux p (JL z)) (Gt z))) := by
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, inner_smul_right]
      change _ = (lambda * P1 z - PL z) * Dt z + _
      ring
    change Integrable (fun z => q z * Dt z) (volume.restrict Q) at hqD
    have hfluxsum : Integrable (fun z => -lambda * inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (Gt z) +
        inner ℝ (PParabolic.Equation.pFlux p (JL z)) (Gt z)) (volume.restrict Q) := by
      exact (hflux1.const_mul (-lambda)).add hfluxL
    rw [← integral_add hL1 hL2, heq, integral_add hqD hfluxsum,
      integral_add (hflux1.const_mul (-lambda)) hfluxL, integral_const_mul] at hidentity
    have hcut1 := source_supported_cutoff_pairing_eq d μ1 hn1reg hs1 θ hθK
      (fun z => -lambda * avg z.val)
    have hcutL := source_supported_cutoff_pairing_eq d μL hnLreg hsL θ hθK
      (fun z => avg z.val)
    have hcut1' : (∫ z, -lambda * (θ z.val.2 * avg z.val) ∂μ1) =
        ∫ z, -lambda * avg z.val ∂μ1 := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hcut1
    change _ = (∫ z, -lambda * (θ z.val.2 * avg z.val) ∂μ1) +
      (∫ z, θ z.val.2 * avg z.val ∂μL) at hidentity
    rw [hcut1',hcutL] at hidentity
    change _ = (∫ z, -lambda * avg z.val ∂μ1) + ∫ z, avg z.val ∂μL
    linarith [hidentity]
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.source_potential_gradient_zero_on_zero_strip
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (ε : ℝ)
    (hzero : ∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom+ε),
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal = 0)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G) :
    G =ᵐ[volume.restrict (PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (d.bottom+ε))] (fun _ => 0) := by
  let U := PParabolic.Capacity.continuation d
  let Q := PParabolic.euclideanBall (n := n) d.radius ×ˢ Ioo d.bottom (d.bottom+ε)
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hQU : Q ⊆ U := fun _ hz => ⟨hz.1,hz.2.1⟩
  obtain ⟨H,hraw,_henergy,_huniq,_hweak,_hstrong⟩ :=
    Wiener.Necessity.compact_potential_actual_gradient_future_strong hn p (Or.inr hp) d
  have hlocal : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q P := by
    have h := hraw.1.localBochnerSobolev
    refine ⟨h.1.mono_measure (Measure.restrict_mono hQU le_rfl),?_⟩
    intro D hD b T hbt hc hs
    exact h.2 D hD b T hbt hc (hs.trans hQU)
  have hGQ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q P G := by
    refine ⟨hG.1.mono_measure (Measure.restrict_mono hQU le_rfl),?_⟩
    intro D hD b T hbt hc hs
    exact hG.2 D hD b T hbt hc (hs.trans hQU)
  exact Wiener.Necessity.coherent_gradient_zero_of_open_zero p Q hQ P hlocal G hGQ
    (fun z hz => hzero z.1 hz.1 z.2 hz.2)
end Wiener.Necessity
end

public section
noncomputable section
open Set Filter Wiener
open scoped Topology
namespace Wiener.Necessity

private theorem terminal_cutoff_deriv_outside_transition
    (T : ℝ) (χ : ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hleft : ∀ t, t ≤ T → χ t = 1)
    (hright : ∀ t, T+1 ≤ t → χ t = 0) :
    ∀ t, (t ≤ T ∨ T+1 ≤ t) → deriv χ t = 0 := by
  have hclosed : IsClosed {t : ℝ | deriv χ t = 0} :=
    isClosed_eq (hχ.continuous_deriv (by simp)) continuous_const
  have hbefore : Iio T ⊆ {t : ℝ | deriv χ t = 0} := by
    intro t ht
    have heq : χ =ᶠ[𝓝 t] (fun _ => (1:ℝ)) := by
      filter_upwards [eventually_lt_nhds ht] with u hu
      exact hleft u hu.le
    simpa using heq.deriv_eq
  have hafter : Ioi (T+1) ⊆ {t : ℝ | deriv χ t = 0} := by
    intro t ht
    have heq : χ =ᶠ[𝓝 t] (fun _ => (0:ℝ)) := by
      filter_upwards [eventually_gt_nhds ht] with u hu
      exact hright u hu.le
    simpa using heq.deriv_eq
  have hbefore' : Iic T ⊆ {t : ℝ | deriv χ t = 0} := by
    simpa only [closure_Iio] using closure_minimal hbefore hclosed
  have hafter' : Ici (T+1) ⊆ {t : ℝ | deriv χ t = 0} := by
    simpa only [closure_Ioi] using closure_minimal hafter hclosed
  intro t ht
  rcases ht with ht | ht
  · exact hbefore' ht
  · exact hafter' ht
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.initial_cutoff_time_integral_decomposition
    {n : ℕ} (B : Set (PParabolic.Space n)) (hB : MeasurableSet B)
    (b ε R : ℝ) (hε : 0 < ε) (hR : b+ε < R)
    (q v w : PParabolic.Space n × ℝ → ℝ) (θ χ : ℝ → ℝ)
    (hzero : ∀ x ∈ B, ∀ t ∈ Ioo b (b+ε), q (x,t) = 0)
    (hθsupp : tsupport θ ⊆ Ioo (b+ε/8) (R+2))
    (heq : ∀ t, b+ε/2 ≤ t → θ t = χ t)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hleft : ∀ t, t ≤ R → χ t = 1)
    (hright : ∀ t, R+1 ≤ t → χ t = 0)
    (hK : Integrable (fun z => χ z.2 * (q z * w z))
      (volume.restrict (B ×ˢ Ioo (b+ε/8) (R+2))))
    (hE : Integrable (fun z => deriv χ z.2 * (q z * v z))
      (volume.restrict (B ×ˢ Ioo (b+ε/8) (R+2)))) :
    (∫ z in B ×ˢ Ioo (b+ε/8) (R+2), q z * (deriv θ z.2 * v z + θ z.2 * w z)) =
      (∫ z in B ×ˢ Ioo b (R+1), χ z.2 * (q z * w z)) +
      ∫ z in B ×ˢ Ioo R (R+1), deriv χ z.2 * (q z * v z) := by
  let U := B ×ˢ Ioi b
  let Q := B ×ˢ Ioo (b+ε/8) (R+2)
  let K := B ×ˢ Ioo b (R+1)
  let E := B ×ˢ Ioo R (R+1)
  let f : PParabolic.Space n × ℝ → ℝ := fun z => χ z.2 * (q z * w z)
  let g : PParabolic.Space n × ℝ → ℝ := fun z => deriv χ z.2 * (q z * v z)
  have hQU : Q ⊆ U := by
    intro z hz
    exact ⟨hz.1,lt_trans (by linarith) hz.2.1⟩
  have hKU : K ⊆ U := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hEU : E ⊆ U := by
    intro z hz
    exact ⟨hz.1,lt_trans (by linarith) hz.2.1⟩
  have hcan := Wiener.Necessity.initial_strip_cutoff_cancellation B b ε hε q θ χ hzero heq
  have hderzero := Wiener.Necessity.terminal_cutoff_deriv_outside_transition R χ hχ hleft hright
  have hQzero : ∀ᵐ z ∂volume, z ∈ U \ Q → f z = 0 ∧ g z = 0 := by
    filter_upwards [] with z hz
    have hts : z.2 ∉ tsupport θ := by
      intro ht
      exact hz.2 ⟨hz.1.1,hθsupp ht⟩
    have hθ0 := image_eq_zero_of_notMem_tsupport hts
    have hdθ0 := deriv_of_notMem_tsupport hts
    have hc := hcan z hz.1
    have h1 : q z * χ z.2 = 0 := by rw [← hc.1,hθ0,mul_zero]
    have h2 : q z * deriv χ z.2 = 0 := by rw [← hc.2,hdθ0,mul_zero]
    constructor
    · calc
        f z = (q z * χ z.2) * w z := by dsimp [f]; ring
        _ = 0 := by rw [h1,zero_mul]
    · calc
        g z = (q z * deriv χ z.2) * v z := by dsimp [g]; ring
        _ = 0 := by rw [h2,zero_mul]
  have hKzero : ∀ᵐ z ∂volume, z ∈ U \ K → f z = 0 := by
    filter_upwards [] with z hz
    have ht : R+1 ≤ z.2 := by
      by_contra hh
      exact hz.2 ⟨hz.1.1,hz.1.2,lt_of_not_ge hh⟩
    simp [f,hright z.2 ht]
  have hEzero : ∀ᵐ z ∂volume, z ∈ U \ E → g z = 0 := by
    filter_upwards [] with z hz
    have ht : z.2 ≤ R ∨ R+1 ≤ z.2 := by
      by_contra hh
      push Not at hh
      exact hz.2 ⟨hz.1.1,hh.1,hh.2⟩
    simp [g,hderzero z.2 ht]
  have hfUQ : (∫ z in U, f z) = ∫ z in Q, f z :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (hB.prod measurableSet_Ioi).nullMeasurableSet hQU
      (hQzero.mono fun _ hz hmem => (hz hmem).1)
  have hgUQ : (∫ z in U, g z) = ∫ z in Q, g z :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (hB.prod measurableSet_Ioi).nullMeasurableSet hQU
      (hQzero.mono fun _ hz hmem => (hz hmem).2)
  have hfUK : (∫ z in U, f z) = ∫ z in K, f z :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (hB.prod measurableSet_Ioi).nullMeasurableSet hKU hKzero
  have hgUE : (∫ z in U, g z) = ∫ z in E, g z :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (hB.prod measurableSet_Ioi).nullMeasurableSet hEU hEzero
  have hpoint : ∀ z ∈ Q, q z * (deriv θ z.2 * v z + θ z.2 * w z) = f z + g z := by
    intro z hz
    have hc := hcan z (hQU hz)
    calc
      q z * (deriv θ z.2 * v z + θ z.2 * w z) =
          (q z * deriv θ z.2) * v z + (q z * θ z.2) * w z := by ring
      _ = (q z * deriv χ z.2) * v z + (q z * χ z.2) * w z := by rw [hc.1,hc.2]
      _ = f z + g z := by dsimp [f,g]; ring
  have hI : (∫ z in Q, q z * (deriv θ z.2 * v z + θ z.2 * w z)) =
      ∫ z in Q, f z + g z := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hB.prod measurableSet_Ioo)] with z hz
    exact hpoint z hz
  change (∫ z in Q, _) = (∫ z in K, f z) + ∫ z in E, g z
  rw [hI,integral_add hK hE, ← hfUQ, ← hgUQ, hfUK, hgUE]
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem source_cutoff_time_integral_decomposition
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda ε R τ : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) (hε : 0 < ε) (hR : d.bottom+ε < R) (hτ : 0 < τ)
    (θ : ℝ → ℝ) (chi : ℝ → ℝ → ℝ)
    (hχ : ∀ T, ContDiff ℝ (⊤ : ℕ∞) (chi T))
    (hleft : ∀ T t, t ≤ T → chi T t = 1)
    (hright : ∀ T t, T+1 ≤ t → chi T t = 0)
    (hder : ∀ T t, |deriv (chi T) t| ≤ 2)
    (hθsupp : tsupport θ ⊆ Ioo (d.bottom+ε/8) (R+2))
    (heq : ∀ t, d.bottom+ε/2 ≤ t → θ t = chi R t)
    (hzero : ∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom+ε),
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
        ({d with height := 1, height_pos := by norm_num} : PParabolic.CapacityDatum n)) (x,t)).toReal = 0 ∧
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
        ({d with height := lambda, height_pos := hlambda.1} : PParabolic.CapacityDatum n)) (x,t)).toReal = 0) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
    (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+ε/8) (R+2),
      q z * (deriv θ z.2 * v z + θ z.2 * ((v z-q z)/τ))) =
      (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (R+1),
        chi R z.2 * (q z * ((v z-q z)/τ))) +
      ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo R (R+1),
        deriv (chi R) z.2 * (q z * v z) := by
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
    lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let v : PParabolic.Space n × ℝ → ℝ := fun z => τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
  let w : PParabolic.Space n × ℝ → ℝ := fun z => (v z-q z)/τ
  let Q := PParabolic.euclideanBall (n := n) d.radius ×ˢ Ioo (d.bottom+ε/8) (R+2)
  have ha : d.bottom < d.bottom+ε/8 := by linarith
  have hmem := PParabolic.Capacity.Internal.Necessity.compactPotential_height_forward_average_memLp hn p hp d lambda hlambda hτ
    (d.bottom+ε/8) (R+2) ha
  change MemLp q 2 (volume.restrict Q) ∧ MemLp v p.q (volume.restrict Q) ∧
    MemLp v 2 (volume.restrict Q) ∧ MemLp w 2 (volume.restrict Q) ∧ _ at hmem
  have hqw : Integrable (fun z => q z * w z) (volume.restrict Q) := by
    exact hmem.1.integrable_mul hmem.2.2.2.1
  have hqv : Integrable (fun z => q z * v z) (volume.restrict Q) := by
    exact hmem.1.integrable_mul hmem.2.2.1
  have hbound := PParabolic.Capacity.Internal.Necessity.terminal_cutoff_abs_le_two chi hχ hleft hright hder
  have hKm : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => chi R z.2) (volume.restrict Q) :=
    ((hχ R).continuous.comp continuous_snd).aestronglyMeasurable
  have hEm : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => deriv (chi R) z.2) (volume.restrict Q) :=
    (((hχ R).continuous_deriv (by simp)).comp continuous_snd).aestronglyMeasurable
  have hK : Integrable (fun z => chi R z.2 * (q z * w z)) (volume.restrict Q) := by
    have h := hqw.bdd_mul hKm (Filter.Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hbound R z.2)
    exact h.congr (Filter.Eventually.of_forall fun z => by ring)
  have hE : Integrable (fun z => deriv (chi R) z.2 * (q z * v z)) (volume.restrict Q) := by
    have h := hqv.bdd_mul hEm (Filter.Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hder R z.2)
    exact h.congr (Filter.Eventually.of_forall fun z => by ring)
  have hqzero : ∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom+ε), q (x,t) = 0 := by
    intro x hx t ht
    obtain ⟨h1,hL⟩ := hzero x hx t ht
    dsimp [q,dOne,dLambda]
    rw [h1,hL]
    ring
  exact PParabolic.Capacity.Internal.Necessity.initial_cutoff_time_integral_decomposition (PParabolic.euclideanBall d.radius)
    (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet d.bottom ε R hε hR q v w θ (chi R)
    hqzero hθsupp heq (hχ R) (hleft R) (hright R) hK hE
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.initial_cutoff_spatial_integral_eq
    {n : ℕ} (p : PParabolic.Exponent) (B : Set (PParabolic.Space n)) (hB : MeasurableSet B)
    (b ε R : ℝ) (hε : 0 < ε) (G W : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (θ χ : ℝ → ℝ)
    (hG : G =ᵐ[volume.restrict (B ×ˢ Ioo b (b+ε))] (fun _ => 0))
    (hθsupp : tsupport θ ⊆ Ioo (b+ε/8) (R+2))
    (heq : ∀ t, b+ε/2 ≤ t → θ t = χ t) :
    (∫ z in B ×ˢ Ioo (b+ε/8) (R+2),
      inner ℝ (PParabolic.Equation.pFlux p (G z)) (θ z.2 • W z)) =
      ∫ z in B ×ˢ Ioi b, χ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (W z) := by
  let U := B ×ˢ Ioi b
  let Q := B ×ˢ Ioo (b+ε/8) (R+2)
  let f : PParabolic.Space n × ℝ → ℝ := fun z => θ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (W z)
  have hQU : Q ⊆ U := by
    intro z hz
    exact ⟨hz.1,lt_trans (by linarith) hz.2.1⟩
  have hfzero : ∀ᵐ z ∂volume, z ∈ U \ Q → f z = 0 := by
    filter_upwards [] with z hz
    have hts : z.2 ∉ tsupport θ := by
      intro ht
      exact hz.2 ⟨hz.1.1,hθsupp ht⟩
    simp [f,image_eq_zero_of_notMem_tsupport hts]
  have hfUQ : (∫ z in U, f z) = ∫ z in Q, f z :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (hB.prod measurableSet_Ioi).nullMeasurableSet hQU hfzero
  have hcan := Wiener.Necessity.initial_strip_spatial_cutoff_cancellation p B hB b ε hε G W θ χ hG heq
  have hcanI : (∫ z in U, f z) =
      ∫ z in U, χ z.2 * inner ℝ (PParabolic.Equation.pFlux p (G z)) (W z) := integral_congr_ae hcan
  change (∫ z in Q, _) = _
  calc
    (∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (G z)) (θ z.2 • W z)) = ∫ z in Q, f z := by
      apply integral_congr_ae
      filter_upwards [] with z
      simp [f,inner_smul_right]
    _ = ∫ z in U, f z := hfUQ.symm
    _ = _ := hcanI
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem source_cutoff_spatial_pairing_eq
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda ε R τ : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1) (hε : 0 < ε)
    (θ : ℝ → ℝ) (chi : ℝ → ℝ)
    (hθsupp : tsupport θ ⊆ Ioo (d.bottom+ε/8) (R+2))
    (heq : ∀ t, d.bottom+ε/2 ≤ t → θ t = chi t)
    (hzero : ∀ x ∈ PParabolic.euclideanBall d.radius, ∀ t ∈ Ioo d.bottom (d.bottom+ε),
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
        ({d with height := 1, height_pos := by norm_num} : PParabolic.CapacityDatum n)) (x,t)).toReal = 0 ∧
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
        ({d with height := lambda, height_pos := hlambda.1} : PParabolic.CapacityDatum n)) (x,t)).toReal = 0)
    (H1 HL J1 JL F1 FL : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw1 : PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
        ({d with height := 1, height_pos := by norm_num} : PParabolic.CapacityDatum n)) z).toReal) H1)
    (hrawL : PParabolic.IsWeakSupersolutionWith p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
        ({d with height := lambda, height_pos := hlambda.1} : PParabolic.CapacityDatum n)) z).toReal) HL)
    (hJ1 : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
        ({d with height := 1, height_pos := by norm_num} : PParabolic.CapacityDatum n)) z).toReal) J1)
    (hJL : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
        ({d with height := lambda, height_pos := hlambda.1} : PParabolic.CapacityDatum n)) z).toReal) JL)
    (hF1 : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
        ({d with height := 1, height_pos := by norm_num} : PParabolic.CapacityDatum n)) z).toReal) F1)
    (hFL : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
        ({d with height := lambda, height_pos := hlambda.1} : PParabolic.CapacityDatum n)) z).toReal) FL) :
    let U := PParabolic.Capacity.continuation d
    let Q := PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+ε/8) (R+2)
    let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => θ z.2 •
      (lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H1 (z.1,u)) -
        ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HL (z.1,u))
    let W : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
      lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • F1 (z.1,u)) -
        ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • FL (z.1,u)
    (∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (G z)) =
      (∫ z in U, chi z.2 * inner ℝ (PParabolic.Equation.pFlux p (F1 z)) (W z)) ∧
    (∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (JL z)) (G z)) =
      (∫ z in U, chi z.2 * inner ℝ (PParabolic.Equation.pFlux p (FL z)) (W z)) := by
  dsimp only
  let U := PParabolic.Capacity.continuation d
  let Q := PParabolic.euclideanBall (n := n) d.radius ×ˢ Ioo (d.bottom+ε/8) (R+2)
  let W : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • F1 (z.1,u)) -
      ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • FL (z.1,u)
  have hOpen : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hJ1eq := (PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq p U hOpen _ H1 J1 hraw1 hJ1).symm.trans
    (PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq p U hOpen _ H1 F1 hraw1 hF1)
  have hJLeq := (PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq p U hOpen _ HL JL hrawL hJL).symm.trans
    (PParabolic.Capacity.Internal.Necessity.raw_coherent_spatial_gradient_ae_eq p U hOpen _ HL FL hrawL hFL)
  have hA1 := raw_coherent_future_gradient_ae_eq p d _ H1 F1 hraw1 hF1 τ
  have hAL := raw_coherent_future_gradient_ae_eq p d _ HL FL hrawL hFL τ
  have hQU : Q ⊆ U := by intro z hz; exact ⟨hz.1,lt_trans (by linarith) hz.2.1⟩
  have hJ1Q := hJ1eq.filter_mono (ae_mono (Measure.restrict_mono hQU le_rfl))
  have hJLQ := hJLeq.filter_mono (ae_mono (Measure.restrict_mono hQU le_rfl))
  have hA1Q := hA1.filter_mono (ae_mono (Measure.restrict_mono hQU le_rfl))
  have hALQ := hAL.filter_mono (ae_mono (Measure.restrict_mono hQU le_rfl))
  have hF1zero := PParabolic.Capacity.Internal.Necessity.source_potential_gradient_zero_on_zero_strip hn p hp
    ({d with height := 1, height_pos := by norm_num} : PParabolic.CapacityDatum n) ε
    (fun x hx t ht => (hzero x hx t ht).1) F1 hF1
  have hFLzero := PParabolic.Capacity.Internal.Necessity.source_potential_gradient_zero_on_zero_strip hn p hp
    ({d with height := lambda, height_pos := hlambda.1} : PParabolic.CapacityDatum n) ε
    (fun x hx t ht => (hzero x hx t ht).2) FL hFL
  constructor
  · calc
      (∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (θ z.2 •
        (lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H1 (z.1,u)) -
          ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HL (z.1,u)))) =
          ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (F1 z)) (θ z.2 • W z) := by
            apply integral_congr_ae
            filter_upwards [hJ1Q,hA1Q,hALQ] with z hzJ hz1 hzL
            dsimp [W]
            rw [hzJ,hz1,hzL]
      _ = ∫ z in U, chi z.2 * inner ℝ (PParabolic.Equation.pFlux p (F1 z)) (W z) :=
        PParabolic.Capacity.Internal.Necessity.initial_cutoff_spatial_integral_eq p (PParabolic.euclideanBall d.radius)
          (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet d.bottom ε R hε F1 W θ chi hF1zero hθsupp heq
  · calc
      (∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (JL z)) (θ z.2 •
        (lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H1 (z.1,u)) -
          ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HL (z.1,u)))) =
          ∫ z in Q, inner ℝ (PParabolic.Equation.pFlux p (FL z)) (θ z.2 • W z) := by
            apply integral_congr_ae
            filter_upwards [hJLQ,hA1Q,hALQ] with z hzJ hz1 hzL
            dsimp [W]
            rw [hzJ,hz1,hzL]
      _ = ∫ z in U, chi z.2 * inner ℝ (PParabolic.Equation.pFlux p (FL z)) (W z) :=
        PParabolic.Capacity.Internal.Necessity.initial_cutoff_spatial_integral_eq p (PParabolic.euclideanBall d.radius)
          (PParabolic.Analysis.isOpen_euclideanBall d.radius).measurableSet d.bottom ε R hε FL W θ chi hFLzero hθsupp heq
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem source_regularized_time_flux_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (F1 FL : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hF1 : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
        ({d with height := 1, height_pos := by norm_num} : PParabolic.CapacityDatum n)) z).toReal) F1)
    (hFL : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
        ({d with height := lambda, height_pos := hlambda.1} : PParabolic.CapacityDatum n)) z).toReal) FL)
    (hF1lp : MemLp F1 p.q (volume.restrict (PParabolic.Capacity.continuation d)))
    (hFLlp : MemLp FL p.q (volume.restrict (PParabolic.Capacity.continuation d))) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let U := PParabolic.Capacity.continuation d
    ∃ μ1 μL : Measure U,
      Tendsto (fun τ : ℝ => (∫ z : U, -lambda * (τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))) ∂μ1) +
        ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
          q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μL) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ τ : ℝ, 0 < τ →
        let W : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
          lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • F1 (z.1,u)) -
            ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • FL (z.1,u)
        (∫ z : U, -lambda * (τ⁻¹ * (∫ u in Ioi z.val.2,
          q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))) ∂μ1) +
          (∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
            q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μL) ≤
        -lambda * (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (F1 z)) (W z)) +
          ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (FL z)) (W z) := by
  classical
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
    lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let U := PParabolic.Capacity.continuation d
  obtain ⟨μ1,μL,_hlim1,_hlimL,hS,chi,hchi,hleft,hright,hder,htime,ε,hε,hzero,hcut⟩ :=
    height_pair_cutoff_fixed_sources_with_zero_strip hn p hp d lambda hlambda N x0 r s T hr hst hK
  refine ⟨μ1,μL,hS,?_⟩
  intro τ hτ
  let v : PParabolic.Space n × ℝ → ℝ := fun z => τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
  let W : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • F1 (z.1,u)) -
      ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • FL (z.1,u)
  let S : ℝ := (∫ z : U, -lambda * v z.val ∂μ1) + ∫ z : U, v z.val ∂μL
  let K : ℝ → ℝ := fun R => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (R+1),
    chi R z.2 * (q z * ((v z-q z)/τ))
  let E : ℝ → ℝ := fun R => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo R (R+1),
    deriv (chi R) z.2 * (q z * v z)
  let X : ℝ → ℝ := fun R => -lambda * (∫ z in U, chi R z.2 * inner ℝ (PParabolic.Equation.pFlux p (F1 z)) (W z)) +
    ∫ z in U, chi R z.2 * inner ℝ (PParabolic.Equation.pFlux p (FL z)) (W z)
  let x : ℝ := -lambda * (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (F1 z)) (W z)) +
    ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (FL z)) (W z)
  have hW : MemLp W p.q (volume.restrict U) := by
    exact ((continuation_gradient_future_memLp p d F1 hF1lp τ hτ).const_smul lambda).sub
      (continuation_gradient_future_memLp p d FL hFLlp τ hτ)
  have hI1 : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (F1 z)) (W z)) (volume.restrict U) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hF1lp) hW
  have hIL : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (FL z)) (W z)) (volume.restrict U) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hFLlp) hW
  have hX : Tendsto X atTop (𝓝 x) := by
    exact ((PParabolic.Capacity.Internal.Necessity.terminal_cutoff_integrable_pairing_tendsto (volume.restrict U) _ hI1 chi hchi hleft hright hder).const_mul (-lambda)).add
      (PParabolic.Capacity.Internal.Necessity.terminal_cutoff_integrable_pairing_tendsto (volume.restrict U) _ hIL chi hchi hleft hright hder)
  have hE : Tendsto E atTop (𝓝 0) :=
    compact_potential_cutoff_derivative_pairing_tendsto_zero hn p hp d lambda hlambda hτ chi hder
  obtain ⟨L,hKlim,hL⟩ := htime τ hτ
  have hidentity : ∀ᶠ R : ℝ in atTop, S = K R + E R + X R := by
    filter_upwards [eventually_gt_atTop (max (d.bottom+ε) d.top)] with R hR
    have hR1 : d.bottom+ε < R := lt_of_le_of_lt (le_max_left _ _) hR
    have hR2 : d.top < R := lt_of_le_of_lt (le_max_right _ _) hR
    obtain ⟨a,c,ha,hc,hba,hac,θ,hθ,hθc,hθs,hKQ,hθK,hθzero,heq,hpair⟩ := hcut R hR1 hR2
    subst a
    subst c
    obtain ⟨H1,HL,J1,JL,hraw1,hrawL,_,_,hJ1,_,_,_,_,hJL,_,_,_,_,_,_,_,_,_,_,_,_,_,hsep⟩ := hpair τ hτ
    have ht := source_cutoff_time_integral_decomposition hn p hp d lambda ε R τ hlambda hε hR1 hτ
      θ chi hchi hleft hright hder hθs heq hzero
    have hs := source_cutoff_spatial_pairing_eq hn p hp d lambda ε R τ hlambda hε θ (chi R)
      hθs heq hzero H1 HL J1 JL F1 FL hraw1 hrawL hJ1 hJL hF1 hFL
    dsimp only at ht hs hsep
    change (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+ε/8) (R+2),
      q z * (deriv θ z.2 * v z + θ z.2 * ((v z-q z)/τ))) = K R + E R at ht
    change (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+ε/8) (R+2), _) -
      lambda * (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+ε/8) (R+2), _) +
      (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+ε/8) (R+2), _) = S at hsep
    rw [ht,hs.1,hs.2] at hsep
    change S = K R + E R + X R
    dsimp only [X]
    linarith [hsep]
  have hfinal := terminal_pairing_identifies_extended_time S x K E X L hE hX hKlim hidentity
  exact hfinal.2 hL
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem source_regularized_time_flux_bound_pinned
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (F1 FL : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hF1 : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
        ({d with height := 1, height_pos := by norm_num} : PParabolic.CapacityDatum n)) z).toReal) F1)
    (hFL : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
      (fun z => (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle
        ({d with height := lambda, height_pos := hlambda.1} : PParabolic.CapacityDatum n)) z).toReal) FL)
    (hF1lp : MemLp F1 p.q (volume.restrict (PParabolic.Capacity.continuation d)))
    (hFLlp : MemLp FL p.q (volume.restrict (PParabolic.Capacity.continuation d))) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let U := PParabolic.Capacity.continuation d
    ∃ μ1 μL : Measure U,
      IsLocallyFiniteMeasure μ1 ∧ μ1.Regular ∧
      (∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (fun z =>
          (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal) J ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z =>
            (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal) J φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z =>
            (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal) J φ.val z) = ∫ z : U, φ.val z.val ∂μ1) ∧
      IsLocallyFiniteMeasure μL ∧ μL.Regular ∧
      (∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (fun z =>
          (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal) J ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z =>
            (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal) J φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z =>
            (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal) J φ.val z) = ∫ z : U, φ.val z.val ∂μL) ∧
      Tendsto (fun τ : ℝ => (∫ z : U, -lambda * (τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))) ∂μ1) +
        ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
          q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μL) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ τ : ℝ, 0 < τ →
        let W : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
          lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • F1 (z.1,u)) -
            ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • FL (z.1,u)
        (∫ z : U, -lambda * (τ⁻¹ * (∫ u in Ioi z.val.2,
          q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))) ∂μ1) +
          (∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
            q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μL) ≤
        -lambda * (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (F1 z)) (W z)) +
          ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (FL z)) (W z) := by
  classical
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
    lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let U := PParabolic.Capacity.continuation d
  obtain ⟨μ1,μL,_hlim1,_hlimL,hS,chi,hchi,hleft,hright,hder,htime,ε,hε,hzero,hcut⟩ :=
    height_pair_cutoff_fixed_sources_with_zero_strip hn p hp d lambda hlambda N x0 r s T hr hst hK
  let R0 := max (d.bottom+ε) d.top + 1
  have hR01 : d.bottom+ε < R0 := by dsimp [R0]; linarith [le_max_left (d.bottom+ε) d.top]
  have hR02 : d.top < R0 := by dsimp [R0]; linarith [le_max_right (d.bottom+ε) d.top]
  obtain ⟨a0,c0,_ha0,_hc0,_hba0,_hac0,θ0,_hθ0,_hθc0,_hθs0,_hKQ0,_hθK0,_hθzero0,_heq0,hpair0⟩ := hcut R0 hR01 hR02
  obtain ⟨_H1,_HL,J1,JL,_hraw1,_hrawL,h1loc,h1reg,hJ1,hrep1,_hsupp1,
    hLloc,hLreg,hJL,hrepL,_hsuppL,_hD,_hG,_hqD,_hflux1,_hfluxL,_hgrad1,_hgradL,
    _havg1,_havgL,_hidentity,_hunc,_hsep⟩ := hpair0 1 (by norm_num)
  refine ⟨μ1,μL,h1loc,h1reg,⟨J1,hJ1,hrep1⟩,hLloc,hLreg,⟨JL,hJL,hrepL⟩,hS,?_⟩
  intro τ hτ
  let v : PParabolic.Space n × ℝ → ℝ := fun z => τ⁻¹ * ∫ u in Ioi z.2, q (z.1,u) * Real.exp ((z.2-u)/τ)
  let W : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    lambda • (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • F1 (z.1,u)) -
      ∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • FL (z.1,u)
  let S : ℝ := (∫ z : U, -lambda * v z.val ∂μ1) + ∫ z : U, v z.val ∂μL
  let K : ℝ → ℝ := fun R => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo d.bottom (R+1),
    chi R z.2 * (q z * ((v z-q z)/τ))
  let E : ℝ → ℝ := fun R => ∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo R (R+1),
    deriv (chi R) z.2 * (q z * v z)
  let X : ℝ → ℝ := fun R => -lambda * (∫ z in U, chi R z.2 * inner ℝ (PParabolic.Equation.pFlux p (F1 z)) (W z)) +
    ∫ z in U, chi R z.2 * inner ℝ (PParabolic.Equation.pFlux p (FL z)) (W z)
  let x : ℝ := -lambda * (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (F1 z)) (W z)) +
    ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (FL z)) (W z)
  have hW : MemLp W p.q (volume.restrict U) := by
    exact ((continuation_gradient_future_memLp p d F1 hF1lp τ hτ).const_smul lambda).sub
      (continuation_gradient_future_memLp p d FL hFLlp τ hτ)
  have hI1 : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (F1 z)) (W z)) (volume.restrict U) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hF1lp) hW
  have hIL : Integrable (fun z => inner ℝ (PParabolic.Equation.pFlux p (FL z)) (W z)) (volume.restrict U) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hFLlp) hW
  have hX : Tendsto X atTop (𝓝 x) := by
    exact ((PParabolic.Capacity.Internal.Necessity.terminal_cutoff_integrable_pairing_tendsto (volume.restrict U) _ hI1 chi hchi hleft hright hder).const_mul (-lambda)).add
      (PParabolic.Capacity.Internal.Necessity.terminal_cutoff_integrable_pairing_tendsto (volume.restrict U) _ hIL chi hchi hleft hright hder)
  have hE : Tendsto E atTop (𝓝 0) :=
    compact_potential_cutoff_derivative_pairing_tendsto_zero hn p hp d lambda hlambda hτ chi hder
  obtain ⟨L,hKlim,hL⟩ := htime τ hτ
  have hidentity : ∀ᶠ R : ℝ in atTop, S = K R + E R + X R := by
    filter_upwards [eventually_gt_atTop (max (d.bottom+ε) d.top)] with R hR
    have hR1 : d.bottom+ε < R := lt_of_le_of_lt (le_max_left _ _) hR
    have hR2 : d.top < R := lt_of_le_of_lt (le_max_right _ _) hR
    obtain ⟨a,c,ha,hc,hba,hac,θ,hθ,hθc,hθs,hKQ,hθK,hθzero,heq,hpair⟩ := hcut R hR1 hR2
    subst a
    subst c
    obtain ⟨H1,HL,J1,JL,hraw1,hrawL,_,_,hJ1,_,_,_,_,hJL,_,_,_,_,_,_,_,_,_,_,_,_,_,hsep⟩ := hpair τ hτ
    have ht := source_cutoff_time_integral_decomposition hn p hp d lambda ε R τ hlambda hε hR1 hτ
      θ chi hchi hleft hright hder hθs heq hzero
    have hs := source_cutoff_spatial_pairing_eq hn p hp d lambda ε R τ hlambda hε θ (chi R)
      hθs heq hzero H1 HL J1 JL F1 FL hraw1 hrawL hJ1 hJL hF1 hFL
    dsimp only at ht hs hsep
    change (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+ε/8) (R+2),
      q z * (deriv θ z.2 * v z + θ z.2 * ((v z-q z)/τ))) = K R + E R at ht
    change (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+ε/8) (R+2), _) -
      lambda * (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+ε/8) (R+2), _) +
      (∫ z in PParabolic.euclideanBall d.radius ×ˢ Ioo (d.bottom+ε/8) (R+2), _) = S at hsep
    rw [ht,hs.1,hs.2] at hsep
    change S = K R + E R + X R
    dsimp only [X]
    linarith [hsep]
  have hfinal := terminal_pairing_identifies_extended_time S x K E X L hE hX hKlim hidentity
  exact hfinal.2 hL
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.source_height_cross_energy
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let U := PParabolic.Capacity.continuation d
    let C : Fin N → Set (PParabolic.Space n) := fun j => Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
    (∀ j z, z ∈ C j ×ˢ Ioc (s j) (T j) → POne z = 1 ∧ PLambda z = lambda ∧ q z = 0) ∧
    ∃ (μ1 μL : Measure U) (J1 JL : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsLocallyFiniteMeasure μ1 ∧ μ1.Regular ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne J1 ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne J1 φ.val) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne J1 φ.val z) = ∫ z : U, φ.val z.val ∂μ1) ∧
      IsLocallyFiniteMeasure μL ∧ μL.Regular ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda JL ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JL φ.val) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JL φ.val z) = ∫ z : U, φ.val z.val ∂μL) ∧
      (∀ j, μ1 (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0 ∧
        μL (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0) ∧
      Tendsto (fun τ : ℝ => (∫ z : U, -lambda * (τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))) ∂μ1) +
        ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
          q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μL) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      MemLp J1 p.q (volume.restrict U) ∧ MemLp JL p.q (volume.restrict U) ∧
      let E1 : ℝ := ∫ z in U, ‖J1 z‖ ^ p.val
      let EL : ℝ := ∫ z in U, ‖JL z‖ ^ p.val
      0 ≤ E1 ∧ 0 ≤ EL ∧ EL + lambda^2*E1 ≤ lambda*(E1^((p.val-1)/p.val)*EL^(1/p.val) +
        EL^((p.val-1)/p.val)*E1^(1/p.val)) := by
  classical
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  let q : PParabolic.Space n × ℝ → ℝ := fun z =>
    lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
  let U := PParabolic.Capacity.continuation d
  obtain ⟨ν1,νL,J1,JL,hν1loc,hν1reg,hJ1,hν1rep,hνLloc,hνLreg,hJL,hνLrep,hJ1lp,hJLlp,
    h11,h1L,hL1,hLL,hbound1,hboundL⟩ := Wiener.Necessity.height_pair_riesz_spatial_pairing_limits_and_holder hn p hp d lambda hlambda
  obtain ⟨μ1,μL,hμ1loc,hμ1reg,hμ1rep,hμLloc,hμLreg,hμLrep,hS,hineq⟩ :=
    Wiener.Necessity.source_regularized_time_flux_bound_pinned hn p hp d lambda hlambda N x0 r s T hr hst hK J1 JL hJ1 hJL hJ1lp hJLlp
  have heq1 : ν1 = μ1 := PParabolic.Capacity.Internal.Necessity.compact_potential_riesz_source_unique hn p hp dOne ν1 μ1
    hν1loc hν1reg hμ1loc hμ1reg ⟨J1,hJ1,hν1rep⟩ hμ1rep
  have heqL : νL = μL := PParabolic.Capacity.Internal.Necessity.compact_potential_riesz_source_unique hn p hp dLambda νL μL
    hνLloc hνLreg hμLloc hμLreg ⟨JL,hJL,hνLrep⟩ hμLrep
  subst ν1
  subst νL
  obtain ⟨hcontact,κ1,κL,hκ1loc,hκ1reg,hκ1rep,hκLloc,hκLreg,hκLrep,_hκ1fin,_hκLfin,htop,_hcoll1,_hcollL⟩ :=
    Wiener.Necessity.height_comparison_actual_contact_and_collars hn p hp d lambda hlambda N x0 r s T hr hst hK
  have hk1 : κ1 = μ1 := PParabolic.Capacity.Internal.Necessity.compact_potential_riesz_source_unique hn p hp dOne κ1 μ1
    hκ1loc hκ1reg hμ1loc hμ1reg hκ1rep hμ1rep
  have hkL : κL = μL := PParabolic.Capacity.Internal.Necessity.compact_potential_riesz_source_unique hn p hp dLambda κL μL
    hκLloc hκLreg hμLloc hμLreg hκLrep hμLrep
  subst κ1
  subst κL
  let A1 : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun τ z => ∫ u in Ioi z.2,
    (τ⁻¹ * Real.exp ((z.2-u)/τ)) • J1 (z.1,u)
  let AL : ℝ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun τ z => ∫ u in Ioi z.2,
    (τ⁻¹ * Real.exp ((z.2-u)/τ)) • JL (z.1,u)
  let A : ℝ → ℝ := fun τ => ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (A1 τ z)
  let B : ℝ → ℝ := fun τ => ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (AL τ z)
  let C : ℝ → ℝ := fun τ => ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JL z)) (A1 τ z)
  let D : ℝ → ℝ := fun τ => ∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JL z)) (AL τ z)
  let E1 : ℝ := ∫ z in U, ‖J1 z‖^p.val
  let EL : ℝ := ∫ z in U, ‖JL z‖^p.val
  let S : ℝ → ℝ := fun τ => (∫ z : U, -lambda * (τ⁻¹ * (∫ u in Ioi z.val.2,
    q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))) ∂μ1) +
    ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2, q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μL
  have hE1 : 0 ≤ E1 := integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)
  have hEL : 0 ≤ EL := integral_nonneg (fun z => Real.rpow_nonneg (norm_nonneg _) _)
  have hself1 : (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (J1 z)) = E1 := by
    apply integral_congr_ae
    filter_upwards [] with z
    rw [real_inner_comm,PParabolic.Equation.Internal.inner_self_pFlux]
  have hselfL : (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JL z)) (JL z)) = EL := by
    apply integral_congr_ae
    filter_upwards [] with z
    rw [real_inner_comm,PParabolic.Equation.Internal.inner_self_pFlux]
  have hA : Tendsto A (𝓝[>] (0:ℝ)) (𝓝 E1) := by
    rw [← hself1]
    exact h11
  have hD : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 EL) := by
    rw [← hselfL]
    exact hLL
  have hregineq : ∀ᶠ τ : ℝ in 𝓝[>] (0:ℝ),
      S τ ≤ lambda*(B τ+C τ)-D τ-lambda^2*A τ := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    have hA1lp := Wiener.Necessity.continuation_gradient_future_memLp p d J1 hJ1lp τ hτ
    have hALlp := Wiener.Necessity.continuation_gradient_future_memLp p d JL hJLlp τ hτ
    have hi11 := PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hJ1lp) hA1lp
    have hi1L := PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hJ1lp) hALlp
    have hiL1 := PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hJLlp) hA1lp
    have hiLL := PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hJLlp) hALlp
    have hsplit1 : (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (lambda • A1 τ z - AL τ z)) =
        lambda*A τ-B τ := by
      have he : (fun z => inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (lambda • A1 τ z - AL τ z)) =
          (fun z => lambda * inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (A1 τ z) - inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (AL τ z)) := by
        funext z
        simp [inner_sub_right,inner_smul_right]
      rw [he,integral_sub (hi11.const_mul lambda) hi1L,integral_const_mul]
    have hsplitL : (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JL z)) (lambda • A1 τ z - AL τ z)) =
        lambda*C τ-D τ := by
      have he : (fun z => inner ℝ (PParabolic.Equation.pFlux p (JL z)) (lambda • A1 τ z - AL τ z)) =
          (fun z => lambda * inner ℝ (PParabolic.Equation.pFlux p (JL z)) (A1 τ z) - inner ℝ (PParabolic.Equation.pFlux p (JL z)) (AL τ z)) := by
        funext z
        simp [inner_sub_right,inner_smul_right]
      rw [he,integral_sub (hiL1.const_mul lambda) hiLL,integral_const_mul]
    have hh := hineq τ hτ
    change S τ ≤ -lambda * (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (J1 z)) (lambda • A1 τ z - AL τ z)) +
      (∫ z in U, inner ℝ (PParabolic.Equation.pFlux p (JL z)) (lambda • A1 τ z - AL τ z)) at hh
    rw [hsplit1,hsplitL] at hh
    nlinarith
  have hcross := (Wiener.Necessity.cross_energy_from_pairing_limits p lambda E1 EL _ _ hlambda.1.le hE1 hEL S A B C D
    hS hA h1L hL1 hD hregineq hbound1 hboundL).1
  exact ⟨hcontact,μ1,μL,J1,JL,hμ1loc,hμ1reg,hJ1,hν1rep,hμLloc,hμLreg,hJL,hνLrep,
    htop,hS,hJ1lp,hJLlp,hE1,hEL,hcross⟩
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem shrinking_collar_sqrt_limits (lambda : ℝ) :
    Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) ∧
    Tendsto (fun τ : ℝ => lambda * Real.exp (-Real.sqrt τ/τ))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact Real.sqrt_pos.mpr hτ
  refine ⟨hsqrt,?_⟩
  have hinv := (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] (0:ℝ)) atTop).comp hsqrt
  have hexp := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hinv).const_mul lambda
  simp only [mul_zero,Function.comp_def] at hexp
  apply hexp.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hr : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have ht : τ ≠ 0 := hτ.ne'
  congr 2
  field_simp
  nlinarith

private theorem height_comparison_box_contact_cross_and_absorption
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Cₚ : ℝ, 0 ≤ Cₚ ∧ ∀ (d : PParabolic.CapacityDatum n) (lambda : ℝ)
      (hlambda : 0 < lambda ∧ lambda ≤ 1)
      (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
      (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
      (hK : d.compactSet = ⋃ j : Fin N,
        (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))),
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let POne : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal
    let PLambda : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let q : PParabolic.Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let U := PParabolic.Capacity.continuation d
    let C : Fin N → Set (PParabolic.Space n) := fun j => Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
    (∀ j z, z ∈ C j ×ˢ Ioc (s j) (T j) → POne z = 1 ∧ PLambda z = lambda ∧ q z = 0) ∧
    ∃ (μ1 μL : Measure U) (J1 JL : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsLocallyFiniteMeasure μ1 ∧ μ1.Regular ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U POne J1 ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne J1 φ.val) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p POne J1 φ.val z) = ∫ z : U, φ.val z.val ∂μ1) ∧
      IsLocallyFiniteMeasure μL ∧ μL.Regular ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U PLambda JL ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JL φ.val) (volume.restrict U) ∧
        (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p PLambda JL φ.val z) = ∫ z : U, φ.val z.val ∂μL) ∧
      (∀ j, μ1 (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0 ∧
        μL (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0) ∧
      (∀ (τ δ : ℝ), 0 < τ → 0 ≤ δ → ∀ j x, x ∈ C j →
        ∀ t ∈ Icc (s j) (T j-δ),
          |τ⁻¹ * ∫ u in Ioi t, q (x,u) * Real.exp ((t-u)/τ)| ≤
            lambda * Real.exp (-δ/τ)) ∧
      (∀ δ : ℝ, 0 < δ → Tendsto (fun τ : ℝ => lambda * Real.exp (-δ/τ))
        (𝓝[>] (0:ℝ)) (𝓝 0)) ∧
      Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun τ : ℝ => lambda * Real.exp (-Real.sqrt τ/τ)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      (∀ τ : ℝ, 0 < τ → ∀ j x, x ∈ C j →
        ∀ t ∈ Icc (s j) (T j-Real.sqrt τ),
          |τ⁻¹ * ∫ u in Ioi t, q (x,u) * Real.exp ((t-u)/τ)| ≤
            lambda * Real.exp (-Real.sqrt τ/τ)) ∧
      Tendsto (fun τ : ℝ => μ1 (⋃ j : Fin N, Subtype.val ⁻¹'
        (C j ×ˢ Icc (T j-2*Real.sqrt τ) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun τ : ℝ => μL (⋃ j : Fin N, Subtype.val ⁻¹'
        (C j ×ˢ Icc (T j-2*Real.sqrt τ) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun h : ℝ => μ1 (⋃ j : Fin N, Subtype.val ⁻¹'
        (C j ×ˢ Icc (T j-2*h) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun h : ℝ => μL (⋃ j : Fin N, Subtype.val ⁻¹'
        (C j ×ˢ Icc (T j-2*h) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun τ : ℝ => ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μ1) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun τ : ℝ => ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μL) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun τ : ℝ => (∫ z : U, -lambda * (τ⁻¹ * (∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/τ))) ∂μ1) +
        ∫ z : U, τ⁻¹ * (∫ u in Ioi z.val.2,
          q (z.val.1,u) * Real.exp ((z.val.2-u)/τ)) ∂μL) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      MemLp J1 p.q (volume.restrict U) ∧ MemLp JL p.q (volume.restrict U) ∧
      ∃ H1 HL : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p U POne H1 ∧ PParabolic.IsWeakSupersolutionWith p U PLambda HL ∧
        H1 =ᵐ[volume.restrict U] J1 ∧ HL =ᵐ[volume.restrict U] JL ∧
        (∀ τ t : ℝ, 0 < τ → d.bottom < t →
          PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall d.radius)
            (fun x => τ⁻¹ * ∫ u in Ioi t, POne (x,u) * Real.exp ((t-u)/τ))
            (fun x i => (∫ u in Ioi t, (τ⁻¹ * Real.exp ((t-u)/τ)) • H1 (x,u)) i) ∧
          PParabolic.FunctionSpaces.HasWeakGradientOn (PParabolic.euclideanBall d.radius)
            (fun x => τ⁻¹ * ∫ u in Ioi t, PLambda (x,u) * Real.exp ((t-u)/τ))
            (fun x i => (∫ u in Ioi t, (τ⁻¹ * Real.exp ((t-u)/τ)) • HL (x,u)) i)) ∧
        Tendsto (fun τ : ℝ => eLpNorm (fun z : PParabolic.Space n × ℝ =>
          (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H1 (z.1,u)) - J1 z)
          p.q (volume.restrict U)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
        Tendsto (fun τ : ℝ => eLpNorm (fun z : PParabolic.Space n × ℝ =>
          (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HL (z.1,u)) - JL z)
          p.q (volume.restrict U)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      let E1 : ℝ := ∫ z in U, ‖J1 z‖ ^ p.val
      let EL : ℝ := ∫ z in U, ‖JL z‖ ^ p.val
      0 ≤ E1 ∧ 0 ≤ EL ∧ EL + lambda^2*E1 ≤ lambda*(E1^((p.val-1)/p.val)*EL^(1/p.val) +
        EL^((p.val-1)/p.val)*E1^(1/p.val)) ∧
      EL ≤ Cₚ*(lambda^p.val + lambda^(p.val/(p.val-1)))*E1 := by
  obtain ⟨Cₚ,hCₚ,hyoung⟩ := PParabolic.Capacity.Internal.Necessity.height_cross_energy_source_young_absorption p
  refine ⟨Cₚ,hCₚ,?_⟩
  intro d lambda hlambda N x0 r s T hr hst hK
  dsimp only
  let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
  let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
  obtain ⟨hcontact,μ1,μL,J1,JL,hμ1loc,hμ1reg,hJ1,hμ1rep,hμLloc,hμLreg,hJL,hμLrep,
    htop,hS,hJ1lp,hJLlp,hE1,hEL,hcross⟩ := PParabolic.Capacity.Internal.Necessity.source_height_cross_energy hn p hp d lambda hlambda N x0 r s T hr hst hK
  obtain ⟨ν1,νL,hν1loc,hν1reg,hν1rep,hνLloc,hνLreg,hνLrep,hlim1,hlimL,_⟩ :=
    height_comparison_actual_riesz_pairing_tendsto hn p hp d lambda hlambda N x0 r s T hr hst hK
  have heq1 : ν1 = μ1 := PParabolic.Capacity.Internal.Necessity.compact_potential_riesz_source_unique hn p hp dOne ν1 μ1
    hν1loc hν1reg hμ1loc hμ1reg hν1rep ⟨J1,hJ1,hμ1rep⟩
  have heqL : νL = μL := PParabolic.Capacity.Internal.Necessity.compact_potential_riesz_source_unique hn p hp dLambda νL μL
    hνLloc hνLreg hμLloc hμLreg hνLrep ⟨JL,hJL,hμLrep⟩
  subst ν1
  subst νL
  obtain ⟨_hcontact2,κ1,κL,hκ1loc,hκ1reg,hκ1rep,hκLloc,hκLreg,hκLrep,
    _hκ1fin,_hκLfin,_htop2,hcoll1,hcollL⟩ :=
      height_comparison_actual_contact_and_collars hn p hp d lambda hlambda N x0 r s T hr hst hK
  have heqκ1 : κ1 = μ1 := PParabolic.Capacity.Internal.Necessity.compact_potential_riesz_source_unique hn p hp dOne κ1 μ1
    hκ1loc hκ1reg hμ1loc hμ1reg hκ1rep ⟨J1,hJ1,hμ1rep⟩
  have heqκL : κL = μL := PParabolic.Capacity.Internal.Necessity.compact_potential_riesz_source_unique hn p hp dLambda κL μL
    hκLloc hκLreg hμLloc hμLreg hκLrep ⟨JL,hJL,hμLrep⟩
  subst κ1
  subst κL
  have hoff := height_comparison_actual_forward_average_off_top hn p hp d lambda hlambda N x0 r s T hr hst hK
  have htail : ∀ δ : ℝ, 0 < δ → Tendsto (fun τ : ℝ => lambda * Real.exp (-δ/τ))
      (𝓝[>] (0:ℝ)) (𝓝 0) := fun δ hδ => forward_exponential_tail_tendsto_zero δ lambda hδ
  obtain ⟨hsqrt,hshrinkingBound⟩ := shrinking_collar_sqrt_limits lambda
  have hsqrtzero : Tendsto Real.sqrt (𝓝[>] (0:ℝ)) (𝓝 0) := hsqrt.mono_right nhdsWithin_le_nhds
  have hshrinkingOff : ∀ τ : ℝ, 0 < τ → ∀ j x,
      x ∈ Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) →
      ∀ t ∈ Icc (s j) (T j-Real.sqrt τ),
        |τ⁻¹ * ∫ u in Ioi t, (lambda *
          (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) (x,u)).toReal -
          (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) (x,u)).toReal) *
            Real.exp ((t-u)/τ)| ≤ lambda * Real.exp (-Real.sqrt τ/τ) := by
    intro τ hτ
    exact hoff τ (Real.sqrt τ) hτ (Real.sqrt_nonneg τ)
  have hshrinkingColl1 := hcoll1.comp hsqrt
  have hshrinkingCollL := hcollL.comp hsqrt
  obtain ⟨H1,HL,hraw1,hrawL,_hInt1,_hIntL,huniq1,huniqL,hweak,hstrong1,hstrongL⟩ :=
    height_pair_actual_gradients_future_strong hn p hp d lambda hlambda
  have hHJ1 := huniq1 J1 hJ1
  have hHJL := huniqL JL hJL
  have hstrongJ1 : Tendsto (fun τ : ℝ => eLpNorm (fun z : PParabolic.Space n × ℝ =>
      (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • H1 (z.1,u)) - J1 z)
      p.q (volume.restrict (PParabolic.Capacity.continuation d))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply hstrong1.congr'
    apply Eventually.of_forall
    intro τ
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hHJ1)
  have hstrongJL : Tendsto (fun τ : ℝ => eLpNorm (fun z : PParabolic.Space n × ℝ =>
      (∫ u in Ioi z.2, (τ⁻¹ * Real.exp ((z.2-u)/τ)) • HL (z.1,u)) - JL z)
      p.q (volume.restrict (PParabolic.Capacity.continuation d))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    apply hstrongL.congr'
    apply Eventually.of_forall
    intro τ
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hHJL)
  refine ⟨hcontact,μ1,μL,J1,JL,hμ1loc,hμ1reg,hJ1,hμ1rep,hμLloc,hμLreg,hJL,hμLrep,
    htop,hoff,htail,hsqrtzero,hshrinkingBound,hshrinkingOff,hshrinkingColl1,hshrinkingCollL,
    hcoll1,hcollL,hlim1,hlimL,hS,hJ1lp,hJLlp,H1,HL,hraw1,hrawL,
    hHJ1,hHJL,hweak,hstrongJ1,hstrongJL,hE1,hEL,hcross,?_⟩
  exact hyoung lambda _ _ hlambda.1.le hE1 hEL hcross
end Wiener.Necessity
end
