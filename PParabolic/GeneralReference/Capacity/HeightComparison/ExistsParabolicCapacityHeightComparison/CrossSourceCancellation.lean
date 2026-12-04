/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.GeneralReference.CapacityDatum
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.Continuation.BalayageOrder
public import PParabolic.GeneralReference.ContinuationMeasure

import PParabolic.GeneralReference.Balayage
import PParabolic.GeneralReference.CompactObstacle
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.BoxContact
import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.ForwardPairings
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.Capacity.Infrastructure.Necessity.HeightComparisonForwardGradient

/-! Fixed finite-box, two-height cross-source cancellation data for the capacity comparison proof. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

private theorem finite_terminal_collar_tendsto_zero
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (C : Set X) (hC : MeasurableSet C) (time : X → ℝ) (htime : Measurable time)
    (T : ℝ) (hzero : μ (C ∩ time ⁻¹' ({T} : Set ℝ)) = 0) :
    Tendsto (fun h : ℝ => μ (C ∩ time ⁻¹' Set.Icc (T - 2*h) T))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let A : ℕ → Set X := fun k => C ∩ time ⁻¹' Set.Icc (T - 1/((k:ℝ)+1)) T
  have hA (k : ℕ) : NullMeasurableSet (A k) μ :=
    (hC.inter (measurableSet_Icc.preimage htime)).nullMeasurableSet
  have hmono : Antitone A := by
    intro k m hkm x hx
    have hk : (0:ℝ) < (k:ℝ)+1 := by positivity
    have hkm' : (k:ℝ)+1 ≤ (m:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hkm 1
    have hdiv := one_div_le_one_div_of_le hk hkm'
    exact ⟨hx.1, by constructor <;> linarith [hx.2.1, hx.2.2]⟩
  have hlimit : Tendsto (fun k : ℕ => T - 1/((k:ℝ)+1)) atTop (𝓝 T) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0))
  have hi : (⋂ k, A k) = C ∩ time ⁻¹' ({T} : Set ℝ) := by
    ext x
    constructor
    · intro hx
      have hxn := fun k => mem_iInter.mp hx k
      have hlo : T ≤ time x := le_of_tendsto hlimit (Eventually.of_forall fun k => (hxn k).2.1)
      exact ⟨(hxn 0).1, le_antisymm (hxn 0).2.2 hlo⟩
    · rintro ⟨hx, hT⟩
      have heq : time x = T := hT
      apply mem_iInter.mpr
      intro k
      refine ⟨hx, ?_⟩
      change time x ∈ Set.Icc (T - 1/((k:ℝ)+1)) T
      rw [heq]
      have hd : 0 ≤ 1/((k:ℝ)+1) := by positivity
      constructor <;> linarith
  have hseq := tendsto_measure_iInter_atTop hA hmono ⟨0, measure_ne_top μ _⟩
  rw [hi, hzero] at hseq
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ => lt_of_lt_of_le hb bot_le
  · intro b hb
    obtain ⟨k, hk⟩ := (hseq.eventually (gt_mem_nhds hb)).exists
    have hδ : 0 < 1/((k:ℝ)+1)/2 := by positivity
    filter_upwards [(eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with h hh hpos
    have hsub : C ∩ time ⁻¹' Set.Icc (T - 2*h) T ⊆ A k := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      constructor <;> linarith [hx.2.1, hx.2.2]
    exact lt_of_le_of_lt (measure_mono hsub) hk

private theorem finite_terminal_collars_tendsto_zero
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {N : ℕ} (C : Fin N → Set X) (hC : ∀ j, MeasurableSet (C j))
    (time : X → ℝ) (htime : Measurable time) (T : Fin N → ℝ)
    (hzero : ∀ j, μ (C j ∩ time ⁻¹' ({T j} : Set ℝ)) = 0) :
    Tendsto (fun h : ℝ => μ (⋃ j, C j ∩ time ⁻¹' Set.Icc (T j - 2*h) (T j)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  classical
  have hsum : Tendsto (fun h : ℝ => ∑ j, μ (C j ∩ time ⁻¹' Set.Icc (T j - 2*h) (T j)))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ (fun j _ =>
      finite_terminal_collar_tendsto_zero μ (C j) (hC j) time htime (T j) (hzero j)))
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ => lt_of_lt_of_le hb bot_le
  · intro b hb
    filter_upwards [hsum.eventually (gt_mem_nhds hb)] with h hh
    exact lt_of_le_of_lt (measure_iUnion_fintype_le μ _) hh

private theorem forward_average_zero_until_exp_tail
    (f : ℝ → ℝ) (τ b t T M : ℝ) (hτ : 0 < τ) (hbt : b < t) (htT : t ≤ T)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi b)))
    (hbound : ∀ u ∈ Ioi b, |f u| ≤ M)
    (hzero : ∀ u ∈ Ioc t T, f u = 0) :
    |τ⁻¹ * ∫ u in Ioi t, f u * Real.exp ((t-u)/τ)| ≤
      M * Real.exp ((t-T)/τ) := by
  have hweighted :=
    PParabolic.Capacity.Internal.Necessity.integrableOn_weighted_future_of_bounded
      hτ hf hbound
  have hi : IntegrableOn (fun u => f u * Real.exp ((t-u)/τ)) (Ioi t) := by
    have h := (hweighted.mono_set (by intro u hu; exact hbt.trans hu)).const_mul
      (Real.exp (t/τ))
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
        _ = ∫ _ in Ioc t T, (0:ℝ) :=
          setIntegral_congr_fun measurableSet_Ioc (fun u hu => by simp [hzero u hu])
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
  have havg := PParabolic.Capacity.Internal.Necessity.forward_exponential_average_abs_le
    hτ hf hbound (hbt.trans_le htT)
  rw [hsplit, heq]
  have hfactor : τ⁻¹ * (Real.exp ((t-T)/τ) *
      ∫ u in Ioi T, f u * Real.exp ((T-u)/τ)) =
      Real.exp ((t-T)/τ) *
        (τ⁻¹ * ∫ u in Ioi T, f u * Real.exp ((T-u)/τ)) := by ring
  rw [hfactor, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left havg (Real.exp_pos _).le).trans_eq (mul_comm _ _)

private theorem exp_tail_tendsto_zero (δ M : ℝ) (hδ : 0 < δ) :
    Tendsto (fun τ : ℝ => M * Real.exp (-δ/τ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hi : Tendsto (fun τ : ℝ => δ * τ⁻¹) (𝓝[>] (0:ℝ)) atTop :=
    (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] (0:ℝ)) atTop).const_mul_atTop hδ
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hi).const_mul M
  simpa only [mul_zero, Function.comp_def, neg_div, div_eq_mul_inv, neg_mul] using he

private theorem dominated_source_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A : ℝ → X → ℝ) (hAmeas : ∀ τ, 0 < τ → AEStronglyMeasurable (A τ) μ)
    (hAbound : ∀ τ, 0 < τ → ∀ᵐ x ∂μ, |A τ x| ≤ 1)
    (hAlimit : ∀ᵐ x ∂μ, Tendsto (fun τ => A τ x) (𝓝[>] (0:ℝ)) (𝓝 0)) :
    ∀ w : X → ℝ, ∀ C : ℝ, Measurable w → 0 ≤ C →
      (∀ x, |w x| ≤ C) →
      Tendsto (fun τ => ∫ x, w x * A τ x ∂μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  intro w C hw hC hwbound
  have hmeas : ∀ᶠ τ in 𝓝[>] (0:ℝ), AEStronglyMeasurable (fun x => w x * A τ x) μ := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact hw.aestronglyMeasurable.mul (hAmeas τ hτ)
  have hbound : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ᵐ x ∂μ, ‖w x * A τ x‖ ≤ C := by
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    filter_upwards [hAbound τ hτ] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |w x| * |A τ x| ≤ C * |A τ x| :=
        mul_le_mul_of_nonneg_right (hwbound x) (abs_nonneg _)
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hx hC
      _ = C := mul_one _
  have hpoint : ∀ᵐ x ∂μ,
      Tendsto (fun τ => w x * A τ x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    filter_upwards [hAlimit] with x hx
    simpa only [mul_zero] using hx.const_mul (w x)
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := 𝓝[>] (0:ℝ)) (F := fun τ x => w x * A τ x)
    (f := fun _ => (0:ℝ)) (bound := fun _ => C) hmeas hbound
    (integrable_const C) hpoint
  simpa using hlim

/-- The signed forward-source pairings vanish for the canonical height-one and height-`lambda` continuation measures. The proof uses box contact away from the box tops, null top slices, vanishing top collars, and terminal cutoffs equal to one on the source support after `d.top`. -/
theorem cross_source_cancellation
    {n N : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (lambda : ℝ)
    (hlambda : 0 < lambda ∧ lambda ≤ 1)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ
        (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ
        Icc (s j) (T j))) :
    let dOne : GeneralReference.CapacityDatum n :=
      { d with height := 1, height_pos := by norm_num }
    let dLambda : GeneralReference.CapacityDatum n :=
      { d with height := lambda, height_pos := hlambda.1 }
    let U := GeneralReference.continuation d.domain d.bottom
    let C : Fin N → Set (Space n) := fun j =>
      Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i))
    let K : Set U := Subtype.val ⁻¹' d.compactSet
    let POne := PParabolic.GeneralReference.compactBalayageToReal p dOne
    let PLambda := PParabolic.GeneralReference.compactBalayageToReal p dLambda
    let q : Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
    let μOne := GeneralReference.continuationMeasure hn p (Or.inr hp) dOne
    let μLambda := GeneralReference.continuationMeasure hn p (Or.inr hp) dLambda
    let collar : ℝ → Set U := fun δ =>
      ⋃ j, {z | z.val.1 ∈ C j ∧ z.val.2 ∈ Icc (T j - 2*δ) (T j)}
    let avg : ℝ → U → ℝ := fun ε z =>
      ε⁻¹ * ∫ u in Ioi z.val.2,
        q (z.val.1,u) * Real.exp ((z.val.2-u)/ε)
    Tendsto (fun δ : ℝ => μOne (collar δ)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun δ : ℝ => μLambda (collar δ)) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    (∀ ε, 0 < ε → ∀ δ, 0 < δ → ∀ z : U, z ∈ K → z ∉ collar δ →
      |avg ε z| ≤ lambda * Real.exp (-δ/ε)) ∧
    (∀ w : U → ℝ, ∀ B : ℝ, Measurable w → 0 ≤ B →
      (∀ z, |w z| ≤ B) →
      Tendsto (fun ε : ℝ => ∫ z : U, -lambda * (w z * avg ε z) ∂μOne)
        (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => ∫ z : U, w z * avg ε z ∂μLambda)
        (𝓝[>] (0:ℝ)) (𝓝 0)) ∧
    (∀ R (χ : ℝ → ℝ), d.top < R → (∀ t, t ≤ R → χ t = 1) →
      ∀ (w : U → ℝ) (ε : ℝ), 0 < ε →
        (∫ z : U, -lambda * (w z * (χ z.val.2 * avg ε z)) ∂μOne) =
            ∫ z : U, -lambda * (w z * avg ε z) ∂μOne ∧
        (∫ z : U, w z * (χ z.val.2 * avg ε z) ∂μLambda) =
            ∫ z : U, w z * avg ε z ∂μLambda) := by
  classical
  dsimp only
  let dOne : GeneralReference.CapacityDatum n :=
    { d with height := 1, height_pos := by norm_num }
  let dLambda : GeneralReference.CapacityDatum n :=
    { d with height := lambda, height_pos := hlambda.1 }
  let U := GeneralReference.continuation d.domain d.bottom
  let C : Fin N → Set (Space n) := fun j =>
    Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i))
  let K : Set U := Subtype.val ⁻¹' d.compactSet
  let POne := PParabolic.GeneralReference.compactBalayageToReal p dOne
  let PLambda := PParabolic.GeneralReference.compactBalayageToReal p dLambda
  let q : Space n × ℝ → ℝ := fun z => lambda * POne z - PLambda z
  let μOne := GeneralReference.continuationMeasure hn p (Or.inr hp) dOne
  let μLambda := GeneralReference.continuationMeasure hn p (Or.inr hp) dLambda
  let collar : ℝ → Set U := fun δ =>
    ⋃ j, {z | z.val.1 ∈ C j ∧ z.val.2 ∈ Icc (T j - 2*δ) (T j)}
  let avg : ℝ → U → ℝ := fun ε z =>
    ε⁻¹ * ∫ u in Ioi z.val.2,
      q (z.val.1,u) * Real.exp ((z.val.2-u)/ε)

  obtain ⟨_, _, _, _, _, _, hBoundOne, hBoundLambda, _, hRegOne, _, _,
      hSuppOne, hFiniteOne, _, hRegLambda, _, _, hSuppLambda, hFiniteLambda⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.forward_pair_fixed_riesz_data hn p hp d lambda hlambda
  let _ : IsFiniteMeasure μOne := ⟨hFiniteOne⟩
  let _ : IsFiniteMeasure μLambda := ⟨hFiniteLambda⟩
  have hKOne : dOne.compactSet = ⋃ j : Fin N, (C j ×ˢ Icc (s j) (T j)) := by
    simpa [dOne, C] using hK
  have hKLambda : dLambda.compactSet = ⋃ j : Fin N, (C j ×ˢ Icc (s j) (T j)) := by
    simpa [dLambda, C] using hK
  obtain ⟨hContactOne, _, hTopOne⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.box_contact hn p hp dOne lo hi s T hInterior hst hKOne
  obtain ⟨hContactLambda, _, hTopLambda⟩ :=
    PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.box_contact hn p hp dLambda lo hi s T hInterior hst hKLambda
  have hTime : Measurable (fun z : U => z.val.2) :=
    continuous_snd.comp continuous_subtype_val |>.measurable
  have hCmeas : ∀ j, MeasurableSet {z : U | z.val.1 ∈ C j} := by
    intro j
    have hCj : MeasurableSet (C j) := by
      apply (measurableSet_pi Set.countable_univ).2
      left
      intro i _
      exact measurableSet_Icc
    have hProd : MeasurableSet (C j ×ˢ (Set.univ : Set ℝ)) := hCj.prod MeasurableSet.univ
    have hEq : {z : U | z.val.1 ∈ C j} =
        (Subtype.val : U → Space n × ℝ) ⁻¹' (C j ×ˢ (Set.univ : Set ℝ)) := by
      ext z
      simp
    rw [hEq]
    exact hProd.preimage continuous_subtype_val.measurable
  have hTopMeasureOne : ∀ j,
      μOne ({z : U | z.val.1 ∈ C j} ∩ (fun z : U => z.val.2) ⁻¹' ({T j} : Set ℝ)) = 0 := by
    intro j
    have h := hTopOne j
    have hEq : ({z : U | z.val.1 ∈ C j} ∩
        (fun z : U => z.val.2) ⁻¹' ({T j} : Set ℝ)) =
        Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ)) := by
      ext z
      simp [C]
    rw [hEq]
    exact h
  have hTopMeasureLambda : ∀ j,
      μLambda ({z : U | z.val.1 ∈ C j} ∩ (fun z : U => z.val.2) ⁻¹' ({T j} : Set ℝ)) = 0 := by
    intro j
    have h := hTopLambda j
    have hEq : ({z : U | z.val.1 ∈ C j} ∩
        (fun z : U => z.val.2) ⁻¹' ({T j} : Set ℝ)) =
        Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ)) := by
      ext z
      simp [C]
    rw [hEq]
    exact h
  have hTopSetOne : μOne (⋃ j : Fin N,
      {z : U | z.val.1 ∈ C j ∧ z.val.2 = T j}) = 0 := by
    apply measure_iUnion_null
    intro j
    have h := hTopMeasureOne j
    have hEq : {z : U | z.val.1 ∈ C j ∧ z.val.2 = T j} =
        {z : U | z.val.1 ∈ C j} ∩ (fun z : U => z.val.2) ⁻¹' ({T j} : Set ℝ) := by
      ext z
      simp
    rw [hEq]
    exact h
  have hTopSetLambda : μLambda (⋃ j : Fin N,
      {z : U | z.val.1 ∈ C j ∧ z.val.2 = T j}) = 0 := by
    apply measure_iUnion_null
    intro j
    have h := hTopMeasureLambda j
    have hEq : {z : U | z.val.1 ∈ C j ∧ z.val.2 = T j} =
        {z : U | z.val.1 ∈ C j} ∩ (fun z : U => z.val.2) ⁻¹' ({T j} : Set ℝ) := by
      ext z
      simp
    rw [hEq]
    exact h
  have hcollarOne := finite_terminal_collars_tendsto_zero μOne
    (fun j => {z : U | z.val.1 ∈ C j}) hCmeas (fun z => z.val.2) hTime T hTopMeasureOne
  have hcollarLambda := finite_terminal_collars_tendsto_zero μLambda
    (fun j => {z : U | z.val.1 ∈ C j}) hCmeas (fun z => z.val.2) hTime T hTopMeasureLambda
  have hKaeOne : ∀ᵐ z ∂μOne, z ∈ K := by
    filter_upwards [Measure.support_mem_ae_of_regular (μ := μOne)] with z hz
    exact hSuppOne hz
  have hKaeLambda : ∀ᵐ z ∂μLambda, z ∈ K := by
    filter_upwards [Measure.support_mem_ae_of_regular (μ := μLambda)] with z hz
    exact hSuppLambda hz

  have hBounds (x : Space n) (hx : x ∈ d.domain.carrier) (t : ℝ) (ht : d.bottom < t) :
      |q (x,t)| ≤ lambda := by
    have hz : (x,t) ∈ U := by
      change x ∈ d.domain.carrier ∧ d.bottom < t
      exact ⟨hx, ht⟩
    have h1 := hBoundOne (x,t) (by simpa [U, dOne] using hz)
    have hL := hBoundLambda (x,t) (by simpa [U, dLambda] using hz)
    dsimp [q, POne, PLambda]
    rcases h1 with ⟨h10, h11⟩
    rcases hL with ⟨hL0, hLL⟩
    apply abs_le.mpr
    constructor <;> nlinarith [hlambda.1]

  obtain ⟨uOne, huOne, hsuperOne, _, _, _, _, _, _⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      dOne.domain dOne.bottom (GeneralReference.compactObstacle dOne)
  obtain ⟨uLambda, huLambda, hsuperLambda, _, _, _, _, _, _⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      dLambda.domain dLambda.bottom (GeneralReference.compactObstacle dLambda)
  have hSection (x : Space n) (hx : x ∈ d.domain.carrier) :
      AEStronglyMeasurable (fun t => q (x,t)) (volume.restrict (Ioi d.bottom)) := by
    have h1 := PParabolic.GeneralReference.aestronglyMeasurable_time_section_of_superparabolic p d.domain d.bottom
      uOne hsuperOne x hx
    have hL := PParabolic.GeneralReference.aestronglyMeasurable_time_section_of_superparabolic p d.domain d.bottom
      uLambda hsuperLambda x hx
    have hrealOne (t : ℝ) (ht : d.bottom < t) : POne (x,t) = uOne (x,t) := by
      have hz : (x,t) ∈ U := ⟨hx,ht⟩
      have hzOne : (x,t) ∈ GeneralReference.continuation dOne.domain dOne.bottom := by
        simpa [dOne, U] using hz
      have heq := congrArg EReal.toReal (huOne ⟨(x,t), hzOne⟩)
      simpa [POne, PParabolic.GeneralReference.compactBalayageToReal, dOne, U, hz] using heq.symm
    have hrealLambda (t : ℝ) (ht : d.bottom < t) : PLambda (x,t) = uLambda (x,t) := by
      have hz : (x,t) ∈ U := ⟨hx,ht⟩
      have hzLambda : (x,t) ∈ GeneralReference.continuation dLambda.domain dLambda.bottom := by
        simpa [dLambda, U] using hz
      have heq := congrArg EReal.toReal (huLambda ⟨(x,t), hzLambda⟩)
      simpa [PLambda, PParabolic.GeneralReference.compactBalayageToReal, dLambda, U, hz] using heq.symm
    have hEq : (fun t => q (x,t)) =ᵐ[volume.restrict (Ioi d.bottom)]
        (fun t => lambda * uOne (x,t) - uLambda (x,t)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      simp [q, hrealOne t ht, hrealLambda t ht]
    exact ((h1.const_mul lambda).sub hL).congr hEq.symm

  have hContactQ : ∀ j x t, x ∈ C j → t ∈ Ioc (s j) (T j) → q (x,t) = 0 := by
    intro j x t hx ht
    have hzK : (x,t) ∈ d.compactSet := by
      rw [hK]
      exact mem_iUnion.mpr ⟨j, hx, ⟨ht.1.le, ht.2⟩⟩
    have hzU : (x,t) ∈ U := by
      exact ⟨(d.subset hzK).1, (d.subset hzK).2.1⟩
    have hzOne : (x,t) ∈ GeneralReference.continuation dOne.domain dOne.bottom := by
      simpa [dOne, U] using hzU
    have hzLambda : (x,t) ∈ GeneralReference.continuation dLambda.domain dLambda.bottom := by
      simpa [dLambda, U] using hzU
    let zOne : GeneralReference.continuation dOne.domain dOne.bottom := ⟨(x,t), hzOne⟩
    let zLambda : GeneralReference.continuation dLambda.domain dLambda.bottom := ⟨(x,t), hzLambda⟩
    have hboxOne : (x,t) ∈ C j ×ˢ Ioc (s j) (T j) := ⟨hx, ht⟩
    have hboxLambda : (x,t) ∈ C j ×ˢ Ioc (s j) (T j) := ⟨hx, ht⟩
    have hP1 : POne (x,t) = 1 := by
      have h := congrArg EReal.toReal
        (hContactOne j zOne (by simpa [zOne, C] using hboxOne))
      simpa [POne, PParabolic.GeneralReference.compactBalayageToReal, dOne, U, hzU] using h
    have hPL : PLambda (x,t) = lambda := by
      have h := congrArg EReal.toReal
        (hContactLambda j zLambda (by simpa [zLambda, C] using hboxLambda))
      simpa [PLambda, PParabolic.GeneralReference.compactBalayageToReal, dLambda, U, hzU] using h
    simp [q, hP1, hPL]

  have hAvgContinuous (ε : ℝ) (hε : 0 < ε) :
      ContinuousOn (fun z : U => avg ε z) univ := by
    have hθ : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (1:ℝ)) := contDiff_const
    have h := PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison.forward_average_admissibility hn p hp d lambda ε
      hlambda hε (fun _ => (1:ℝ)) hθ lo hi s T hInterior hst hK
    exact h.1.comp continuous_subtype_val.continuousOn fun z hz => z.property

  have hAvgBoundOne (ε : ℝ) (hε : 0 < ε) (z : U) (hz : z ∈ K) :
      |avg ε z| ≤ lambda := by
    have hqmeas := hSection z.val.1 (d.subset (by simpa [K] using hz)).1
    have hqbound : ∀ u ∈ Ioi d.bottom, |q (z.val.1,u)| ≤ lambda := by
      intro u hu
      exact hBounds z.val.1 (d.subset (by simpa [K] using hz)).1 u hu
    have h := PParabolic.Capacity.Internal.Necessity.forward_exponential_average_abs_le
      hε hqmeas hqbound (d.subset (by simpa [K] using hz)).2.1
    simpa [avg] using h

  have hAvgTailBox (ε : ℝ) (hε : 0 < ε) (z : U) (hzK : z ∈ K)
      (j : Fin N) (hx : z.val.1 ∈ C j) (ht : z.val.2 ∈ Icc (s j) (T j)) :
      |avg ε z| ≤ lambda * Real.exp ((z.val.2-T j)/ε) := by
    have hzBase := d.subset (by simpa [K] using hzK)
    have hsec := hSection z.val.1 hzBase.1
    have hqbound : ∀ u ∈ Ioi d.bottom, |q (z.val.1,u)| ≤ lambda := by
      intro u hu
      exact hBounds z.val.1 hzBase.1 u hu
    have hzero : ∀ u ∈ Ioc z.val.2 (T j), q (z.val.1,u) = 0 := by
      intro u hu
      exact hContactQ j z.val.1 u hx ⟨lt_of_le_of_lt ht.1 hu.1, hu.2⟩
    have htail := forward_average_zero_until_exp_tail
      (fun u => q (z.val.1,u)) ε d.bottom z.val.2 (T j) lambda hε
      hzBase.2.1 ht.2 hsec hqbound hzero
    simpa [avg] using htail

  have hAvgTail (ε : ℝ) (hε : 0 < ε) (δ : ℝ) (hδ : 0 < δ)
      (z : U) (hzK : z ∈ K) (hzCollar : z ∉ collar δ) :
      |avg ε z| ≤ lambda * Real.exp (-δ/ε) := by
    have hzCompact : z.val ∈ d.compactSet := by simpa [K] using hzK
    have hzBox : z.val ∈ ⋃ j : Fin N, C j ×ˢ Icc (s j) (T j) := by
      rw [← hK]
      exact hzCompact
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzBox
    have hfar : z.val.2 < T j - 2*δ := by
      have hnotj : ¬ (z.val.1 ∈ C j ∧ z.val.2 ∈ Icc (T j - 2*δ) (T j)) := by
        intro hmem
        exact hzCollar (mem_iUnion.mpr ⟨j, hmem⟩)
      by_contra hfar
      exact hnotj ⟨hj.1, ⟨le_of_not_gt hfar, hj.2.2⟩⟩
    have htail := hAvgTailBox ε hε z hzK j hj.1 hj.2
    have hexp : Real.exp ((z.val.2-T j)/ε) ≤ Real.exp (-δ/ε) := by
      apply Real.exp_le_exp.mpr
      apply (div_le_div_iff_of_pos_right hε).mpr
      linarith
    exact htail.trans (mul_le_mul_of_nonneg_left hexp hlambda.1.le)

  have hPointOne : ∀ᵐ z ∂μOne,
      Tendsto (fun ε => avg ε z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hnotTop : ∀ᵐ z ∂μOne,
        z ∉ ⋃ j : Fin N, {z : U | z.val.1 ∈ C j ∧ z.val.2 = T j} := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hTopSetOne
    filter_upwards [hKaeOne, hnotTop] with z hzK hzTop
    have hzCompact : z.val ∈ d.compactSet := by simpa [K] using hzK
    have hzBox : z.val ∈ ⋃ j : Fin N, C j ×ˢ Icc (s j) (T j) := by
      rw [← hK]
      exact hzCompact
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzBox
    have hne : z.val.2 ≠ T j := by
      intro heq
      apply hzTop
      apply mem_iUnion.mpr
      refine ⟨j, ?_⟩
      simp [heq, hj.1]
    have hgap : 0 < T j-z.val.2 := sub_pos.mpr (lt_of_le_of_ne hj.2.2 hne)
    have htail (ε : ℝ) (hε : 0 < ε) :
        |avg ε z| ≤ lambda * Real.exp ((z.val.2-T j)/ε) :=
      hAvgTailBox ε hε z hzK j hj.1 hj.2
    have hlimnorm : Tendsto (fun ε => |avg ε z|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (exp_tail_tendsto_zero (T j-z.val.2) lambda hgap)
        (Eventually.of_forall fun _ => abs_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hexp : (z.val.2-T j)/ε = -(T j-z.val.2)/ε := by ring
      rw [← hexp]
      exact htail ε hε
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hlimnorm

  have hPointLambda : ∀ᵐ z ∂μLambda,
      Tendsto (fun ε => avg ε z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hnotTop : ∀ᵐ z ∂μLambda,
        z ∉ ⋃ j : Fin N, {z : U | z.val.1 ∈ C j ∧ z.val.2 = T j} := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hTopSetLambda
    filter_upwards [hKaeLambda, hnotTop] with z hzK hzTop
    have hzCompact : z.val ∈ d.compactSet := by simpa [K] using hzK
    have hzBox : z.val ∈ ⋃ j : Fin N, C j ×ˢ Icc (s j) (T j) := by
      rw [← hK]
      exact hzCompact
    obtain ⟨j, hj⟩ := mem_iUnion.mp hzBox
    have hne : z.val.2 ≠ T j := by
      intro heq
      apply hzTop
      apply mem_iUnion.mpr
      refine ⟨j, ?_⟩
      simp [heq, hj.1]
    have hgap : 0 < T j-z.val.2 := sub_pos.mpr (lt_of_le_of_ne hj.2.2 hne)
    have htail (ε : ℝ) (hε : 0 < ε) :
        |avg ε z| ≤ lambda * Real.exp ((z.val.2-T j)/ε) :=
      hAvgTailBox ε hε z hzK j hj.1 hj.2
    have hlimnorm : Tendsto (fun ε => |avg ε z|) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds (exp_tail_tendsto_zero (T j-z.val.2) lambda hgap)
        (Eventually.of_forall fun _ => abs_nonneg _) ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hexp : (z.val.2-T j)/ε = -(T j-z.val.2)/ε := by ring
      rw [← hexp]
      exact htail ε hε
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hlimnorm

  have hBoundOneAE (ε : ℝ) (hε : 0 < ε) : ∀ᵐ z ∂μOne, |avg ε z| ≤ 1 := by
    filter_upwards [hKaeOne] with z hz
    exact (hAvgBoundOne ε hε z hz).trans hlambda.2
  have hBoundLambdaAE (ε : ℝ) (hε : 0 < ε) : ∀ᵐ z ∂μLambda, |avg ε z| ≤ 1 := by
    filter_upwards [hKaeLambda] with z hz
    exact (hAvgBoundOne ε hε z hz).trans hlambda.2
  have hMeasOne (ε : ℝ) (hε : 0 < ε) : AEStronglyMeasurable (avg ε) μOne := by
    exact (continuousOn_univ.mp (hAvgContinuous ε hε)).measurable.aestronglyMeasurable
  have hMeasLambda (ε : ℝ) (hε : 0 < ε) : AEStronglyMeasurable (avg ε) μLambda := by
    exact (continuousOn_univ.mp (hAvgContinuous ε hε)).measurable.aestronglyMeasurable
  have hsourceOne := dominated_source_integral μOne (avg ·)
    hMeasOne hBoundOneAE hPointOne
  have hsourceLambda := dominated_source_integral μLambda (avg ·)
    hMeasLambda hBoundLambdaAE hPointLambda

  refine ⟨hcollarOne, hcollarLambda, ?_, ?_, ?_⟩
  · intro ε hε δ hδ z hzK hznot
    exact hAvgTail ε hε δ hδ z hzK hznot
  · intro w B hw hB hwb
    have hOne := hsourceOne w B hw hB hwb
    have hLambda := hsourceLambda w B hw hB hwb
    constructor
    · have hscaled := hOne.const_mul (-lambda)
      have heq : (fun ε => ∫ z : U, -lambda * (w z * avg ε z) ∂μOne) =
          (fun ε => -lambda * ∫ z : U, w z * avg ε z ∂μOne) := by
        funext ε
        rw [integral_const_mul]
      rw [heq]
      simpa using hscaled
    · exact hLambda
  · intro R χ hR hχ w ε hε
    have hsourceAEOne : ∀ᵐ z ∂μOne, z.val ∈ d.compactSet := by
      filter_upwards [hKaeOne] with z hz
      change z.val ∈ d.compactSet at hz
      exact hz
    have hsourceAELambda : ∀ᵐ z ∂μLambda, z.val ∈ d.compactSet := by
      filter_upwards [hKaeLambda] with z hz
      change z.val ∈ d.compactSet at hz
      exact hz
    have hχOne : ∀ᵐ z ∂μOne, χ z.val.2 = 1 := by
      filter_upwards [hsourceAEOne] with z hz
      exact hχ z.val.2 ((d.subset hz).2.2.le.trans hR.le)
    have hχLambda : ∀ᵐ z ∂μLambda, χ z.val.2 = 1 := by
      filter_upwards [hsourceAELambda] with z hz
      exact hχ z.val.2 ((d.subset hz).2.2.le.trans hR.le)
    constructor
    · apply integral_congr_ae
      filter_upwards [hχOne] with z hz
      rw [hz]
      simp
    · apply integral_congr_ae
      filter_upwards [hχLambda] with z hz
      rw [hz]
      simp



end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
