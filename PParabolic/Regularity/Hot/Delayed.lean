/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Existence.Rothe.Variational.LimitPassages.GoodTimes
public import PParabolic.Analysis.Geometry.EuclideanBall
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Measure.SeparableMeasure
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Hot
end Wiener.LocalEnergy.Hot

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Hot

@[expose] def _root_.PParabolic.Regularity.LocalEnergy.Hot.spatialBall {n : ℕ} (x : PParabolic.Space n) (r : ℝ) : Set (PParabolic.Space n) :=
  {y | PParabolic.spatialLength (y-x) < r}

-- Strong local value-Lp differentiation of the original slice. Extended
-- nonnegative integrals prevent integral_undef from certifying bad times.
-- No gradient-slice or L2 trace convention is imposed on raw weak inputs.
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → R < 8 →
    MemLp (fun x => u (x,t)) p.q (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R)) ∧
    (∃ ε : ℝ, 0 < ε ∧
      MemLp u p.q (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R ×ˢ Ioo (t-ε) (t+ε)))) ∧
    Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
      ∫⁻ s in Ioo (t-h) (t+h), ∫⁻ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R,
        ENNReal.ofReal (|u (x,s)-u (x,t)| ^ p.val))
      (𝓝[>] 0) (𝓝 0)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono {n : ℕ} (x : PParabolic.Space n) {r R : ℝ} (h : r ≤ R) :
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x R := fun _ hy => lt_of_lt_of_le hy h

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq {n : ℕ} (r : ℝ) :
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) r = PParabolic.euclideanBall r := by
  ext x
  simp only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, PParabolic.euclideanBall, sub_zero, mem_ofPred_eq]

private theorem strong_time_average_mono_radius {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (t : ℝ) {r R : ℝ} (hrR : r ≤ R)
    (hR : Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
      ∫⁻ s in Ioo (t-h) (t+h), ∫⁻ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R,
        ENNReal.ofReal (|u (x,s)-u (x,t)| ^ p.val)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
      ∫⁻ s in Ioo (t-h) (t+h), ∫⁻ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r,
        ENNReal.ofReal (|u (x,s)-u (x,t)| ^ p.val)) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR
  · intro h
    exact bot_le
  · intro h
    apply mul_le_mul_right
    apply lintegral_mono
    intro s
    exact lintegral_mono_set (PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono 0 hrR)

private theorem isLebesgueTime_of_rational_radii {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (t : ℝ)
    (h : ∀ q : ℚ, 0 < (q : ℝ) → (q : ℝ) < 8 →
      MemLp (fun x => u (x,t)) p.q (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 q)) ∧
      (∃ ε : ℝ, 0 < ε ∧
        MemLp u p.q (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 q ×ˢ Ioo (t-ε) (t+ε)))) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
        ∫⁻ s in Ioo (t-h) (t+h), ∫⁻ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 q,
          ENNReal.ofReal (|u (x,s)-u (x,t)| ^ p.val)) (𝓝[>] 0) (𝓝 0)) :
    PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t := by
  intro R hR hR8
  obtain ⟨q, hRq, hq8⟩ := exists_rat_btwn hR8
  obtain ⟨hslice, ⟨ε, hε, hprod⟩, havg⟩ := h q (hR.trans hRq) hq8
  have hsub := PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono (0 : PParabolic.Space n) hRq.le
  refine ⟨hslice.mono_measure (Measure.restrict_mono hsub le_rfl),
    ⟨ε, hε, hprod.mono_measure (Measure.restrict_mono (prod_mono hsub Subset.rfl) le_rfl)⟩,
    strong_time_average_mono_radius p u t hRq.le havg⟩

private theorem raw_local_product_memLp {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {a b t R : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo a b ⊆ U)
    (ht : t ∈ Ioo a b) (hR : R < 8) :
    ∃ ε : ℝ, 0 < ε ∧
      MemLp u p.q (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R ×ˢ Ioo (t-ε) (t+ε))) := by
  let ε := min (t-a) (b-t) / 2
  have hε : 0 < ε := div_pos (lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)) (by norm_num)
  have hεa : ε < t-a := by dsimp [ε]; linarith [ht.1, min_le_left (t-a) (b-t)]
  have hεb : ε < b-t := by dsimp [ε]; linarith [ht.2, min_le_right (t-a) (b-t)]
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hcl : closure (PParabolic.euclideanBall (n := n) R) ⊆ {x | PParabolic.spatialLength x ≤ R} :=
    closure_minimal (fun x hx => show PParabolic.spatialLength x ≤ R from le_of_lt hx) (isClosed_Iic.preimage hc)
  have he := hu.2.2 (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R)
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure (PParabolic.Analysis.isBounded_euclideanBall R).closure)
    (t-ε) (t+ε) (by linarith only [hε]) (by
      intro z hz
      apply hroom
      rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
      exact ⟨lt_of_le_of_lt (hcl hz.1) hR, by
        constructor <;> linarith [hz.2.1, hz.2.2]⟩)
  refine ⟨ε, hε, ?_⟩
  rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
  simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] using he.value_memLp

private theorem ae_isLebesgueTime_of_rational_radii {n : ℕ} (p : PParabolic.Exponent)
    (u : PParabolic.Space n × ℝ → ℝ) (I : Set ℝ)
    (h : ∀ q : ℚ, ∀ᵐ t ∂volume.restrict I,
      0 < (q : ℝ) → (q : ℝ) < 8 →
      MemLp (fun x => u (x,t)) p.q (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 q)) ∧
      (∃ ε : ℝ, 0 < ε ∧
        MemLp u p.q (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 q ×ˢ Ioo (t-ε) (t+ε)))) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
        ∫⁻ s in Ioo (t-h) (t+h), ∫⁻ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 q,
          ENNReal.ofReal (|u (x,s)-u (x,t)| ^ p.val)) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ t ∂volume.restrict I, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t := by
  filter_upwards [ae_all_iff.mpr h] with t ht
  exact isLebesgueTime_of_rational_radii p u t ht

private theorem ae_on_interval_of_local_ae (I : Set ℝ) (P : ℝ → Prop)
    (h : ∀ t ∈ I, ∃ ε : ℝ, 0 < ε ∧
      ∀ᵐ τ ∂volume.restrict (Ioo (t-ε) (t+ε)), P τ) :
    ∀ᵐ t ∂volume.restrict I, P t := by
  apply (HereditarilyLindelofSpace.isLindelof I).induction_on
      (p := fun S => ∀ᵐ t ∂volume.restrict S, P t)
  · intro S T hST hT
    exact ae_restrict_of_ae_restrict_of_subset hST hT
  · intro S hS hP
    rw [sUnion_eq_biUnion]
    exact (ae_restrict_biUnion_iff (fun S : Set ℝ => S) hS P).mpr hP
  · intro t ht
    obtain ⟨ε, hε, he⟩ := h t ht
    exact ⟨Ioo (t-ε) (t+ε), mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (by linarith only [hε]) (by linarith only [hε])), he⟩

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.positive_measure_good_strict_density
    {I Q : Set ℝ} (hI : MeasurableSet I) (hfinite : volume I ≠ ∞)
    (m : ℝ → ℝ) (α : ℝ) (hα : 0 ≤ α) (good : ℝ → Prop)
    (hm : IntegrableOn m I)
    (hzero : ∀ t ∉ Q, m t = 0)
    (hgood : ∀ᵐ t ∂volume.restrict I, t ∈ Q → good t)
    (haverage : α * (volume I).toReal < ∫ t in I, m t) :
    0 < volume {t ∈ I ∩ Q | good t ∧ α < m t} := by
  let : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr hfinite
  by_contra hpos
  have hz : volume {t ∈ I ∩ Q | good t ∧ α < m t} = 0 :=
    le_antisymm (le_of_not_gt hpos) bot_le
  have hnot : ∀ᵐ t ∂volume, t ∉ {t ∈ I ∩ Q | good t ∧ α < m t} :=
    measure_eq_zero_iff_ae_notMem.mp hz
  have hbound : ∀ᵐ t ∂volume.restrict I, m t ≤ α := by
    filter_upwards [ae_restrict_of_ae hnot, ae_restrict_mem hI, hgood] with t ht hti htg
    by_cases htQ : t ∈ Q
    · exact le_of_not_gt (fun hlt => ht ⟨⟨hti, htQ⟩, htg htQ, hlt⟩)
    · rw [hzero t htQ]
      exact hα
  have hle := integral_mono_ae hm (integrable_const α) hbound
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hle
  exact (not_lt_of_ge hle) haverage

private theorem extended_power_difference_triangle (p : PParabolic.Exponent) (a b c : ℝ) :
    ENNReal.ofReal (|a-b| ^ p.val) ≤ (2 : ℝ≥0∞)^p.val *
      (ENNReal.ofReal (|a-c| ^ p.val) + ENNReal.ofReal (|b-c| ^ p.val)) := by
  have htri : ENNReal.ofReal |a-b| ≤ ENNReal.ofReal |a-c| + ENNReal.ofReal |b-c| := by
    rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [abs_sub_comm c b] using abs_sub_le a c b
  rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) p.pos.le,
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) p.pos.le,
    ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) p.pos.le]
  exact (ENNReal.rpow_le_rpow htri p.pos.le).trans
    (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ p.pos.le)

private theorem extended_spatial_power_difference_triangle {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p : PParabolic.Exponent) (f g v : X → ℝ)
    (hgv : AEMeasurable (fun x => ENNReal.ofReal (|g x-v x| ^ p.val)) μ) :
    (∫⁻ x, ENNReal.ofReal (|f x-g x| ^ p.val) ∂μ) ≤ (2 : ℝ≥0∞)^p.val *
      ((∫⁻ x, ENNReal.ofReal (|f x-v x| ^ p.val) ∂μ) +
        ∫⁻ x, ENNReal.ofReal (|g x-v x| ^ p.val) ∂μ) := by
  calc
    _ ≤ ∫⁻ x, (2 : ℝ≥0∞)^p.val *
        (ENNReal.ofReal (|f x-v x| ^ p.val) + ENNReal.ofReal (|g x-v x| ^ p.val)) ∂μ :=
      lintegral_mono (fun x => extended_power_difference_triangle p (f x) (g x) (v x))
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by finiteness), lintegral_add_right' _ hgv]

private theorem tendsto_zero_of_vanishing_upper_limits {ι : Type*} {l : Filter ι}
    (f : ι → ℝ≥0∞) (g : ℕ → ι → ℝ≥0∞) (c : ℕ → ℝ≥0∞)
    (hc : Tendsto c atTop (𝓝 0)) (hg : ∀ n, Tendsto (g n) l (𝓝 (c n)))
    (hbound : ∀ n, ∀ᶠ i in l, f i ≤ g n i) : Tendsto f l (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := (hc.eventually (gt_mem_nhds hε)).exists
  filter_upwards [hbound n, (hg n).eventually (gt_mem_nhds hn)] with i hi hgi
  exact hi.trans hgi.le

private theorem normalized_interval_measure (t h : ℝ) (hh : 0 < h) :
    ENNReal.ofReal ((2*h)⁻¹) * volume (Ioo (t-h) (t+h)) = 1 := by
  rw [Real.volume_Ioo, show t+h-(t-h) = 2*h by ring,
    ENNReal.ofReal_inv_of_pos (mul_pos (by norm_num) hh)]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (by positivity))
    ENNReal.ofReal_ne_top

private theorem strong_time_average_of_reference_approximations
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (p : PParabolic.Exponent)
    (u : X × ℝ → ℝ) (t : ℝ) (v : ℕ → X → ℝ)
    (hv : ∀ j, AEMeasurable (fun x => ENNReal.ofReal (|u (x,t)-v j x| ^ p.val)) μ)
    (he : Tendsto (fun j => ∫⁻ x, ENNReal.ofReal (|u (x,t)-v j x| ^ p.val) ∂μ)
      atTop (𝓝 0))
    (havg : ∀ j, Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
      ∫⁻ s in Ioo (t-h) (t+h), ∫⁻ x, ENNReal.ofReal (|u (x,s)-v j x| ^ p.val) ∂μ)
      (𝓝[>] 0) (𝓝 (∫⁻ x, ENNReal.ofReal (|u (x,t)-v j x| ^ p.val) ∂μ))) :
    Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
      ∫⁻ s in Ioo (t-h) (t+h), ∫⁻ x, ENNReal.ofReal (|u (x,s)-u (x,t)| ^ p.val) ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  let K : ℝ≥0∞ := 2^p.val
  let e := fun j => ∫⁻ x, ENNReal.ofReal (|u (x,t)-v j x| ^ p.val) ∂μ
  let A := fun j h => ENNReal.ofReal ((2*h)⁻¹) *
    ∫⁻ s in Ioo (t-h) (t+h), ∫⁻ x, ENNReal.ofReal (|u (x,s)-v j x| ^ p.val) ∂μ
  have hK : K ≠ ∞ := by dsimp [K]; finiteness
  apply tendsto_zero_of_vanishing_upper_limits _
    (fun j h => K * (A j h + e j)) (fun j => K * (e j + e j))
  · have hc := ENNReal.Tendsto.const_mul (he.add he) (Or.inr hK)
    simpa only [add_zero, mul_zero] using hc
  · intro j
    exact ENNReal.Tendsto.const_mul ((havg j).add_const (e j)) (Or.inr hK)
  · intro j
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : 0 < h := hh
    have htri : (∫⁻ s in Ioo (t-h) (t+h),
        ∫⁻ x, ENNReal.ofReal (|u (x,s)-u (x,t)| ^ p.val) ∂μ) ≤
        K * ((∫⁻ s in Ioo (t-h) (t+h),
          ∫⁻ x, ENNReal.ofReal (|u (x,s)-v j x| ^ p.val) ∂μ) +
            e j * volume (Ioo (t-h) (t+h))) := by
      calc
        _ ≤ ∫⁻ s in Ioo (t-h) (t+h), K *
            ((∫⁻ x, ENNReal.ofReal (|u (x,s)-v j x| ^ p.val) ∂μ) + e j) :=
          lintegral_mono (fun s => extended_spatial_power_difference_triangle μ p
            (fun x => u (x,s)) (fun x => u (x,t)) (v j) (hv j))
        _ = _ := by
          rw [lintegral_const_mul' _ _ hK,
            lintegral_add_right' _ aemeasurable_const, lintegral_const,
            Measure.restrict_apply_univ]
    have hb := mul_le_mul_right htri (ENNReal.ofReal ((2*h)⁻¹))
    have heq : ENNReal.ofReal ((2*h)⁻¹) *
        (K * ((∫⁻ s in Ioo (t-h) (t+h),
          ∫⁻ x, ENNReal.ofReal (|u (x,s)-v j x| ^ p.val) ∂μ) +
            e j * volume (Ioo (t-h) (t+h)))) = K * (A j h + e j) := by
      dsimp [A]
      calc
        _ = K * (ENNReal.ofReal ((2*h)⁻¹) *
            (∫⁻ s in Ioo (t-h) (t+h),
              ∫⁻ x, ENNReal.ofReal (|u (x,s)-v j x| ^ p.val) ∂μ) +
                e j * (ENNReal.ofReal ((2*h)⁻¹) * volume (Ioo (t-h) (t+h)))) := by ring
        _ = _ := by rw [normalized_interval_measure t h hh', mul_one]
    rw [heq] at hb
    exact hb

private theorem ae_tendsto_normalized_time_lintegral
    (f : ℝ → ℝ≥0∞) (hf : AEMeasurable f volume) (hfin : (∫⁻ t, f t) ≠ ∞) :
    ∀ᵐ t ∂volume, Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
      ∫⁻ s in Ioo (t-h) (t+h), f s) (𝓝[>] 0) (𝓝 (f t)) := by
  filter_upwards [(IsUnifLocDoublingMeasure.vitaliFamily volume 0).ae_tendsto_lintegral_div
    hf hfin] with t ht
  have hballs := IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt volume
    (fun _ : ℝ => t) id tendsto_id (K := 0) (x := t) (by
      filter_upwards [] with h
      simp only [zero_mul, Metric.mem_closedBall, dist_self, le_refl])
  have hlim := ht.comp hballs
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  dsimp only [Function.comp_apply, id_eq]
  rw [Real.closedBall_eq_Icc, ← restrict_Ioo_eq_restrict_Icc,
    Real.volume_Icc, show t+h-(t-h) = 2*h by ring,
    ENNReal.ofReal_inv_of_pos (mul_pos (by norm_num) hh'), div_eq_mul_inv, mul_comm]

private theorem ae_tendsto_normalized_time_lintegral_on_open
    (I : Set ℝ) (hI : IsOpen I) (f : ℝ → ℝ≥0∞)
    (hf : AEMeasurable f (volume.restrict I)) (hfin : (∫⁻ t in I, f t) ≠ ∞) :
    ∀ᵐ t ∂volume.restrict I, Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
      ∫⁻ s in Ioo (t-h) (t+h), f s) (𝓝[>] 0) (𝓝 (f t)) := by
  have hi := ae_tendsto_normalized_time_lintegral (I.indicator f)
    ((aemeasurable_indicator_iff hI.measurableSet).mpr hf)
    (by rwa [lintegral_indicator hI.measurableSet])
  filter_upwards [ae_restrict_of_ae hi, ae_restrict_mem hI.measurableSet] with t ht hti
  rw [indicator_of_mem hti] at ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI t hti
  rw [Real.ball_eq_Ioo] at hball
  apply ht.congr'
  filter_upwards [(eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with h hh
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro s hs
  apply indicator_of_mem
  apply hball
  constructor <;> linarith [hs.1, hs.2]

private theorem ae_time_power_distance_averages {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (p : PParabolic.Exponent) (a b : ℝ)
    (u : X × ℝ → ℝ) (hu : MemLp u p.q (μ.prod (volume.restrict (Ioo a b))))
    (v : ℕ → Lp ℝ p.q μ) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ j : ℕ,
      Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
        ∫⁻ s in Ioo (t-h) (t+h), ∫⁻ x, ENNReal.ofReal (|u (x,s)-v j x| ^ p.val) ∂μ)
        (𝓝[>] 0) (𝓝 (∫⁻ x, ENNReal.ofReal (|u (x,t)-v j x| ^ p.val) ∂μ)) := by
  apply ae_all_iff.mpr
  intro j
  have hv : MemLp (fun y : X × ℝ => v j y.1) p.q
      (μ.prod (volume.restrict (Ioo a b))) := (Lp.memLp (v j)).comp_fst _
  have hd := hu.sub hv
  have hp0 : p.q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr p.pos
  have hptop : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  have hint : Integrable (fun y : X × ℝ => |u y-v j y.1| ^ p.val)
      (μ.prod (volume.restrict (Ioo a b))) := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply, PParabolic.Exponent.q_toReal] using
      hd.integrable_norm_rpow hp0 hptop
  have hm : AEMeasurable (fun y : X × ℝ => ENNReal.ofReal (|u y-v j y.1| ^ p.val))
      (μ.prod (volume.restrict (Ioo a b))) := hint.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hfin : (∫⁻ y : X × ℝ, ENNReal.ofReal (|u y-v j y.1| ^ p.val)
      ∂μ.prod (volume.restrict (Ioo a b))) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _ => Real.rpow_nonneg (abs_nonneg _) _))).mp hint.2
  apply ae_tendsto_normalized_time_lintegral_on_open (Ioo a b) isOpen_Ioo
    (fun t => ∫⁻ x, ENNReal.ofReal (|u (x,t)-v j x| ^ p.val) ∂μ)
    hm.lintegral_prod_left'
  rw [← MeasureTheory.lintegral_prod_symm _ hm]
  exact hfin.ne

private theorem extended_power_distance_eq_lp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p : PParabolic.Exponent) (f : X → ℝ) (hf : MemLp f p.q μ)
    (v : Lp ℝ p.q μ) :
    (∫⁻ x, ENNReal.ofReal (|f x-v x| ^ p.val) ∂μ) = ‖hf.toLp f-v‖ₑ ^ p.val := by
  have hp0 : p.q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr p.pos
  have hptop : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  calc
    _ = ∫⁻ x, ‖(hf.toLp f-v) x‖ₑ ^ p.val ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hf.coeFn_toLp, Lp.coeFn_sub (hf.toLp f) v] with x hx hsub
      rw [hsub, Pi.sub_apply, hx, Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) p.pos.le]
    _ = eLpNorm' (hf.toLp f-v) p.val μ ^ p.val :=
      lintegral_rpow_enorm_eq_rpow_eLpNorm' p.pos
    _ = _ := by rw [Lp.enorm_def, eLpNorm_eq_eLpNorm' hp0 hptop (Lp.aestronglyMeasurable (hf.toLp f - v)), PParabolic.Exponent.q_toReal]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.ae_strong_time_average_on_product {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (p : PParabolic.Exponent)
    [TopologicalSpace.SeparableSpace (Lp ℝ p.q μ)]
    (a b : ℝ) (u : X × ℝ → ℝ)
    (hu : MemLp u p.q (μ.prod (volume.restrict (Ioo a b)))) :
    ∀ᵐ t ∂volume.restrict (Ioo a b),
      MemLp (fun x => u (x,t)) p.q μ ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
        ∫⁻ s in Ioo (t-h) (t+h), ∫⁻ x, ENNReal.ofReal (|u (x,s)-u (x,t)| ^ p.val) ∂μ)
        (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨v, hv⟩ := TopologicalSpace.exists_dense_seq (Lp ℝ p.q μ)
  have hp0 : p.q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr p.pos
  have hptop : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  have hint := hu.integrable_norm_rpow hp0 hptop
  have hsec : ∀ᵐ t ∂volume.restrict (Ioo a b), MemLp (fun x => u (x,t)) p.q μ := by
    filter_upwards [hu.aestronglyMeasurable.prodMk_right, hint.prod_left_ae] with t hsm ht
    exact (integrable_norm_rpow_iff hsm hp0 hptop).mp ht
  filter_upwards [hsec, Wiener.LocalEnergy.Hot.ae_time_power_distance_averages μ p a b u hu v] with t ht havg
  refine ⟨ht, ?_⟩
  obtain ⟨w, hw, hwt⟩ := mem_closure_iff_seq_limit.mp (hv (ht.toLp (fun x => u (x,t))))
  choose k hk using hw
  have hkv : Tendsto (fun j => v (k j)) atTop (𝓝 (ht.toLp (fun x => u (x,t)))) := by
    simpa only [hk] using hwt
  apply Wiener.LocalEnergy.Hot.strong_time_average_of_reference_approximations μ p u t
    (fun j => (v (k j) : X → ℝ))
  · intro j
    have hm := (ht.sub (Lp.memLp (v (k j)))).integrable_norm_rpow hp0 hptop
    simpa only [Real.norm_eq_abs, Pi.sub_apply, PParabolic.Exponent.q_toReal] using
      hm.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  · have hnorm : Tendsto (fun j => ‖ht.toLp (fun x => u (x,t))-v (k j)‖ₑ) atTop (𝓝 0) := by
      simpa only [sub_self, enorm_zero] using ((tendsto_const_nhds (x := ht.toLp (fun x => u (x,t)))).sub hkv).enorm
    have hrpow := hnorm.ennrpow_const p.val
    simp only [ENNReal.zero_rpow_of_pos p.pos] at hrpow
    simpa only [Wiener.LocalEnergy.Hot.extended_power_distance_eq_lp μ p _ ht] using hrpow
  · intro j
    exact havg (k j)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_ae_isLebesgueTime {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {a b : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo a b ⊆ U) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t := by
  let : Fact (p.q ≠ ∞) := ⟨ENNReal.ofReal_ne_top⟩
  apply Wiener.LocalEnergy.Hot.ae_isLebesgueTime_of_rational_radii
  intro q
  by_cases hq : 0 < (q : ℝ) ∧ (q : ℝ) < 8
  · have hbase : ∀ᵐ t ∂volume.restrict (Ioo a b),
        MemLp (fun x => u (x,t)) p.q (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 q)) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal ((2*h)⁻¹) *
          ∫⁻ s in Ioo (t-h) (t+h), ∫⁻ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 q,
            ENNReal.ofReal (|u (x,s)-u (x,t)| ^ p.val)) (𝓝[>] 0) (𝓝 0) := by
      apply Wiener.LocalEnergy.Hot.ae_on_interval_of_local_ae
      intro t ht
      obtain ⟨ε, hε, he⟩ := Wiener.LocalEnergy.Hot.raw_local_product_memLp p hu hroom ht hq.2
      refine ⟨ε, hε, ?_⟩
      have hprod : MemLp u p.q ((volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 q)).prod
          (volume.restrict (Ioo (t-ε) (t+ε)))) := by
        simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using he
      exact PParabolic.Regularity.Internal.LocalEnergy.Hot.ae_strong_time_average_on_product (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 q)) p
        (t-ε) (t+ε) u hprod
    filter_upwards [hbase, ae_restrict_mem measurableSet_Ioo] with t ht hti
    intro _ _
    exact ⟨ht.1, Wiener.LocalEnergy.Hot.raw_local_product_memLp p hu hroom hti hq.2, ht.2⟩
  · exact ae_of_all _ (fun _ hq0 hq8 => (hq ⟨hq0,hq8⟩).elim)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.nullMeasurable_slice_mass_fubini {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y)
    [SigmaFinite μ] [SigmaFinite ν] (S : Set (X × Y))
    (hS : NullMeasurableSet S (μ.prod ν)) :
    AEMeasurable (fun t => μ {x | (x,t) ∈ S}) ν ∧
      (μ.prod ν) S = ∫⁻ t, μ {x | (x,t) ∈ S} ∂ν := by
  let M := toMeasurable (μ.prod ν) S
  have hM : MeasurableSet M := measurableSet_toMeasurable _ _
  have hsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, ((x,t) ∈ M) ↔ ((x,t) ∈ S) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hS.toMeasurable_ae_eq)
  have heq : (fun t => μ {x | (x,t) ∈ M}) =ᵐ[ν] fun t => μ {x | (x,t) ∈ S} := by
    filter_upwards [hsec] with t ht
    exact measure_congr ht
  refine ⟨(measurable_measure_prodMk_right hM).aemeasurable.congr heq, ?_⟩
  calc
    _ = (μ.prod ν) M := (measure_congr hS.toMeasurable_ae_eq).symm
    _ = ∫⁻ t, μ {x | (x,t) ∈ M} ∂ν := Measure.prod_apply_symm hM
    _ = _ := lintegral_congr_ae heq

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.finite_slice_mass_real_fubini {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (S : Set (X × ℝ))
    (hS : NullMeasurableSet S (μ.prod volume))
    (B : Set X) (hB : μ B ≠ ∞) (hsub : S ⊆ B ×ˢ univ)
    (I : Set ℝ) (hI : MeasurableSet I) (hIfin : volume I ≠ ∞) :
    AEStronglyMeasurable (fun t => (μ {x | (x,t) ∈ S}).toReal) volume ∧
      IntegrableOn (fun t => (μ {x | (x,t) ∈ S}).toReal) I ∧
      (∫ t in I, (μ {x | (x,t) ∈ S}).toReal) =
        ((μ.prod volume) (S ∩ (univ ×ˢ I))).toReal := by
  have hbound (t : ℝ) : μ {x | (x,t) ∈ S} ≤ μ B :=
    measure_mono (fun x hx => (hsub hx).1)
  have htop (t : ℝ) : μ {x | (x,t) ∈ S} ≠ ∞ := ne_top_of_le_ne_top hB (hbound t)
  have hm := (PParabolic.Regularity.Internal.LocalEnergy.Hot.nullMeasurable_slice_mass_fubini μ volume S hS).1
  have hsm := hm.ennreal_toReal.aestronglyMeasurable
  refine ⟨hsm, ?_, ?_⟩
  · let : IsFiniteMeasure (volume.restrict I) := isFiniteMeasure_restrict.mpr hIfin
    apply (integrable_const ((μ B).toReal)).mono' hsm.restrict
    exact ae_of_all _ (fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono hB (hbound t))
  · have hS' : NullMeasurableSet S (μ.prod (volume.restrict I)) :=
      hS.mono (Measure.prod_mono le_rfl Measure.restrict_le_self)
    rw [integral_toReal hm.restrict (ae_of_all _ (fun t => (htop t).lt_top)),
      ← (PParabolic.Regularity.Internal.LocalEnergy.Hot.nullMeasurable_slice_mass_fubini μ (volume.restrict I) S hS').2]
    have hmeasure : μ.prod (volume.restrict I) = (μ.prod volume).restrict (univ ×ˢ I) := by
      simpa only [Measure.restrict_univ] using Measure.prod_restrict (μ := μ) (ν := volume) univ I
    rw [hmeasure, Measure.restrict_apply₀' (MeasurableSet.univ.prod hI).nullMeasurableSet]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall {n : ℕ} (x : PParabolic.Space n) (r : ℝ) :
    IsOpen (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r) := by
  have hc : Continuous (fun y : PParabolic.Space n => PParabolic.spatialLength (y-x)) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply, Function.comp_apply, Pi.sub_apply, id_eq] using
      ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
  exact isOpen_Iio.preimage hc

private theorem spatialBall_subset_three {n : ℕ} {x : PParabolic.Space n} {r : ℝ}
    (hx : x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2) (hr : r ≤ 1) : PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r ⊆ PParabolic.euclideanBall 3 := by
  intro z hz
  have htri : PParabolic.spatialLength z ≤ PParabolic.spatialLength (z-x)+PParabolic.spatialLength x := by
    have hh := norm_add_le ((PParabolic.HilbertVec.ofVecL n) (z-x)) ((PParabolic.HilbertVec.ofVecL n) x)
    rw [← map_add, sub_add_cancel] at hh
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using hh
  have hx' : PParabolic.spatialLength x < 2 := by simpa only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall, sub_zero, mem_ofPred_eq] using hx
  have hz' : PParabolic.spatialLength (z-x) < r := hz
  change PParabolic.spatialLength z < 3
  linarith only [htri, hx', hz', hr]

private theorem hot_fubini_slices {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (N δ t0 T0 F : ℝ) (hN : 0 < N) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hT : 0 < T0) (hF : 0 ≤ F)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ Ioo t0 (t0+T0+F) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hnonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z)
    (J : ℕ) (x : Fin J → PParabolic.Space n) (r s : Fin J → ℝ)
    (hx : ∀ j, x j ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2) (hr : ∀ j, 0 < r j ∧ r j ≤ 1)
    (hdensity : ∀ j,
      ENNReal.ofReal δ * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) <
      volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) :
    ∀ j,
      let I := Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)
      let m := fun t : ℝ => if t ∈ Ioo t0 (t0+T0) then
        (volume {y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) | N < u (y,t)}).toReal else 0
      AEStronglyMeasurable m volume ∧ IntegrableOn m I ∧
      δ * (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j))).toReal * (volume I).toReal < ∫ t in I, m t ∧
      0 < volume {t ∈ I ∩ Ioo t0 (t0+T0) |
        PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t ∧ δ * (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j))).toReal < m t} ∧
      ∃ τ ∈ I ∩ Ioo t0 (t0+T0), PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ ∧
        ENNReal.ofReal δ * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)) <
          volume {y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) | N < u (y,τ)} := by
  have _ := hp
  have _ := hN
  have _ := hδ1
  have _ := hT
  have _ := hnonneg
  have _ := hU
  intro j
  let B := PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)
  let Q := Ioo t0 (t0+T0)
  let I := Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)
  let S := (B ×ˢ Q) ∩ {z | N < u z}
  let m := fun t : ℝ => if t ∈ Q then (volume {y ∈ B | N < u (y,t)}).toReal else 0
  have hBo : IsOpen B := PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall _ _
  have hBthree : B ⊆ PParabolic.euclideanBall 3 := spatialBall_subset_three (hx j) (hr j).2
  have hBfin : volume B ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono hBthree) (PParabolic.Analysis.isBounded_euclideanBall (n := n) 3).measure_lt_top).ne
  have hSU : S ⊆ U := by
    intro z hz
    apply hroom
    refine ⟨?_, ⟨hz.1.2.1, ?_⟩⟩
    · rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
      exact lt_trans (show PParabolic.spatialLength z.1 < 3 from hBthree hz.1.1) (by norm_num)
    · linarith only [hz.1.2.2, hF]
  have hlevel : NullMeasurableSet {z | N < u z} (volume.restrict U) :=
    nullMeasurableSet_lt aemeasurable_const hu.1.1.aemeasurable
  have hS : NullMeasurableSet S volume := by
    apply (nullMeasurableSet_restrict_of_subset hSU).mp
    exact (hBo.measurableSet.prod measurableSet_Ioo).nullMeasurableSet.inter hlevel
  have hSprod : NullMeasurableSet S ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)) := by
    simpa only [← Measure.volume_eq_prod] using hS
  have hmEq : m = fun t => (volume {y | (y,t) ∈ S}).toReal := by
    funext t
    by_cases ht : t ∈ Q
    · simp only [m, S, mem_inter_iff, mem_prod, mem_ofPred_eq, ht, and_true, if_true]
    · simp only [m, S, mem_inter_iff, mem_prod, mem_ofPred_eq, ht, and_false,
        false_and, ofPred_false, measure_empty, ENNReal.toReal_zero, if_false]
  have hIfin : volume I ≠ ∞ := (Metric.isBounded_Ioo _ _).measure_lt_top.ne
  have hprodBI : volume (B ×ˢ I) = volume B * volume I := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
  obtain ⟨hmsm, hmInt, hmMass⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.finite_slice_mass_real_fubini volume S hSprod B hBfin
    (fun z hz => ⟨hz.1.1, mem_univ _⟩) I measurableSet_Ioo hIfin
  rw [← hmEq] at hmsm hmInt hmMass
  have hMassfin : volume (S ∩ (univ ×ˢ I)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (measure_mono (show S ∩ (univ ×ˢ I) ⊆ B ×ˢ I from
      fun _ hz => ⟨hz.1.1.1, hz.2.2⟩))
    rw [hprodBI]
    exact ENNReal.mul_ne_top hBfin hIfin
  have hdens : ENNReal.ofReal δ * volume (B ×ˢ I) < volume (S ∩ (univ ×ˢ I)) :=
    (hdensity j).trans_le (measure_mono (by
      intro z hz
      exact ⟨⟨⟨hz.1.1.1, hz.1.2.2⟩, hz.2⟩, mem_univ _, hz.1.1.2⟩))
  have havg : δ * (volume B).toReal * (volume I).toReal < ∫ t in I, m t := by
    rw [hmMass, ← Measure.volume_eq_prod]
    have hd := (ENNReal.toReal_lt_toReal
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [hprodBI]; exact ENNReal.mul_ne_top hBfin hIfin))
      hMassfin).mpr hdens
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le, hprodBI, mul_assoc] using hd
  have hLeb := PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_ae_isLebesgueTime p hu.1 hroom
  have hLebQ : ∀ᵐ t ∂volume.restrict Q, PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t :=
    ae_restrict_of_ae_restrict_of_subset (by intro t ht; exact ⟨ht.1, by linarith only [ht.2, hF]⟩) hLeb
  have hgood : ∀ᵐ t ∂volume.restrict I, t ∈ Q → PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u t :=
    ae_restrict_of_ae (ae_imp_of_ae_restrict hLebQ)
  have hpos := PParabolic.Regularity.Internal.LocalEnergy.Hot.positive_measure_good_strict_density measurableSet_Ioo hIfin m
    (δ*(volume B).toReal) (mul_nonneg hδ.le ENNReal.toReal_nonneg)
    (PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u) hmInt (fun t ht => if_neg ht) hgood havg
  obtain ⟨τ, hτ⟩ := nonempty_of_measure_ne_zero hpos.ne'
  refine ⟨hmsm, hmInt, havg, hpos, τ, hτ.1, hτ.2.1, ?_⟩
  have hsfin : volume {y ∈ B | N < u (y,τ)} ≠ ∞ :=
    ne_top_of_le_ne_top hBfin (measure_mono (fun _ hy => hy.1))
  apply (ENNReal.toReal_lt_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin) hsfin).mp
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le, m, if_pos hτ.1.2] using hτ.2.2

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.hot_output_boxes {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    (N ϱ δ A B Cx γ t0 T0 : ℝ) (hN : 0 < N)
    (hϱ : 0 < ϱ) (hϱ1 : ϱ ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hA : 0 ≤ A) (hAB : A < B) (hCx : 1 ≤ Cx) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hT : 0 < T0)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (hroom : PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) 8 ×ˢ
      Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hnonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z)
    (hexpand : ∀ (x : PParabolic.Space n) (r τ : ℝ), x ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 →
      0 < r → r ≤ ϱ → PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (Cx*r) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8 →
      PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u τ →
      ENNReal.ofReal δ * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r) < volume {y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x r | N < u (y,τ)} →
      Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val)) ⊆
        Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) →
      ∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x (3*r) ×ˢ
        Ioo (τ+A*(N^(2-p.val)*r^p.val)) (τ+B*(N^(2-p.val)*r^p.val))), γ*N < u z)
    (J : ℕ) (x : Fin J → PParabolic.Space n) (r s : Fin J → ℝ)
    (hx : ∀ j, x j ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2) (hr : ∀ j, 0 < r j ∧ r j ≤ ϱ)
    (hsp : ∀ j, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (Cx*r j) ⊆ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 8)
    (hdensity : ∀ j,
      ENNReal.ofReal δ * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) <
      volume ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) ×ˢ
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val)) ∩
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0)) ∩ {z | N < u z})) :
    ∃ τ : Fin J → ℝ,
      (∀ j, τ j ∈
        Ioo (s j-N^(2-p.val)*(r j)^p.val) (s j+N^(2-p.val)*(r j)^p.val) ∩
          Ioo t0 (t0+T0) ∧ PParabolic.Regularity.Internal.LocalEnergy.Hot.IsLebesgueTime p u (τ j) ∧
        ENNReal.ofReal δ * volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j)) <
          volume {y ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (r j) | N < u (y,τ j)}) ∧
    ∀ j,
      let I := Ioo (τ j+A*(N^(2-p.val)*(r j)^p.val)) (τ j+B*(N^(2-p.val)*(r j)^p.val))
      I ⊆ Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (3*r j) ×ˢ I), γ*N < u z) ∧
      volume (((PParabolic.Regularity.LocalEnergy.Hot.spatialBall (x j) (3*r j) ∩ PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2) ×ˢ I) \
        ((PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 2 ×ˢ Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val))) ∩ {z | γ*N < u z})) = 0 := by
  have _ := hϱ
  have _ := hCx
  have _ := hγ
  have _ := hγ1
  have hB : 0 < B := lt_of_le_of_lt hA hAB
  have hNpow : 0 < N^(2-p.val) := Real.rpow_pos_of_pos hN _
  have hF : 0 ≤ B*(N^(2-p.val)*ϱ^p.val) :=
    mul_nonneg hB.le (mul_nonneg hNpow.le (Real.rpow_nonneg hϱ.le _))
  have hslices := Wiener.LocalEnergy.Hot.hot_fubini_slices p hp N δ t0 T0 (B*(N^(2-p.val)*ϱ^p.val))
    hN hδ hδ1 hT hF U hU hroom u G hu hnonneg J x r s hx
    (fun j => ⟨(hr j).1, (hr j).2.trans hϱ1⟩) hdensity
  choose τ hτ hLeb hden using fun j => (hslices j).2.2.2.2
  refine ⟨τ, fun j => ⟨hτ j, hLeb j, hden j⟩, ?_⟩
  intro j
  let I := Ioo (τ j+A*(N^(2-p.val)*(r j)^p.val)) (τ j+B*(N^(2-p.val)*(r j)^p.val))
  have hq0 : 0 ≤ N^(2-p.val)*(r j)^p.val := mul_nonneg hNpow.le (Real.rpow_nonneg (hr j).1.le _)
  have hqle : N^(2-p.val)*(r j)^p.val ≤ N^(2-p.val)*ϱ^p.val :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hr j).1.le (hr j).2 p.pos.le) hNpow.le
  have hsub : I ⊆ Ioo t0 (t0+T0+B*(N^(2-p.val)*ϱ^p.val)) := by
    intro t ht
    constructor
    · have ha := mul_nonneg hA hq0
      linarith only [(hτ j).2.1, ht.1, ha]
    · have hb := mul_le_mul_of_nonneg_left hqle hB.le
      linarith only [(hτ j).2.2, ht.2, hb]
  have horder := hexpand (x j) (r j) (τ j) (hx j) (hr j).1 (hr j).2 (hsp j)
    (hLeb j) (hden j) hsub
  refine ⟨hsub, horder, ?_⟩
  rw [measure_eq_zero_iff_ae_notMem]
  have hevent := (ae_restrict_iff' ((PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall (x j) (3*r j)).measurableSet.prod
    measurableSet_Ioo)).mp horder
  filter_upwards [hevent] with z hz
  intro hbad
  apply hbad.2
  exact ⟨⟨hbad.1.1.2, hsub hbad.1.2⟩, hz ⟨hbad.1.1.1, hbad.1.2⟩⟩

end Wiener.LocalEnergy.Hot
