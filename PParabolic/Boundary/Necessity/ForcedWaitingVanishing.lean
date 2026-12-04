/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ForcedWaitingInduction
import PParabolic.Boundary.Necessity.LocalizedFirstHitInputs
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener LocalEnergy.Weak Evolution
open scoped BigOperators ENNReal Topology

/-- After the source has ended, the original solution satisfies the homogeneous equation. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.forced_waiting_source_free_window {n : ℕ} (p : PParabolic.Exponent)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (a b τ : ℝ) (he : PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ a b U f G)
    (hτa : τ ≤ a) (hfzero : ∀ x t, τ ≤ t → f (x,t) = 0) :
    PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ a b U (fun _ => 0) G := by
  intro φ
  have hzero : (∫ y, f y * φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a b) = 0 := by
    apply integral_eq_zero_of_ae
    unfold PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (MeasurableSet.prod (MeasurableSet.univ : MeasurableSet (Set.univ : Set (PParabolic.Space n))) measurableSet_Ioo)] with y hy
    have ht : τ ≤ y.2 := hτa.trans hy.2.1.le
    simp [hfzero y.1 y.2 ht]
  rw [he φ, hzero]
  simp

/-- Vanishing at negative times reaches the origin at time zero by continuity. -/
private theorem forced_waiting_zero_time_by_continuity {n : ℕ} (U : PParabolic.Space n × ℝ → ℝ)
    (hU : Continuous U) (hzero : ∀ t : ℝ, t < 0 → U (0,t) = 0) : U (0,0) = 0 := by
  let g : ℝ → ℝ := fun t => U (0,t)
  have hg : Continuous g := hU.comp (continuous_const.prodMk continuous_id)
  have hclosed : IsClosed {t : ℝ | g t = 0} := isClosed_eq hg continuous_const
  have hsub : Iio (0 : ℝ) ⊆ {t : ℝ | g t = 0} := by intro t ht; exact hzero t ht
  have hz : (0 : ℝ) ∈ closure (Iio (0 : ℝ)) := by
    rw [closure_Iio (0 : ℝ)]
    exact (show (0 : ℝ) ≤ 0 from le_rfl)
  exact (hclosed.closure_subset_iff.mpr hsub) hz

/-- The growth norm bounds the literal mean on each positive-radius ball. -/
private theorem forced_waiting_mean_from_norm {n : ℕ} (p B : ℝ) (hp : 2 < p)
    (U : PParabolic.Space n × ℝ → ℝ) (hU0 : ∀ z, 0 ≤ U z) (t R : ℝ) (hR : 0 < R)
    (hbound : R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall R, U (x,t) ≤ B) :
    let V := (volume (PParabolic.euclideanBall (n := n) 1)).toReal
    0 ≤ (volume (PParabolic.euclideanBall (n := n) R)).toReal⁻¹ * ∫ x in PParabolic.euclideanBall R, U (x,t) ∧
    (volume (PParabolic.euclideanBall (n := n) R)).toReal⁻¹ * ∫ x in PParabolic.euclideanBall R, U (x,t) ≤
      (B / V) * R ^ (p/(p-2)) := by
  let V := (volume (PParabolic.euclideanBall (n := n) 1)).toReal
  have hV : 0 < V := by
    apply ENNReal.toReal_pos
    · have hh : 0 < volume (PParabolic.euclideanBall (n := n) 1) :=
        (PParabolic.Analysis.isOpen_euclideanBall 1).measure_pos volume ⟨0,by simp [PParabolic.euclideanBall, PParabolic.spatialLength]⟩
      exact ne_of_gt hh
    · exact (PParabolic.Analysis.isBounded_euclideanBall (n := n) 1).measure_lt_top.ne
  have hvol := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal
    (0 : PParabolic.Space n) hR
  rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hvol
  have hmass : 0 ≤ ∫ x in PParabolic.euclideanBall R, U (x,t) := integral_nonneg (fun x => hU0 (x,t))
  have hweight : 0 < R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) := Real.rpow_pos_of_pos hR _
  have hm : (∫ x in PParabolic.euclideanBall R, U (x,t)) ≤ B * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p := by
    have hh := mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg hR.le (PParabolic.Capacity.Internal.Necessity.growthNu n p))
    have he : R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p = 1 := by
      rw [← Real.rpow_add hR]
      simp
    have hh' : ((R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p) *
        (∫ x in PParabolic.euclideanBall R, U (x,t))) ≤ B * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p := by
      calc
        _ = (R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * (∫ x in PParabolic.euclideanBall R, U (x,t))) * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p := by ring
        _ ≤ _ := hh
    simpa only [he, one_mul] using hh'
  have hpow : R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p / R ^ n = R ^ (p / (p-2)) := by
    rw [← Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg hR.le, ← Real.rpow_add hR]
    congr 1
    rw [(PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p hp).1]
    ring
  constructor
  · exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) hmass
  · rw [hvol]
    have hrpow : 0 < R ^ n := pow_pos hR _
    have hV' : 0 < R ^ n * V := mul_pos hrpow hV
    have hh := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hV'.le)
    calc
      _ ≤ (R ^ n * V)⁻¹ * (B * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p) := hh
      _ = (B / V) * (R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p / R ^ n) := by field_simp
      _ = _ := by rw [hpow]

/-- The displayed mean tends to zero from positive radii under the growth bound. -/
private theorem forced_waiting_mean_limit {n : ℕ} (p B : ℝ) (hp : 2 < p)
    (U : PParabolic.Space n × ℝ → ℝ) (hU0 : ∀ z, 0 ≤ U z) (t : ℝ)
    (hbound : ∀ R : ℝ, 0 < R →
      R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p) * ∫ x in PParabolic.euclideanBall R, U (x,t) ≤ B) :
    Tendsto (fun R : ℝ => (volume (PParabolic.euclideanBall (n := n) R)).toReal⁻¹ *
      ∫ x in PParabolic.euclideanBall R, U (x,t)) (𝓝[>] 0) (𝓝 0) := by
  let γ := p / (p-2)
  let V := (volume (PParabolic.euclideanBall (n := n) 1)).toReal
  have hγ : 0 < γ := by dsimp [γ]; exact div_pos (by linarith) (sub_pos.mpr hp)
  have hg : Tendsto (fun R : ℝ => (B/V) * R ^ γ) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun R : ℝ => R ^ γ) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ γ)) :=
      ((Real.continuous_rpow_const hγ.le).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hz : (0 : ℝ) ^ γ = 0 := Real.zero_rpow hγ.ne'
    simpa only [hz, mul_zero] using hh.const_mul (B/V)
  apply squeeze_zero' _ _ hg
  · filter_upwards [self_mem_nhdsWithin] with R hR
    exact (forced_waiting_mean_from_norm p B hp U hU0 t R hR (hbound R hR)).1
  · filter_upwards [self_mem_nhdsWithin] with R hR
    exact (forced_waiting_mean_from_norm p B hp U hU0 t R hR (hbound R hR)).2

/-- A continuous nonnegative slice whose ball means tend to zero vanishes at the center. -/
private theorem forced_waiting_center_from_mean {n : ℕ} (U : PParabolic.Space n × ℝ → ℝ)
    (hU : Continuous U) (hU0 : ∀ z, 0 ≤ U z) (t : ℝ)
    (hlim : Tendsto (fun R : ℝ => (volume (PParabolic.euclideanBall (n := n) R)).toReal⁻¹ *
      ∫ x in PParabolic.euclideanBall R, U (x,t)) (𝓝[>] 0) (𝓝 0)) : U (0,t) = 0 := by
  by_contra hne
  have hv : 0 < U (0,t) := lt_of_le_of_ne (hU0 (0,t)) (Ne.symm hne)
  let g : PParabolic.HilbertVec n → ℝ := fun x => U (PParabolic.HilbertVec.toVec x,t)
  have hg : Continuous g := hU.comp ((PParabolic.HilbertVec.continuousLinearEquivVec n).continuous.prodMk continuous_const)
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp hg.continuousAt (U (0,t)/2) (by linarith)
  have hsmall := hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < U (0,t)/2 by linarith))
  have hRnear : ∀ᶠ R : ℝ in 𝓝[>] 0, R < δ := eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hδ)
  have hRpos : ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R := self_mem_nhdsWithin
  obtain ⟨R,hRpos,hRnear,hsmallR⟩ := (hRpos.and (hRnear.and hsmall)).exists
  have hR0 : 0 < R := hRpos
  have hvp : 0 < (volume (PParabolic.euclideanBall (n := n) R)).toReal := by
    apply ENNReal.toReal_pos
    · have hh : 0 < volume (PParabolic.euclideanBall (n := n) R) :=
        (PParabolic.Analysis.isOpen_euclideanBall R).measure_pos volume ⟨0,by simpa [PParabolic.euclideanBall, PParabolic.spatialLength] using hR0⟩
      exact ne_of_gt hh
    · exact (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top.ne
  have hc : ∀ x ∈ PParabolic.euclideanBall R, U (0,t)/2 ≤ U (x,t) := by
    intro x hx
    have hx' : ‖PParabolic.HilbertVec.ofVec x‖ < δ := by
      have hs : PParabolic.spatialLength x < R := hx
      rw [PParabolic.Analysis.spatialLength_eq_norm] at hs
      linarith
    have hd : dist (PParabolic.HilbertVec.ofVec x) 0 < δ := by simpa only [dist_zero_right] using hx'
    have hh := hclose hd
    have hz : PParabolic.HilbertVec.toVec (0 : PParabolic.HilbertVec n) = 0 := by
      change (PParabolic.HilbertVec.continuousLinearEquivVec n) 0 = 0
      exact map_zero _
    have hh' : |U (x,t) - U (0,t)| < U (0,t)/2 := by
      simpa only [g, PParabolic.HilbertVec.toVec_ofVec, hz, Real.dist_eq] using hh
    linarith [abs_lt.mp hh']
  have hint : IntegrableOn (fun x : PParabolic.Space n => U (x,t)) (PParabolic.euclideanBall R) volume := by
    have hcont : Continuous (fun x : PParabolic.Space n => U (x,t)) := hU.comp (continuous_id.prodMk continuous_const)
    exact (hcont.continuousOn.integrableOn_compact (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).isCompact_closure).mono_set subset_closure
  have hcint : IntegrableOn (fun _ : PParabolic.Space n => U (0,t)/2) (PParabolic.euclideanBall R) volume :=
    integrableOn_const (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top.ne
  have hcae : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall R), U (0,t)/2 ≤ U (x,t) := by
    filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx
    exact hc x hx
  have hi := integral_mono_ae hcint hint hcae
  have hmean : U (0,t)/2 ≤ (volume (PParabolic.euclideanBall (n := n) R)).toReal⁻¹ *
      ∫ x in PParabolic.euclideanBall R, U (x,t) := by
    have hh := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hvp.le)
    simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at hh
    have he : (volume (PParabolic.euclideanBall (n := n) R)).toReal⁻¹ *
        ((volume (PParabolic.euclideanBall (n := n) R)).toReal * (U (0,t)/2)) = U (0,t)/2 := by field_simp
    linarith
  linarith

/-- The source waiting estimate implies the displayed mean limit and vanishing. -/
private theorem forced_waiting_vanishing_paragraph {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ (Q D ε₀ : ℝ), 0 < Q ∧ 0 < D ∧ 0 < ε₀ ∧
      D * (volume (PParabolic.euclideanBall (n := n) 1)).toReal = Q ∧
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    (∀ a b : ℝ, a < b → PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ a b U G) →
    (∀ a b : ℝ, a < b → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ a b U f G) →
    (∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a b)) →
    (∃ H : Set (PParabolic.Space n × ℝ), IsCompact H ∧ ∀ z, z ∉ H → f z = 0) →
    (∀ z, 0 ≤ f z) → Continuous U → (∃ M : ℝ, ∀ z, |U z| ≤ M) →
    (∀ z, 0 ≤ U z) →
    (∀ (R : ℝ), 0 < R → ∀ k : ℤ,
      (∫ y, f y ∂((volume.restrict (PParabolic.euclideanBall R)).prod
        (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k))))) ≤
        ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val)) →
    (∃ τ : ℝ, ∀ (x : PParabolic.Space n) (t : ℝ), t < τ → U (x,t) = 0) →
    (∀ t : ℝ, t < 0 →
      (∀ R : ℝ, 0 < R → R ^ (PParabolic.Capacity.Internal.Necessity.growthNu n p.val - (n : ℝ)) = R ^ (p.val/(p.val-2))) ∧
      (∀ R : ℝ, 0 < R →
        (volume (PParabolic.euclideanBall (n := n) R)).toReal⁻¹ * ∫ x in PParabolic.euclideanBall R, U (x,t) ≤
          D * ε * (-t) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) * R ^ (p.val/(p.val-2))) ∧
      Tendsto (fun R : ℝ => (volume (PParabolic.euclideanBall (n := n) R)).toReal⁻¹ *
        ∫ x in PParabolic.euclideanBall R, U (x,t)) (𝓝[>] 0) (𝓝 0) ∧ U (0,t) = 0) ∧
    (∀ τ : ℝ, τ < 0 → (∀ x t, τ ≤ t → f (x,t) = 0) →
      ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ a b U G ∧
        PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ a b U (fun _ => 0) G ∧ U (0,0) = 0) := by
  obtain ⟨Q,ε₀,hQ,hε₀,hgrowth⟩ := PParabolic.Boundary.Internal.Necessity.forced_waiting_all_negative_times hn p hp
  let V := (volume (PParabolic.euclideanBall (n := n) 1)).toReal
  have hV : 0 < V := by
    apply ENNReal.toReal_pos
    · have hh : 0 < volume (PParabolic.euclideanBall (n := n) 1) :=
        (PParabolic.Analysis.isOpen_euclideanBall 1).measure_pos volume ⟨0,by simp [PParabolic.euclideanBall, PParabolic.spatialLength]⟩
      exact ne_of_gt hh
    · exact (PParabolic.Analysis.isBounded_euclideanBall (n := n) 1).measure_lt_top.ne
  let D := Q / V
  have hD : 0 < D := div_pos hQ hV
  have hDQ : D * V = Q := by dsimp [D]; field_simp
  refine ⟨Q,D,ε₀,hQ,hD,hε₀,hDQ,?_⟩
  intro ε hε hεle U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource hzero
  have hg := hgrowth ε hε hεle U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource hzero
  have hslice (t : ℝ) (ht : t < 0) :
      ∀ R : ℝ, 0 < R → R ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall R, U (x,t) ≤
        Q * ε * (-t) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val) := by
    intro R hR
    have hh := hg t ht
    exact (le_csSup hh.1 ⟨⟨R,hR⟩,rfl⟩).trans hh.2
  have hpoint (t : ℝ) (ht : t < 0) : U (0,t) = 0 :=
    forced_waiting_center_from_mean U hcont hU0 t (forced_waiting_mean_limit p.val _ hp U hU0 t (hslice t ht))
  refine ⟨?_, ?_⟩
  · intro t ht
    refine ⟨?_, ?_, forced_waiting_mean_limit p.val _ hp U hU0 t (hslice t ht),hpoint t ht⟩
    · intro R _hR
      have he : PParabolic.Capacity.Internal.Necessity.growthNu n p.val - (n : ℝ) = p.val/(p.val-2) := by
        rw [(PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p.val hp).1]
        ring
      rw [he]
    · intro R hR
      have hh := (forced_waiting_mean_from_norm p.val (Q * ε * (-t) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val)) hp
        U hU0 t R hR (hslice t ht R hR)).2
      simpa only [D, V, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hh
  · intro τ hτ hzero'
    let a := τ / 2
    let b : ℝ := 1
    have ha : a < 0 := by dsimp [a]; linarith
    have hb : 0 < b := by dsimp [b]; norm_num
    have hab : a < b := ha.trans hb
    have hτa : τ ≤ a := by dsimp [a]; linarith
    exact ⟨a,b,ha,hb,hlocal a b hab,
      PParabolic.Boundary.Internal.Necessity.forced_waiting_source_free_window p U f G a b τ (heq a b hab) hτa hzero',
      forced_waiting_zero_time_by_continuity U hcont hpoint⟩

/-- Source-level vanishing-at-the-origin lemma for the original forced solution. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.forced_waiting_source_lemma {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ (Q ε₀ : ℝ), 0 < Q ∧ 0 < ε₀ ∧
    ∀ (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    (∀ a b : ℝ, a < b → PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ a b U G) →
    (∀ a b : ℝ, a < b → PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ a b U f G) →
    (∀ a b : ℝ, MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) a b)) →
    (∃ H : Set (PParabolic.Space n × ℝ), IsCompact H ∧ ∀ z, z ∉ H → f z = 0) →
    (∀ z, 0 ≤ f z) → Continuous U → (∃ M : ℝ, ∀ z, |U z| ≤ M) →
    (∀ z, 0 ≤ U z) →
    (∀ (R : ℝ), 0 < R → ∀ k : ℤ,
      (∫ y, f y ∂((volume.restrict (PParabolic.euclideanBall R)).prod
        (volume.restrict (Icc (-4 * PParabolic.Capacity.Necessity.dyadicTime k) (-2 * PParabolic.Capacity.Necessity.dyadicTime k))))) ≤
        ε * R ^ PParabolic.Capacity.Internal.Necessity.growthNu n p.val * PParabolic.Capacity.Necessity.dyadicTime k ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val)) →
    (∃ τ : ℝ, ∀ (x : PParabolic.Space n) (t : ℝ), t < τ → U (x,t) = 0) →
    (∀ t : ℝ, t < 0 →
      let A := Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,t))
      BddAbove A ∧ sSup A ≤ Q * ε * (-t) ^ (-PParabolic.Capacity.Internal.Necessity.growthDelta p.val)) ∧
    (∀ t : ℝ, t < 0 → U (0,t) = 0) ∧
    (∀ τ : ℝ, τ < 0 → (∀ x t, τ ≤ t → f (x,t) = 0) → U (0,0) = 0) := by
  obtain ⟨Q,ε₁,hQ,hε₁,hgrowth⟩ := PParabolic.Boundary.Internal.Necessity.forced_waiting_all_negative_times hn p hp
  obtain ⟨Q',D,ε₂,hQ',hD,hε₂,hDQ,hvanish⟩ := Wiener.Necessity.forced_waiting_vanishing_paragraph hn p hp
  let ε₀ := min ε₁ ε₂
  have hε₀ : 0 < ε₀ := lt_min hε₁ hε₂
  refine ⟨Q,ε₀,hQ,hε₀,?_⟩
  intro ε hε hεle U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource hzero
  have hg := hgrowth ε hε (hεle.trans (min_le_left _ _)) U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource hzero
  have hv := hvanish ε hε (hεle.trans (min_le_right _ _)) U f G hlocal heq hf hcompact hf0 hcont hbound hU0 hsource hzero
  refine ⟨hg, ?_, ?_⟩
  · intro t ht
    exact (hv.1 t ht).2.2.2
  · intro τ hτ hτzero
    obtain ⟨a,b,ha,hb,hE,hEq,hvalue⟩ := hv.2 τ hτ hτzero
    exact hvalue

end Wiener.Necessity
