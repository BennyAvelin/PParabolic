/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.GeneralReference.Capacity.HeightComparison.ExistsParabolicCapacityHeightComparison.InteriorBoxContact
import PParabolic.GeneralReference.Continuation.ContinuationMeasureCharacterization.Proof
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageProperties.Proof
import PParabolic.Boundary.Regular.BarrierCharacterization
import PParabolic.Capacity.Infrastructure.Necessity.BoxContactOpenProductTest
import PParabolic.Capacity.Infrastructure.Necessity.BoxContactShrinkingTopCutoffs
import PParabolic.Supersolutions.Comparison.IntrinsicTransport
import PParabolic.GeneralReference.Continuation.BalayageOrder
import PParabolic.Capacity.RieszMeasure.RepresentativeIndependence
import PParabolic.Analysis.Geometry.ComparisonTopology
import PParabolic.Supersolutions.Comparison.TranslationRestriction
public import PParabolic.GeneralReference.ContinuationMeasure
public import PParabolic.GeneralReference.Balayage
public import PParabolic.GeneralReference.CompactObstacle

/-! Finite-box contact and top-slice mass estimates for the capacity comparison proof. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

private theorem box_measure_cutoff_lower {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (K : Set α) (hK : MeasurableSet K) (ζ : α → ℝ)
    (hζ0 : ∀ x, 0 ≤ ζ x) (hζK : ∀ x ∈ K, ζ x = 1) (hζi : Integrable ζ μ) :
    μ K ≤ ENNReal.ofReal (∫ x, ζ x ∂μ) := by
  have hlin := ofReal_integral_eq_lintegral_ofReal hζi (ae_of_all μ hζ0)
  rw [hlin]
  calc
    μ K = ∫⁻ x, K.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ := by
      rw [lintegral_indicator hK]
      simp
    _ ≤ ∫⁻ x, ENNReal.ofReal (ζ x) ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ K
      · simp [hx, hζK x hx]
      · simp [hx]

private theorem box_measure_bound_from_cutoffs {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (K : Set α) (hK : MeasurableSet K) (B : ℝ)
    (ζ : ℕ → α → ℝ) (timeTerm flux : ℕ → ℝ)
    (hζ0 : ∀ (k : ℕ) (x : α), 0 ≤ ζ k x)
    (hζK : ∀ (k : ℕ) (x : α), x ∈ K → ζ k x = 1)
    (hζi : ∀ k, Integrable (ζ k) μ)
    (hidentity : ∀ k, (∫ x, ζ k x ∂μ) = -timeTerm k + flux k)
    (htime : ∀ k, |timeTerm k| ≤ B)
    (hflux : Tendsto flux atTop (𝓝 0)) :
    μ K ≤ ENNReal.ofReal B := by
  have hbound (k : ℕ) : μ K ≤ ENNReal.ofReal (∫ x, ζ k x ∂μ) :=
    box_measure_cutoff_lower μ K hK (ζ k) (hζ0 k) (hζK k) (hζi k)
  have hfinite : μ K ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound 0)
  have hreal (k : ℕ) : (μ K).toReal ≤ B + |flux k| := by
    have hnonneg : 0 ≤ ∫ x, ζ k x ∂μ := integral_nonneg (hζ0 k)
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound k)
    rw [ENNReal.toReal_ofReal hnonneg] at hm
    rw [hidentity k] at hm
    have ht := (abs_le.mp (htime k)).1
    have hf := le_abs_self (flux k)
    linarith
  have hlim : Tendsto (fun k => B + |flux k|) atTop (𝓝 B) := by
    simpa using tendsto_const_nhds.add hflux.abs
  have hrealB : (μ K).toReal ≤ B :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hreal)
  calc
    μ K = ENNReal.ofReal ((μ K).toReal) := (ENNReal.ofReal_toReal hfinite).symm
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hrealB

private theorem box_dominated_shrinking_time_factor
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (time : α → ℝ) (T : ℝ) (F : α → ℝ) (hF : Integrable F μ)
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (θ : ℕ → ℝ → ℝ)
    (hθmeas : ∀ k, AEStronglyMeasurable (fun x => θ k (time x)) μ)
    (hθbound : ∀ k t, ‖θ k t‖ ≤ 1)
    (hθzero : ∀ k t, 2 * δ k ≤ |t-T| → θ k t = 0)
    (hslice : μ {x | time x = T} = 0) :
    Tendsto (fun k => ∫ x, θ k (time x) * F x ∂μ) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k => ∫ x, θ k (time x) * F x ∂μ) atTop
      (𝓝 (∫ x, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
      (fun k => (hθmeas k).mul hF.1) hF.norm
    · intro k
      exact Eventually.of_forall fun x => by
        change ‖θ k (time x) * F x‖ ≤ ‖F x‖
        rw [norm_mul]
        calc
          ‖θ k (time x)‖ * ‖F x‖ ≤ 1 * ‖F x‖ :=
            mul_le_mul_of_nonneg_right (hθbound k (time x)) (norm_nonneg _)
          _ = ‖F x‖ := one_mul _
    · filter_upwards [(measure_eq_zero_iff_ae_notMem).mp hslice] with x hx
      have htne : time x ≠ T := by
        intro heq
        apply hx
        simp [heq]
      have hdist : 0 < |time x-T| := abs_pos.mpr (sub_ne_zero.mpr htne)
      have hsmall : ∀ᶠ k in atTop, δ k < |time x-T|/2 :=
        hδ.eventually_lt_const (half_pos hdist)
      exact tendsto_const_nhds.congr' (hsmall.mono fun k hk => by
        have h2δ : 2 * δ k ≤ |time x-T| := by linarith
        have hzero := hθzero k (time x) h2δ
        simp [hzero])
  simpa only [integral_zero] using hlim

private theorem box_cutoff_derivative_l1_bound
    (T h C : ℝ) (hh : 0 < h) (θ : ℝ → ℝ)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo (T-2*h) (T+2*h))
    (hderiv : ∀ t, |deriv θ t| ≤ C/h) :
    (∫ t, |deriv θ t|) ≤ 4*C := by
  have hi : Integrable (fun t => |deriv θ t|) :=
    ((hθ.continuous_deriv (by norm_num)).integrable_of_hasCompactSupport hcθ.deriv).abs
  have hzero (t : ℝ) (ht : t ∉ Ioo (T-2*h) (T+2*h)) : |deriv θ t| = 0 := by
    have ht' : t ∉ tsupport θ := fun hs => ht (hsθ hs)
    have hd : deriv θ t = 0 := by
      rw [← fderiv_apply_one_eq_deriv, fderiv_of_notMem_tsupport ℝ ht', zero_apply]
    simp [hd]
  have hconst : IntegrableOn (fun _ : ℝ => C/h) (Ioo (T-2*h) (T+2*h)) :=
    integrableOn_const (measure_Ioo_lt_top.ne)
  have hbound := integral_mono_ae hi.restrict hconst (ae_of_all _ hderiv)
  have heval : (∫ _t in Ioo (T-2*h) (T+2*h), C/h) = 4*C := by
    simp only [integral_const, measureReal_def, Measure.restrict_apply_univ,
      Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith : 0 ≤ (T+2*h)-(T-2*h)),
      smul_eq_mul]
    field_simp
    ring
  calc
    _ = ∫ t in Ioo (T-2*h) (T+2*h), |deriv θ t| :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫ _t in Ioo (T-2*h) (T+2*h), C/h := hbound
    _ = 4*C := heval

private theorem box_time_integral_bound {n : ℕ}
    (D : Set (Space n)) (hDopen : IsOpen D) (b T amp ε h C : ℝ)
    (η : Space n → ℝ) (θ : ℝ → ℝ) (P : Space n × ℝ → ℝ)
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ D) (hηnonneg : ∀ x, 0 ≤ η x)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioi b)
    (hh : 0 < h) (hε : 0 ≤ ε)
    (hsθh : tsupport θ ⊆ Ioo (T-2*h) (T+2*h))
    (hderiv : ∀ t, |deriv θ t| ≤ C/h)
    (hPint : Integrable (fun z => P z * (η z.1 * deriv θ z.2))
      (volume.restrict (D ×ˢ Ioi b)))
    (hclose : ∀ z ∈ D ×ˢ Ioi b, η z.1 ≠ 0 → deriv θ z.2 ≠ 0 →
      |P z-amp| ≤ ε) :
    |∫ z in D ×ˢ Ioi b, P z * (η z.1 * deriv θ z.2)| ≤
      4*C*ε*(∫ x, η x) := by
  let U : Set (Space n × ℝ) := D ×ˢ Ioi b
  let q : Space n × ℝ → ℝ :=
    Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ
  have hq : ContDiff ℝ (⊤ : ℕ∞) q :=
    Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hη hθ
  have hq1 : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have hcq : HasCompactSupport q :=
    Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcη hcθ
  have hsq : tsupport q ⊆ U := by
    intro z hz
    rcases Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hz with ⟨hx, ht⟩
    exact ⟨hsη hx, hsθ ht⟩
  have hglobal :=
    Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integrable_timeDerivative
      hq1 hcq (Set.univ : Set (Space n))
  have hglobal' : Integrable (Equation.LocalEnergy.Weak.testTimeDerivative q) volume := by
    simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using hglobal
  have hconst : Integrable (fun z : Space n × ℝ => amp * (η z.1 * deriv θ z.2))
      (volume.restrict U) := by
    apply ((hglobal'.const_mul amp).restrict).congr
    filter_upwards with z
    rw [show q = Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ from rfl,
      Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hη hθ]
  have hQint : Integrable
      (fun z => (P z-amp)*(η z.1*deriv θ z.2)) (volume.restrict U) := by
    convert hPint.sub hconst using 1
    funext z
    simp only [Pi.sub_apply]
    ring
  have hηi : Integrable η volume := hη.continuous.integrable_of_hasCompactSupport hcη
  have hθi : Integrable (fun t => |deriv θ t|) volume :=
    ((hθ.continuous_deriv (by norm_num)).integrable_of_hasCompactSupport hcθ.deriv).abs
  have hprod : Integrable
      (fun z : Space n × ℝ => η z.1 * |deriv θ z.2|) volume := by
    simpa only [Measure.volume_eq_prod] using hηi.mul_prod hθi
  have hmajor : Integrable
      (fun z : Space n × ℝ => ε*(η z.1*|deriv θ z.2|))
      (volume.restrict U) := (hprod.const_mul ε).restrict
  have hpt : ∀ᵐ z ∂volume.restrict U,
      |(P z-amp)*(η z.1*deriv θ z.2)| ≤ ε*(η z.1*|deriv θ z.2|) := by
    filter_upwards [ae_restrict_mem (hDopen.prod isOpen_Ioi).measurableSet] with z hz
    by_cases hηz : η z.1 = 0
    · simp [hηz]
    by_cases hθz : deriv θ z.2 = 0
    · simp [hθz]
    have hc := hclose z hz hηz hθz
    rw [abs_mul, abs_mul, abs_of_nonneg (hηnonneg z.1)]
    nlinarith [abs_nonneg (deriv θ z.2), hηnonneg z.1,
      mul_nonneg (hηnonneg z.1) (abs_nonneg (deriv θ z.2))]
  have hzero (z : Space n × ℝ) (hz : z ∉ U) :
      ε*(η z.1*|deriv θ z.2|) = 0 := by
    by_cases hx : z.1 ∈ D
    · have ht : z.2 ∉ Ioi b := by
        intro ht
        exact hz ⟨hx,ht⟩
      have ht' : z.2 ∉ tsupport θ := fun hs => ht (hsθ hs)
      have hd : deriv θ z.2 = 0 := by
        rw [← fderiv_apply_one_eq_deriv, fderiv_of_notMem_tsupport ℝ ht', zero_apply]
      simp [hd]
    · have hηzero : η z.1 = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hs => hx (hsη hs))
      simp [hηzero]
  have hprodeq :
      (∫ z : Space n × ℝ, η z.1*|deriv θ z.2|) =
        (∫ x, η x) * ∫ t, |deriv θ t| := by
    rw [Measure.volume_eq_prod,
      integral_prod _ (by simpa only [← Measure.volume_eq_prod] using hprod)]
    simp_rw [integral_const_mul]
    rw [integral_mul_const]
  have hηnonnegInt : 0 ≤ ∫ x, η x := integral_nonneg hηnonneg
  have hL1 := box_cutoff_derivative_l1_bound T h C hh θ hθ hcθ hsθh hderiv
  have hlim : |∫ z in U, (P z-amp)*(η z.1*deriv θ z.2)| ≤
      ε * ((∫ x, η x) * ∫ t, |deriv θ t|) := by
    calc
      _ ≤ ∫ z in U, |(P z-amp)*(η z.1*deriv θ z.2)| := by
        simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (μ := volume.restrict U)
            (fun z : Space n × ℝ => (P z-amp)*(η z.1*deriv θ z.2)))
      _ ≤ ∫ z in U, ε*(η z.1*|deriv θ z.2|) :=
        integral_mono_ae hQint.abs hmajor hpt
      _ = ∫ z : Space n × ℝ, ε*(η z.1*|deriv θ z.2|) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hzero
      _ = ε * ((∫ x, η x) * ∫ t, |deriv θ t|) := by
        rw [integral_const_mul, hprodeq]
  have hscaled := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hL1 hηnonnegInt) hε
  have hfinal : ε * ((∫ x, η x) * ∫ t, |deriv θ t|) ≤
      4*C*ε*(∫ x, η x) := by
    calc
      _ ≤ ε*((∫ x, η x)*(4*C)) := hscaled
      _ = 4*C*ε*(∫ x, η x) := by ring
  have hconstZero : (∫ z in U, amp*(η z.1*deriv θ z.2)) = 0 := by
    have hqZero :=
      Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.integral_const_mul_timeDerivative_eq_zero
        hq1 hcq (Set.univ : Set (Space n)) amp
    have hqZero' : (∫ z, amp * Equation.LocalEnergy.Weak.testTimeDerivative q z) = 0 := by
      simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod] using hqZero
    have hzeroU (z : Space n × ℝ) (hz : z ∉ U) :
        amp * Equation.LocalEnergy.Weak.testTimeDerivative q z = 0 := by
      unfold Equation.LocalEnergy.Weak.testTimeDerivative
      rw [fderiv_of_notMem_tsupport ℝ (fun hs => hz (hsq hs)), zero_apply, mul_zero]
    calc
      _ = ∫ z in U, amp * Equation.LocalEnergy.Weak.testTimeDerivative q z := by
        apply integral_congr_ae
        filter_upwards with z
        rw [show q = Equation.Internal.LocalEnergy.Weak.Trace.productTest η θ from rfl,
          Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hη hθ]
      _ = ∫ z, amp * Equation.LocalEnergy.Weak.testTimeDerivative q z :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hzeroU
      _ = 0 := hqZero'
  have hcancel : (∫ z in U, P z*(η z.1*deriv θ z.2)) =
      ∫ z in U, (P z-amp)*(η z.1*deriv θ z.2) := by
    calc
      _ = ∫ z in U, ((P z-amp)*(η z.1*deriv θ z.2) +
          amp*(η z.1*deriv θ z.2)) := by
        apply integral_congr_ae
        filter_upwards with z
        ring
      _ = _ := by
        rw [integral_add hQint hconst, hconstZero, add_zero]
  rw [hcancel]
  exact hlim.trans hfinal

private theorem box_uniform_linear_bound_zero (m : ℝ≥0∞) (A : ℝ)
    (hA : 0 ≤ A) (hbound : ∀ ε : ℝ, 0 < ε → m ≤ ENNReal.ofReal (A*ε)) :
    m = 0 := by
  have hfinite : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hbound 1 (by norm_num))
  have hm0 : 0 ≤ m.toReal := ENNReal.toReal_nonneg
  have hmzero : m.toReal = 0 := by
    by_contra hne
    have hmpos : 0 < m.toReal := lt_of_le_of_ne hm0 (Ne.symm hne)
    let ε : ℝ := m.toReal/(A+1)
    have hε : 0 < ε := div_pos hmpos (by linarith)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound ε hε)
    rw [ENNReal.toReal_ofReal (mul_nonneg hA hε.le)] at hreal
    dsimp [ε] at hreal
    have hden : 0 < A+1 := by linarith
    have hratio : A * (m.toReal/(A+1)) = (A*m.toReal)/(A+1) := by ring
    rw [hratio] at hreal
    have hineq := (le_div_iff₀ hden).mp hreal
    nlinarith
  calc
    m = ENNReal.ofReal m.toReal := (ENNReal.ofReal_toReal hfinite).symm
    _ = 0 := by simp [hmzero]

private theorem box_spatial_box_is_connected {n : ℕ}
    (lo hi : Space n) (hbox : ∀ i, lo i < hi i) :
    IsConnected (Analysis.Comparison.spatialBox lo hi) := by
  have hne : (Analysis.Comparison.spatialBox lo hi).Nonempty := by
    refine ⟨fun i => (lo i + hi i) / 2, ?_⟩
    intro i
    exact ⟨left_lt_add_div_two.mpr (hbox i), add_div_two_lt_right.mpr (hbox i)⟩
  have hpre : IsPreconnected (Analysis.Comparison.spatialBox lo hi) := by
    have hprod := isPreconnected_univ_pi
      (s := fun i : Fin n => Ioo (lo i) (hi i)) (fun _ => isPreconnected_Ioo)
    convert hprod using 1
    ext x
    constructor
    · intro hx i _
      exact hx i
    · intro hx i
      exact hx i (mem_univ i)
  exact ⟨hne, hpre⟩

private theorem box_spatial_box_has_lipschitz_boundary {n : ℕ}
    (hn : 2 ≤ n) (lo hi : Space n) (hbox : ∀ i, lo i < hi i) :
    Analysis.HasLipschitzBoundary (Analysis.Comparison.spatialBox lo hi) := by
  let lo1 : Fin 1 → Space n := fun _ => lo
  let hi1 : Fin 1 → Space n := fun _ => hi
  have hfaces : ∀ i, Function.Injective (fun q : Fin 1 × Bool =>
      if q.2 then hi1 q.1 i else lo1 q.1 i) := by
    intro i q r hqr
    rcases q with ⟨q,qside⟩
    rcases r with ⟨r,rside⟩
    have hq : q = 0 := by omega
    have hr : r = 0 := by omega
    subst q
    subst r
    cases qside <;> cases rside
    · rfl
    · have heq : lo i = hi i := by simpa [lo1,hi1] using hqr
      exact False.elim ((ne_of_lt (hbox i)) heq)
    · have heq : hi i = lo i := by simpa [lo1,hi1] using hqr
      exact False.elim ((ne_of_gt (hbox i)) heq)
    · rfl
  have hsingle : (⋃ j : Fin 1, Analysis.Comparison.spatialBox (lo1 j) (hi1 j)) =
      Analysis.Comparison.spatialBox lo hi := by
    ext x
    simp [lo1,hi1]
  rw [← hsingle]
  exact Dirichlet.Internal.Comparison.distinct_box_union_lipschitz_boundary hn
    lo1 hi1 (fun _ i => hbox i) hfaces

private theorem box_translate_q0 {n : ℕ}
    (p : Exponent) (dlo dhi : Space n) (T σ a ε : ℝ)
    (C N0 : Set (Space n)) (φ : Space n → ℝ)
    (q0 : Space n × ℝ → ℝ)
    (hσ : 0 < σ) (hε : 0 < ε)
    (hN0open : IsOpen N0) (hCN0 : C ⊆ N0) (hCcompact : IsCompact C)
    (hN0D1 : N0 ⊆ Analysis.Comparison.spatialBox dlo dhi)
    (hφone : ∀ x ∈ N0, φ x = a - ε/2)
    (hq0cont : ContinuousOn q0
      (closure (Analysis.Comparison.spatialBox dlo dhi) ×ˢ Icc (0:ℝ) 1))
    (hq0weak : IsWeakSolution p
      (Analysis.Comparison.spatialBox dlo dhi ×ˢ Ioo (0:ℝ) 1) q0)
    (hbottom0 : ∀ x ∈ closure (Analysis.Comparison.spatialBox dlo dhi), q0 (x,0) = φ x)
    (hside0 : ∀ x ∈ frontier (Analysis.Comparison.spatialBox dlo dhi),
      ∀ t ∈ Icc (0:ℝ) 1, q0 (x,t) = 0) :
    ∃ ρ t0 : ℝ, ∃ Nε : Set (Space n), ∃ q : Space n × ℝ → ℝ,
      0 < ρ ∧ ρ ≤ 1 ∧ T-σ < t0 ∧ t0 < T ∧ T-t0 < ρ/2 ∧
      IsOpen Nε ∧ C ⊆ Nε ∧ closure Nε ⊆ N0 ∧
      ContinuousOn q (closure (Analysis.Comparison.spatialBox dlo dhi) ×ˢ Icc t0 (t0+1)) ∧
      IsWeakSolution p (Analysis.Comparison.spatialBox dlo dhi ×ˢ Ioo t0 (t0+1)) q ∧
      (∀ x ∈ closure (Analysis.Comparison.spatialBox dlo dhi), q (x,t0) = φ x) ∧
      (∀ x ∈ frontier (Analysis.Comparison.spatialBox dlo dhi),
        ∀ t ∈ Icc t0 (t0+1), q (x,t) = 0) ∧
      (∀ x ∈ Nε, ∀ t ∈ Icc t0 (t0+ρ), q (x,t) ≥ a-ε) ∧
      ∀ x t, q (x,t) = q0 (x,t-t0) := by
  classical
  let K0 : Set (Space n × ℝ) :=
    closure (Analysis.Comparison.spatialBox dlo dhi) ×ˢ Icc (0:ℝ) 1
  have hK0compact : IsCompact K0 :=
    (Equation.Internal.Comparison.spatialBox_closure_isCompact dlo dhi).prod isCompact_Icc
  have hq0uniform : UniformContinuousOn q0 K0 :=
    hK0compact.uniformContinuousOn_of_continuous hq0cont
  obtain ⟨Nε,hNεopen,hCNε,hNεN0,_hNεcompact⟩ :=
    exists_open_between_and_isCompact_closure hCcompact hN0open hCN0
  obtain ⟨δ,hδ,hδmod⟩ :=
    (Metric.uniformContinuousOn_iff.mp hq0uniform) (ε/2) (by linarith)
  let ρ : ℝ := min (δ/2) (1/2)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρδ : ρ < δ := by
    dsimp [ρ]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hρone : ρ ≤ 1 := by
    dsimp [ρ]
    linarith [min_le_right (δ/2) (1/2)]
  let t0 : ℝ := T - min (ρ/4) (σ/2)
  have ht0lower : T-σ < t0 := by
    dsimp [t0]
    have hmin : min (ρ/4) (σ/2) ≤ σ/2 := min_le_right _ _
    linarith
  have ht0upper : t0 < T := by
    dsimp [t0]
    have hmin : 0 < min (ρ/4) (σ/2) := lt_min (by positivity) (by linarith)
    linarith
  have ht0gap : T-t0 < ρ/2 := by
    dsimp [t0]
    have hmin : min (ρ/4) (σ/2) ≤ ρ/4 := min_le_left _ _
    linarith
  let q : Space n × ℝ → ℝ := fun z => q0 (z.1,z.2-t0)
  let Q0 : Set (Space n × ℝ) := Analysis.Comparison.spatialBox dlo dhi ×ˢ Ioo (0:ℝ) 1
  have hQ0open : IsOpen Q0 :=
    (Equation.Internal.Comparison.spatialBox_isOpen dlo dhi).prod isOpen_Ioo
  have hq0P : IsPParabolic p Q0 q0 := by
    refine ⟨hq0cont.mono ?_,hq0weak⟩
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨subset_closure hx,ht.1.le,ht.2.le⟩
  have htranslated := Supersolutions.Internal.Comparison.intrinsic_scaling_open_p_parabolic_forward
    p Q0 hQ0open 1 1 (-t0) (by norm_num) (by norm_num) q0 hq0P
  have hqshiftweak : IsWeakSolution p
      (Analysis.Comparison.spatialBox dlo dhi ×ˢ Ioo t0 (t0+1)) q := by
    change IsPParabolic p
      ((Equation.LocalEnergy.Scaling.affineSpaceTime (0:Space n) (-t0) 1
        (1 ^ (2-p.val) * 1 ^ p.val)) ⁻¹' Q0)
      (fun z => 1⁻¹ * q0
        (Equation.LocalEnergy.Scaling.affineSpaceTime (0:Space n) (-t0) 1
          (1 ^ (2-p.val) * 1 ^ p.val) z)) at htranslated
    have hset : (Equation.LocalEnergy.Scaling.affineSpaceTime (0:Space n) (-t0) 1
        (1 ^ (2-p.val) * 1 ^ p.val)) ⁻¹' Q0 =
        Analysis.Comparison.spatialBox dlo dhi ×ˢ Ioo t0 (t0+1) := by
      ext z
      rcases z with ⟨x,t⟩
      simp [Q0, Equation.LocalEnergy.Scaling.affineSpaceTime,
        Equation.LocalEnergy.Scaling.affineSpace, Equation.LocalEnergy.Scaling.affineTime]
    rw [hset] at htranslated
    have hfun : (fun z => 1⁻¹ * q0
        (Equation.LocalEnergy.Scaling.affineSpaceTime (0:Space n) (-t0) 1
          (1 ^ (2-p.val) * 1 ^ p.val) z)) = q := by
      funext z
      simp [q, Equation.LocalEnergy.Scaling.affineSpaceTime,
        Equation.LocalEnergy.Scaling.affineSpace, Equation.LocalEnergy.Scaling.affineTime]
      congr 1
      ring_nf
    rw [hfun] at htranslated
    exact htranslated.2
  let shift : Space n × ℝ → Space n × ℝ := fun z => (z.1,z.2-t0)
  have hshift : Continuous shift := continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have hshiftMap : Set.MapsTo shift
      (closure (Analysis.Comparison.spatialBox dlo dhi) ×ˢ Icc t0 (t0+1)) K0 := by
    intro z hz
    rcases z with ⟨x,t⟩
    have ht : t-t0 ∈ Icc (0:ℝ) 1 := by
      constructor
      · exact sub_nonneg.mpr hz.2.1
      · calc
          t-t0 ≤ (t0+1)-t0 := sub_le_sub_right hz.2.2 t0
          _ = 1 := by ring
    exact ⟨hz.1,ht⟩
  have hqcont : ContinuousOn q
      (closure (Analysis.Comparison.spatialBox dlo dhi) ×ˢ Icc t0 (t0+1)) := by
    have hc := ContinuousOn.comp hq0cont hshift.continuousOn hshiftMap
    change ContinuousOn (q0 ∘ shift)
      (closure (Analysis.Comparison.spatialBox dlo dhi) ×ˢ Icc t0 (t0+1))
    exact hc
  have hbottom : ∀ x ∈ closure (Analysis.Comparison.spatialBox dlo dhi), q (x,t0) = φ x := by
    intro x hx
    change q0 (x,t0-t0) = φ x
    simpa using hbottom0 x hx
  have hside : ∀ x ∈ frontier (Analysis.Comparison.spatialBox dlo dhi),
      ∀ t ∈ Icc t0 (t0+1), q (x,t) = 0 := by
    intro x hx t ht
    have ht' : t-t0 ∈ Icc (0:ℝ) 1 := by
      constructor
      · exact sub_nonneg.mpr ht.1
      · calc
          t-t0 ≤ (t0+1)-t0 := sub_le_sub_right ht.2 t0
          _ = 1 := by ring
    change q0 (x,t-t0) = 0
    exact hside0 x hx (t-t0) ht'
  have hqLower : ∀ x ∈ Nε, ∀ t ∈ Icc t0 (t0+ρ), q (x,t) ≥ a-ε := by
    intro x hx t ht
    have hxN0 : x ∈ N0 := hNεN0 (subset_closure hx)
    have hxD : x ∈ Analysis.Comparison.spatialBox dlo dhi := hN0D1 hxN0
    have htime : t-t0 ∈ Icc (0:ℝ) ρ := by
      constructor
      · exact sub_nonneg.mpr ht.1
      · calc
          t-t0 ≤ (t0+ρ)-t0 := sub_le_sub_right ht.2 t0
          _ = ρ := by ring
    have hxK0 : (x,0) ∈ K0 := ⟨subset_closure hxD, by simp⟩
    have hxtK0 : (x,t-t0) ∈ K0 :=
      ⟨subset_closure hxD, ⟨htime.1,htime.2.trans hρone⟩⟩
    have hdist : dist (x,t-t0) (x,0) < δ := by
      rw [Prod.dist_eq]
      have htabs : dist (t-t0) 0 = |t-t0| := by rw [Real.dist_eq]; simp
      rw [dist_self,htabs,max_eq_right (abs_nonneg _),abs_of_nonneg htime.1]
      exact lt_of_le_of_lt htime.2 hρδ
    have herr := hδmod (x,t-t0) hxtK0 (x,0) hxK0 hdist
    have hlow := hφone x hxN0
    have hclose : |q0 (x,t-t0)-q0 (x,0)| < ε/2 := by
      simpa only [Real.dist_eq,abs_sub_comm] using herr
    have hqbottom : q0 (x,0) = a-ε/2 := by rw [hbottom0 x (subset_closure hxD),hlow]
    rw [hqbottom] at hclose
    change q0 (x,t-t0) ≥ a-ε
    have hdiff := (abs_lt.mp hclose).1
    linarith
  exact ⟨ρ,t0,Nε,q,hρ,hρone,ht0lower,ht0upper,ht0gap,hNεopen,hCNε,hNεN0,
    hqcont,hqshiftweak,hbottom,hside,hqLower,fun x t => rfl⟩

private theorem box_post_top_comparison {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (dlo dhi : Space n)
    (t0 : ℝ) (φ : Space n → ℝ) (q : Space n × ℝ → ℝ)
    (hbottomTime : d.bottom < t0)
    (hdomain : closure (Analysis.Comparison.spatialBox dlo dhi) ⊆ d.domain.carrier)
    (hqcont : ContinuousOn q
      (closure (Analysis.Comparison.spatialBox dlo dhi) ×ˢ Icc t0 (t0+1)))
    (hqweak : IsWeakSolution p
      (Analysis.Comparison.spatialBox dlo dhi ×ˢ Ioo t0 (t0+1)) q)
    (hbottom : ∀ x ∈ closure (Analysis.Comparison.spatialBox dlo dhi), q (x,t0) = φ x)
    (hside : ∀ x ∈ frontier (Analysis.Comparison.spatialBox dlo dhi),
      ∀ t ∈ Icc t0 (t0+1), q (x,t) = 0)
    (hφP : ∀ x (hx : x ∈ closure (Analysis.Comparison.spatialBox dlo dhi)),
      ((φ x : ℝ) : EReal) ≤ GeneralReference.balayage p d.domain d.bottom
        (GeneralReference.compactObstacle d) ⟨(x,t0), ⟨hdomain hx,hbottomTime⟩⟩) :
    ∀ z : GeneralReference.continuation d.domain d.bottom,
      z.val ∈ Analysis.Comparison.spatialBox dlo dhi ×ˢ Ioo t0 (t0+1) →
      (q z.val : EReal) ≤ GeneralReference.balayage p d.domain d.bottom
        (GeneralReference.compactObstacle d) z := by
  classical
  let Q := GeneralReference.continuation d.domain d.bottom
  let D1 := Analysis.Comparison.spatialBox dlo dhi
  let V : Set (Space n × ℝ) := D1 ×ˢ Ioo t0 (t0+1)
  let K : Set (Space n × ℝ) := closure D1 ×ˢ Icc t0 (t0+1)
  have hQopen : IsOpen Q := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact d.domain.geometry.1.prod isOpen_Ioi
  have hD1open : IsOpen D1 := Equation.Internal.Comparison.spatialBox_isOpen dlo dhi
  have hVopen : IsOpen V := hD1open.prod isOpen_Ioo
  have hVsubsetK : V ⊆ K := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨subset_closure hx, ⟨ht.1.le,ht.2.le⟩⟩
  have hKclosed : IsClosed K := isClosed_closure.prod isClosed_Icc
  have hclosureV : closure V ⊆ K := closure_minimal hVsubsetK hKclosed
  have hKQ : K ⊆ Q := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    exact ⟨hdomain hx, hbottomTime.trans_le ht.1⟩
  have hVQ : V ⊆ Q := hVsubsetK.trans hKQ
  have hKcompact : IsCompact K :=
    (Equation.Internal.Comparison.spatialBox_closure_isCompact dlo dhi).prod isCompact_Icc
  have hVbounded : Bornology.IsBounded V := hKcompact.isBounded.subset hVsubsetK
  have hqcontK : ContinuousOn q K := hqcont
  have hqcontV : ContinuousOn q V := hqcontK.mono hVsubsetK
  have hqWeakSub : IsWeakSubsolution p V q := by
    rcases hqweak with ⟨hlocal,G,hG,heq⟩
    exact ⟨hlocal,G,hG,fun φ hφ => (heq φ).le⟩
  have hqSub : IsSubparabolic p V (fun z => (q z : EReal)) :=
    Boundary.Internal.Comparison.continuous_weak_subsolution_is_subparabolic
      hn p V hVopen q hqcontV hqWeakSub
  have hqcontE : ContinuousOn (fun z => (q z : EReal)) K :=
    continuous_coe_real_ereal.comp_continuousOn hqcontK
  have hqusc : UpperSemicontinuousOn (fun z => (q z : EReal)) K :=
    hqcontE.upperSemicontinuousOn
  have hEnv := Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Q hQopen
    (Supersolutions.Comparison.pointwiseReduction p Q
      (GeneralReference.compactObstacle d).function)
  have hcomparison : ∀ v : Space n × ℝ → EReal,
      v ∈ Supersolutions.Comparison.pointwiseMajorants p Q
        (GeneralReference.compactObstacle d).function →
      ∀ z ∈ V, (q z : EReal) ≤ v z := by
   intro v hv z hz
   have hvV : IsSuperparabolic p V v :=
     PParabolic.IsSuperparabolic.restrict_open hv.1 hVopen hVQ
   have hbd : ∀ ζ ∈ frontier V, ζ.2 < t0+1 →
      ⊥ < Filter.liminf v (𝓝[V] ζ) ∧
      Filter.limsup (fun y => (q y : EReal)) (𝓝[V] ζ) < ⊤ ∧
      Filter.limsup (fun y => (q y : EReal)) (𝓝[V] ζ) ≤ Filter.liminf v (𝓝[V] ζ) := by
    intro ζ hζ hζtime
    rw [hVopen.frontier_eq] at hζ
    have hζK : ζ ∈ K := hclosureV hζ.1
    have hζQ : ζ ∈ Q := hKQ hζK
    have hvNonneg : 0 ≤ v ζ := (hv.2 ζ hζQ).1
    have hvLiminf : v ζ ≤ Filter.liminf v (𝓝[V] ζ) :=
      lowerSemicontinuousWithinAt_iff_le_liminf.mp ((hv.1.1 ζ hζQ).mono hVQ)
    have hpos : ⊥ < Filter.liminf v (𝓝[V] ζ) :=
      (EReal.bot_lt_coe 0).trans_le (hvNonneg.trans hvLiminf)
    have hqLimsup : Filter.limsup (fun y => (q y : EReal)) (𝓝[V] ζ) ≤ (q ζ : EReal) :=
      upperSemicontinuousWithinAt_iff_limsup_le.mp (hqusc ζ hζK |>.mono hVsubsetK)
    have hqFinite : Filter.limsup (fun y => (q y : EReal)) (𝓝[V] ζ) < ⊤ :=
      hqLimsup.trans_lt (EReal.coe_lt_top _)
    have hqBoundary : (q ζ : EReal) ≤ v ζ := by
      by_cases hxD : ζ.1 ∈ D1
      · by_cases ht0 : ζ.2 = t0
        · have hφpoint := hφP ζ.1 (subset_closure hxD)
          have hsame :
              (⟨(ζ.1,t0), ⟨hdomain (subset_closure hxD),hbottomTime⟩⟩ : Q) =
                ⟨ζ,hζQ⟩ := by
            apply Subtype.ext
            exact Prod.ext rfl ht0.symm
          have hPpoint : (φ ζ.1 : EReal) ≤ GeneralReference.balayage p d.domain d.bottom
              (GeneralReference.compactObstacle d) ⟨ζ, hζQ⟩ := by
            rw [← hsame]
            exact hφpoint
          have hqval : q ζ = φ ζ.1 := by
            calc
              q ζ = q (ζ.1,t0) := by congr 1; exact Prod.ext rfl ht0
              _ = φ ζ.1 := hbottom ζ.1 (subset_closure hxD)
          rw [hqval]
          have hraw : Supersolutions.Comparison.pointwiseReduction p Q
              (GeneralReference.compactObstacle d).function ζ ≤ v ζ := by
            change (⨅ w : Supersolutions.Comparison.pointwiseMajorants p Q
              (GeneralReference.compactObstacle d).function, w.val ζ) ≤ _
            exact iInf_le_of_le ⟨v,hv⟩ le_rfl
          exact hPpoint.trans ((hEnv.2.1 ζ hζQ).trans hraw)
        · have ht0lt : t0 < ζ.2 := lt_of_le_of_ne hζK.2.1 (Ne.symm ht0)
          have htime : ζ.2 ∈ Ioo t0 (t0+1) := ⟨ht0lt,hζtime⟩
          exact (hζ.2 ⟨hxD,htime⟩).elim
      · have hxFront : ζ.1 ∈ frontier D1 := by
          rw [hD1open.frontier_eq]
          exact ⟨hζK.1,hxD⟩
        rw [hside ζ.1 hxFront ζ.2 ⟨hζK.2.1, hζtime.le⟩]
        exact hvNonneg
    exact ⟨hpos,hqFinite,(hqLimsup.trans hqBoundary).trans hvLiminf⟩
   have hcmp := Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source
     hn p (Or.inr hp) V hVopen hVbounded v (fun y => (q y : EReal)) hvV hqSub (t0+1) hbd
     z hz (hz.2.2)
   exact hcmp
  intro z hz
  have hbelowRaw : ∀ y ∈ V,
      (q y : EReal) ≤ Supersolutions.Comparison.pointwiseReduction p Q
        (GeneralReference.compactObstacle d).function y := by
    intro y hy
    change (q y : EReal) ≤
      ⨅ w : Supersolutions.Comparison.pointwiseMajorants p Q
        (GeneralReference.compactObstacle d).function, w.val y
    apply le_iInf
    intro w
    exact hcomparison w.val w.property y hy
  have hregularized := PParabolic.Analysis.Comparison.le_lowerRegularization_of_continuousOn Q V hVopen hVQ
    (Supersolutions.Comparison.pointwiseReduction p Q
      (GeneralReference.compactObstacle d).function) q hqcontV hbelowRaw
  change (q z.val : EReal) ≤ Analysis.Comparison.lowerRegularization Q
    (Supersolutions.Comparison.pointwiseReduction p Q
      (GeneralReference.compactObstacle d).function) z.val
  exact hregularized z.val hz

private theorem box_top_tube {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (s T : ℝ)
    (hs : d.bottom < s) (hsT : s < T)
    (lo hi : Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Icc (lo i) (hi i)))).Nonempty)
    (hbox : (Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) ×ˢ Icc s T) ⊆
      d.compactSet) :
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : Set (Space n), ∃ σ : ℝ,
        IsOpen N₀ ∧
        Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) ⊆ N₀ ∧
        closure N₀ ⊆ d.domain.carrier ∧
        0 < σ ∧ d.bottom < T-σ ∧
        ∀ (z : GeneralReference.continuation d.domain d.bottom),
          z.val.1 ∈ N₀ → z.val.2 ∈ Ioo (T-σ) (T+σ) →
          ((d.height-ε : ℝ) : EReal) ≤
            GeneralReference.balayage p d.domain d.bottom
              (GeneralReference.compactObstacle d) z ∧
          GeneralReference.balayage p d.domain d.bottom
            (GeneralReference.compactObstacle d) z ≤ (d.height : EReal) := by
  classical
  let C : Set (Space n) := Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i))
  have hCcompact : IsCompact C := by
    dsimp [C]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨dlo,dhi,w,houter,hcontain,hdomain,_hGlip,_hwcont,_hwWeak,
      _hWbottom,_hWinner,_hWouter,_hComparison,_hWleP,hcontact,hcollar⟩ :=
    box_pre_top hn p hp d s T hs hsT lo hi hCInterior hbox
  let D1 : Set (Space n) := Analysis.Comparison.spatialBox dlo dhi
  have hCsubsetD1 : C ⊆ D1 := by
    intro x hx
    change ∀ i, dlo i < x i ∧ x i < dhi i
    intro i
    have hxi := hx i (mem_univ i)
    exact ⟨lt_of_lt_of_le (hcontain i).1 hxi.1,
      lt_of_le_of_lt hxi.2 (hcontain i).2⟩
  have hD1open : IsOpen D1 := Equation.Internal.Comparison.spatialBox_isOpen dlo dhi
  have hD1lip : Analysis.HasLipschitzBoundary D1 :=
    box_spatial_box_has_lipschitz_boundary hn dlo dhi houter
  have hD1conn : IsConnected D1 := box_spatial_box_is_connected dlo dhi houter
  have hD1bounded : Bornology.IsBounded D1 :=
    (Equation.Internal.Comparison.spatialBox_closure_isCompact dlo dhi).isBounded.subset
      subset_closure
  intro ε hε
  by_cases hεlarge : d.height ≤ ε
  · obtain ⟨N,σ,hNopen,hCN,hNclosureD1,hσ,hstSig,hLowerSource⟩ := hcollar 1 (by norm_num)
    have hNdomain : closure N ⊆ d.domain.carrier := fun x hx =>
      hdomain (subset_closure (hNclosureD1 hx))
    have hbottomσ : d.bottom < T-σ := hs.trans hstSig
    refine ⟨N,σ,hNopen,hCN,hNdomain,hσ,hbottomσ,?_⟩
    intro z hzN hzt
    exact ⟨(EReal.coe_le_coe_iff.mpr (sub_nonpos.mpr hεlarge)).trans
        (PParabolic.GeneralReference.balayage_nonneg_of_compactObstacle hn p hp d z),
      PParabolic.GeneralReference.balayage_le_height_of_compactObstacle hn p hp d z⟩
  · have hεsmall : ε < d.height := lt_of_not_ge hεlarge
    obtain ⟨Npre,σpre,hNpreopen,hCNpre,hNpreclosureD1,hσpre,hstSigpre,hpreLower⟩ :=
      hcollar (ε/4) (by linarith)
    have hNpreD1 : Npre ⊆ D1 := fun x hx => hNpreclosureD1 (subset_closure hx)
    obtain ⟨η,hηsmooth,hηcompact,hηsupport,hη01,hηnear⟩ :=
      Analysis.Internal.exists_smooth_compact_cutoff hCcompact hNpreopen hCNpre
    let Eη : Set (Space n) := interior (η ⁻¹' ({1} : Set ℝ))
    have hEηopen : IsOpen Eη := isOpen_interior
    have hCEη : C ⊆ Eη := by
      intro x hx
      apply mem_interior_iff_mem_nhds.mpr
      exact (eventually_nhdsSet_iff_forall.mp hηnear x hx)
    let Nbase : Set (Space n) := Npre ∩ Eη
    have hNbaseopen : IsOpen Nbase := hNpreopen.inter hEηopen
    have hCNbase : C ⊆ Nbase := fun x hx => ⟨hCNpre hx,hCEη hx⟩
    obtain ⟨N0,hN0open,hCN0,hN0closureBase,_hN0compact⟩ :=
      exists_open_between_and_isCompact_closure hCcompact hNbaseopen hCNbase
    have hN0base : N0 ⊆ Nbase := by
      intro x hx
      have hxcl : x ∈ closure N0 := subset_closure hx
      exact hN0closureBase hxcl
    have hN0Npre : N0 ⊆ Npre := fun _ hx => (hN0base hx).1
    have hN0D1 : N0 ⊆ D1 := hN0Npre.trans hNpreD1
    have hηone : ∀ x ∈ N0, η x = 1 := by
      intro x hx
      have hxE : x ∈ Eη := (hN0base hx).2
      have hxinterior : x ∈ interior (η ⁻¹' ({1} : Set ℝ)) := by
        simpa only [Eη] using hxE
      have hxpre : x ∈ η ⁻¹' ({1} : Set ℝ) := interior_subset hxinterior
      simpa only [mem_preimage, mem_singleton_iff] using hxpre
    let a : ℝ := d.height-ε/2
    have ha : 0 < a := by dsimp [a]; linarith
    let φ : Space n → ℝ := fun x => η x*a
    have hφcont : ContDiff ℝ (⊤ : ℕ∞) φ := by
      dsimp [φ]
      exact hηsmooth.mul contDiff_const
    have hφcompact : HasCompactSupport φ := by
      dsimp [φ]
      exact hηcompact.mul_right
    have hφsupport : tsupport φ ⊆ Npre := by
      dsimp [φ]
      exact tsupport_mul_subset_left.trans hηsupport
    have hφone : ∀ x ∈ N0, φ x = a := by
      intro x hx
      simp [φ,hηone x hx]
    have hφbound : ∀ x, 0 ≤ φ x ∧ φ x ≤ a := by
      intro x
      constructor
      · exact mul_nonneg (hη01 x).1 ha.le
      · calc
          η x*a ≤ 1*a := mul_le_mul_of_nonneg_right (hη01 x).2 ha.le
          _ = a := one_mul _
    have hptopos : 2*(n:ℝ)/((n:ℝ)+1) < p.val := by
      have hnreal : (0:ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hn)
      have hden : 0 < (n:ℝ)+1 := by linarith
      have hcrit : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
        apply (div_lt_iff₀ hden).2
        nlinarith
      exact hcrit.trans hp
    have hpne : p.val ≠ 2 := ne_of_gt hp
    let K0 : Set (Space n × ℝ) := closure D1 ×ˢ Icc (0:ℝ) 1
    let P0 : Set (Space n × ℝ) :=
      (closure D1 ×ˢ ({0} : Set ℝ)) ∪ (frontier D1 ×ˢ Icc (0:ℝ) 1)
    let F : Space n × ℝ → ℝ := fun z => η z.1*a
    have hFcont : Continuous F := (hηsmooth.continuous.comp continuous_fst).mul continuous_const
    let f : P0 → ℝ := fun z => F z.val
    have hfcont : Continuous f := hFcont.comp continuous_subtype_val
    obtain ⟨uK,hdata,_hUnique⟩ :=
      PParabolic.existsUnique_continuous_dirichlet_lipschitzCylinder hn p hptopos hpne
        D1 hD1open hD1conn hD1bounded hD1lip (0:ℝ) 1 (by norm_num) f hfcont
    rcases hdata with ⟨huBoundary,q0,hq0weak,hq0rep⟩
    have hq0cont : ContinuousOn q0 K0 := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      have hEq : (fun z : K0 => q0 z.val) = uK := by
        funext z
        exact hq0rep z
      change Continuous (fun z : K0 => q0 z.val)
      rw [hEq]
      exact uK.continuous
    have hηzero : ∀ x ∈ frontier D1, η x = 0 := by
      intro x hx
      have hxnotD : x ∉ D1 := by
        rw [hD1open.frontier_eq] at hx
        exact hx.2
      have hxnotN : x ∉ Npre := fun hm => hxnotD (hNpreD1 hm)
      by_contra hne
      have hxSupport : x ∈ Function.support η := hne
      exact hxnotN (hηsupport (subset_closure hxSupport))
    have hbottom0 : ∀ x ∈ closure D1, q0 (x,0) = φ x := by
      intro x hx
      let zK : K0 := ⟨(x,0),⟨hx,by simp⟩⟩
      have hzP : (x,0) ∈ P0 := Or.inl ⟨hx,by simp⟩
      calc
        q0 (x,0) = uK zK := hq0rep zK
        _ = f ⟨(x,0),hzP⟩ := huBoundary zK hzP
        _ = φ x := rfl
    have hside0 : ∀ x ∈ frontier D1, ∀ t ∈ Icc (0:ℝ) 1, q0 (x,t) = 0 := by
      intro x hx t ht
      let zK : K0 := ⟨(x,t),⟨frontier_subset_closure hx,ht⟩⟩
      have hzP : (x,t) ∈ P0 := Or.inr ⟨hx,ht⟩
      calc
        q0 (x,t) = uK zK := hq0rep zK
        _ = f ⟨(x,t),hzP⟩ := huBoundary zK hzP
        _ = 0 := by simp [f,F,hηzero x hx]
    obtain ⟨ρ,t0,Nε,q,hρ,hρone,ht0lower,ht0upper,ht0gap,
      hNεopen,hCNε,hNεN0,hqcont,hqweak,hbottom,hside,hqLower,_hqtranslate⟩ :=
      box_translate_q0 p dlo dhi T σpre d.height ε C N0 φ q0
        hσpre hε hN0open hCN0 hCcompact hN0D1 hφone hq0cont hq0weak hbottom0 hside0
    have hbottomt0 : d.bottom < t0 := hs.trans (hstSigpre.trans ht0lower)
    have hφP : ∀ x (hx : x ∈ closure D1),
        ((φ x : ℝ) : EReal) ≤ GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) ⟨(x,t0),⟨hdomain hx,hbottomt0⟩⟩ := by
      intro x hx
      have htIco : t0 ∈ Ico (T-σpre) T := ⟨le_of_lt ht0lower,ht0upper⟩
      by_cases hxN : x ∈ Npre
      · have hcollar := hpreLower ⟨(x,t0),⟨hdomain hx,hbottomt0⟩⟩
          ⟨hxN,htIco⟩
        have hφle : φ x ≤ d.height-ε/4 := by
          calc
            φ x ≤ a := (hφbound x).2
            _ = d.height-ε/2 := rfl
            _ ≤ d.height-ε/4 := by linarith
        exact (EReal.coe_le_coe_iff.mpr hφle).trans hcollar
      · have hηx : η x = 0 := by
          by_contra hne
          have hxSupport : x ∈ Function.support η := hne
          exact hxN (hηsupport (subset_closure hxSupport))
        have hφx : φ x = 0 := by simp [φ,hηx]
        rw [hφx]
        exact PParabolic.GeneralReference.balayage_nonneg_of_compactObstacle hn p hp d
          ⟨(x,t0),⟨hdomain hx,hbottomt0⟩⟩
    have hpost := box_post_top_comparison hn p hp d dlo dhi t0 φ q
      hbottomt0 hdomain hqcont hqweak hbottom hside hφP
    have hgapPositive : 0 < t0+ρ-T := by linarith [ht0gap,hρ]
    have hTbottom : 0 < T-d.bottom := by linarith [hs,hsT]
    let δ : ℝ := min (σpre/2) (min ((t0+ρ-T)/2) ((T-d.bottom)/2))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδσ : δ < σpre := by
      dsimp [δ]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith [hσpre])
    have hδgap : δ < t0+ρ-T := by
      dsimp [δ]
      have hle : min (σpre/2) (min ((t0+ρ-T)/2) ((T-d.bottom)/2)) ≤
          (t0+ρ-T)/2 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hδbottom : δ < T-d.bottom := by
      dsimp [δ]
      have hle : min (σpre/2) (min ((t0+ρ-T)/2) ((T-d.bottom)/2)) ≤
          (T-d.bottom)/2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hNεdomain' : closure Nε ⊆ d.domain.carrier := by
      intro x hx
      have hxN0 : x ∈ N0 := hNεN0 hx
      have hxNpre : x ∈ Npre := (hN0base hxN0).1
      exact hdomain (subset_closure (hNpreclosureD1 (subset_closure hxNpre)))
    refine ⟨Nε,δ,hNεopen,hCNε,hNεdomain',hδ,?_,?_⟩
    · linarith
    · intro z hzN hztube
      have hupper := PParabolic.GeneralReference.balayage_le_height_of_compactObstacle hn p hp d z
      have hlower : ((d.height-ε : ℝ) : EReal) ≤
          GeneralReference.balayage p d.domain d.bottom
            (GeneralReference.compactObstacle d) z := by
        by_cases httop : z.val.2 < T
        · have htpre : z.val.2 ∈ Ico (T-σpre) T := by
            refine ⟨?_,httop⟩
            linarith [hztube.1,hδσ]
          have hxpre : z.val.1 ∈ Npre := by
            exact hN0Npre (hNεN0 (subset_closure hzN))
          have hpre := hpreLower z ⟨hxpre,htpre⟩
          exact (EReal.coe_le_coe_iff.mpr (by linarith : d.height-ε ≤ d.height-ε/4)).trans hpre
        · have htT : T ≤ z.val.2 := le_of_not_gt httop
          have hqtime : z.val.2 ∈ Icc t0 (t0+ρ) := by
            constructor
            · exact ht0upper.le.trans htT
            · linarith [hztube.2,hδgap]
          have hqdom : z.val ∈ D1 ×ˢ Ioo t0 (t0+1) := by
            refine ⟨hN0D1 (hNεN0 (subset_closure hzN)), ?_⟩
            constructor
            · exact lt_of_lt_of_le ht0upper htT
            · linarith [hztube.2,hδgap]
          have hqLowerPoint := hqLower z.val.1 hzN z.val.2 hqtime
          have hqle := hpost z hqdom
          exact (EReal.coe_le_coe_iff.mpr hqLowerPoint).trans hqle
      exact ⟨hlower,hupper⟩

private theorem box_top_slice_mass_zero {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n) (s T : ℝ)
    (hs : d.bottom < s) (hsT : s < T)
    (lo hi : Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Icc (lo i) (hi i)))).Nonempty)
    (hbox : (Set.pi Set.univ (fun i : Fin n => Icc (lo i) (hi i)) ×ˢ Icc s T) ⊆
      d.compactSet) :
    GeneralReference.continuationMeasure hn p (Or.inr hp) d
      (Subtype.val ⁻¹' ((Set.pi Set.univ
        (fun i : Fin n => Icc (lo i) (hi i))) ×ˢ ({T} : Set ℝ))) = 0 := by
  classical
  let C : Set (Space n) := Set.pi Set.univ
    (fun i : Fin n => Icc (lo i) (hi i))
  let U : Set (Space n × ℝ) := d.domain.carrier ×ˢ Ioi d.bottom
  let μ : Measure U := GeneralReference.continuationMeasure hn p (Or.inr hp) d
  let K : Set U := Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ))
  have hCcompact : IsCompact C := by
    dsimp [C]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hCdomain : C ⊆ d.domain.carrier := by
    intro x hx
    have hxK : (x,s) ∈ d.compactSet := hbox ⟨hx, ⟨le_rfl, hsT.le⟩⟩
    exact (d.subset hxK).1
  have hDopen : IsOpen d.domain.carrier := d.domain.geometry.1
  obtain ⟨W,hWopen,hCW,hWclosure,hWcompact⟩ :=
    exists_open_between_and_isCompact_closure hCcompact hDopen hCdomain
  have hUopen : IsOpen U := by
    change IsOpen (d.domain.carrier ×ˢ Ioi d.bottom)
    exact hDopen.prod isOpen_Ioi
  have hKmeas : MeasurableSet K := by
    apply MeasurableSet.preimage _ measurable_subtype_coe
    exact (isClosed_set_pi (fun i _ => isClosed_Icc)).measurableSet.prod
      (measurableSet_singleton T)
  have hPotential : GeneralReference.IsPotentialRieszMeasure p U
      (GeneralReference.balayage p d.domain d.bottom
        (GeneralReference.compactObstacle d)) μ := by
    exact (PParabolic.Internal.TierC.continuationMeasure_characterization
      hn p (Or.inr hp) d μ).2 rfl
  obtain ⟨_,v,hv,hRieszV⟩ := hPotential
  obtain ⟨u,huBal,_hSuper,hweak,hnonneg,hbound,_,_,_⟩ :=
    PParabolic.Internal.TierC.balayage_properties hn p (Or.inr hp)
      d.domain d.bottom (GeneralReference.compactObstacle d)
  have hψBound : ∀ y, (GeneralReference.compactObstacle d).function y ≤ d.height := by
    intro y
    by_cases hy : y ∈ d.compactSet <;>
      simp [GeneralReference.compactObstacle, hy, d.height_pos.le]
  have huBound : ∀ z ∈ U, u z ≤ d.height := by
    apply hbound d.height
    exact hψBound
  have hvu : EqOn v u U := by
    intro z hz
    apply EReal.coe_injective
    exact (hv ⟨z,hz⟩).trans (huBal ⟨z,hz⟩).symm
  have hRiesz := PParabolic.IsRieszMeasure.congr_on
    p U hUopen v u hvu μ hRieszV
  obtain ⟨hμloc,hμreg,G,hG,hRepresentationData⟩ := hRiesz
  have hrepresentation (φ : Analysis.smoothTestSubmodule U) := hRepresentationData φ
  have hPmeas : AEStronglyMeasurable u (volume.restrict U) := hweak.1.1
  have hPbound : ∀ᵐ z ∂volume.restrict U, ‖u z‖ ≤ d.height := by
    filter_upwards [ae_restrict_mem hUopen.measurableSet] with z hz
    have hnz := hnonneg z hz
    have hup := huBound z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnz] using hup
  obtain ⟨B,hB,hcut⟩ :=
    PParabolic.Capacity.Internal.Necessity.box_contact_exists_top_time_cutoffs T
  have hmeasureBound : ∀ ε : ℝ, 0 < ε →
      μ K ≤ ENNReal.ofReal
        ((4*B*(volume (closure W)).toReal)*ε) := by
    intro ε hε
    obtain ⟨Nraw,σ,hNrawopen,hCNraw,hNrawclosure,hσ,hbottomσ,hTube⟩ :=
      box_top_tube hn p hp d s T hs hsT lo hi hCInterior hbox ε hε
    let N : Set (Space n) := Nraw ∩ W
    have hNopen : IsOpen N := hNrawopen.inter hWopen
    have hCN : C ⊆ N := fun x hx => ⟨hCNraw hx,hCW hx⟩
    have hNraw' : N ⊆ Nraw := inter_subset_left
    have hNclosureDomain : closure N ⊆ d.domain.carrier := by
      intro x hx
      exact hNrawclosure (closure_mono hNraw' hx)
    obtain ⟨η,hηsmooth,hηcompact,hηsupport,hη01,hηone⟩ :=
      Analysis.Internal.exists_smooth_compact_cutoff hCcompact hNopen hCN
    have hηnonneg (x : Space n) : 0 ≤ η x := (hη01 x).1
    have hηle (x : Space n) : η x ≤ 1 := (hη01 x).2
    have hηoneC (x : Space n) (hx : x ∈ C) : η x = 1 :=
      subset_of_mem_nhdsSet hηone hx
    have hηW : tsupport η ⊆ W := hηsupport.trans inter_subset_right
    have hηdomain : tsupport η ⊆ d.domain.carrier :=
      hηW.trans (subset_closure.trans hWclosure)
    have hηint : Integrable η volume := hηsmooth.continuous.integrable_of_hasCompactSupport hηcompact
    have hηzero (x : Space n) (hx : x ∉ W) : η x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hx (hηW hs))
    have hηintBound : (∫ x, η x) ≤ (volume (closure W)).toReal := by
      have hconst : IntegrableOn (fun _ : Space n => (1 : ℝ)) W :=
        integrableOn_const
          (hWcompact.isBounded.subset subset_closure).measure_lt_top.ne
      have hmono := integral_mono_ae hηint.restrict hconst
        (ae_of_all _ hηle)
      calc
        _ = ∫ x in W, η x := (setIntegral_eq_integral_of_forall_compl_eq_zero hηzero).symm
        _ ≤ ∫ _x in W, (1 : ℝ) := hmono
        _ = (volume W).toReal := by simp [integral_const, measureReal_def]
        _ ≤ (volume (closure W)).toReal := by
          apply ENNReal.toReal_mono hWcompact.measure_lt_top.ne
          exact measure_mono subset_closure
    let hseq : ℕ → ℝ := fun k => (σ/4) * (1 / ((k:ℝ)+1))
    have hseqpos (k : ℕ) : 0 < hseq k := by
      dsimp [hseq]
      positivity
    have hseqsmall (k : ℕ) : 2*hseq k < σ := by
      have hk : (1:ℝ) ≤ (k:ℝ)+1 := by
        exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))
      have hdiv : 1 / ((k:ℝ)+1) ≤ 1 := (div_le_one (by linarith)).2 hk
      dsimp [hseq]
      nlinarith [hσ]
    have hseqtendsto : Tendsto hseq atTop (𝓝 0) := by
      simpa only [hseq, mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (σ/4))
    let θ : ℕ → ℝ → ℝ := fun k => Classical.choose (hcut (hseq k) (hseqpos k))
    have hθdata (k : ℕ) :
        ContDiff ℝ (⊤ : ℕ∞) (θ k) ∧ HasCompactSupport (θ k) ∧
        tsupport (θ k) ⊆ Ioo (T-2*hseq k) (T+2*hseq k) ∧
        (∀ t ∈ Icc (T-hseq k) (T+hseq k), θ k t = 1) ∧
        (∀ t, 0 ≤ θ k t ∧ θ k t ≤ 1) ∧
        (∀ t, |deriv (θ k) t| ≤ B/(hseq k)) ∧
        (∫ t, deriv (θ k) t) = 0 := by
      dsimp [θ]
      exact Classical.choose_spec (hcut (hseq k) (hseqpos k))
    have hθsupportTube (k : ℕ) : tsupport (θ k) ⊆ Ioo (T-σ) (T+σ) := by
      intro t ht
      have ht' := hθdata k |>.2.2.1 ht
      constructor <;> linarith [hseqsmall k, ht'.1, ht'.2]
    have hθbottom (k : ℕ) : tsupport (θ k) ⊆ Ioi d.bottom := by
      intro t ht
      have ht' := hθsupportTube k ht
      exact hbottomσ.trans ht'.1
    have hθzero (k : ℕ) (t : ℝ) (hfar : 2*hseq k ≤ |t-T|) : θ k t = 0 := by
      by_contra hne
      have ht := hθdata k |>.2.2.1 (subset_tsupport (θ k) hne)
      have hnear : |t-T| < 2*hseq k := by
        rw [abs_lt]
        constructor <;> linarith [ht.1,ht.2]
      linarith
    have hθbound (k : ℕ) (t : ℝ) : ‖θ k t‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hθdata k |>.2.2.2.2.1 t).1]
      exact (hθdata k |>.2.2.2.2.1 t).2
    have hslicetime : volume.restrict (Ioo (T-σ) (T+σ)) {T} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton T)]
      apply le_antisymm
      · calc
          volume ({T} ∩ Ioo (T-σ) (T+σ)) ≤ volume ({T} : Set ℝ) :=
            measure_mono Set.inter_subset_left
          _ = 0 := MeasureTheory.NullSingletonClass.measure_singleton (μ := volume) T
      · exact zero_le
    let μcyl : Measure (Space n × ℝ) :=
      Equation.LocalEnergy.Weak.cylinderMeasure W (T-σ) (T+σ)
    have hslice : μcyl {z : Space n × ℝ | z.2 = T} = 0 := by
      have hset : {z : Space n × ℝ | z.2 = T} = Set.univ ×ˢ ({T} : Set ℝ) := by
        ext z
        simp
      change ((volume.restrict W).prod (volume.restrict (Ioo (T-σ) (T+σ))))
        {z : Space n × ℝ | z.2 = T} = 0
      rw [hset, Measure.prod_prod, hslicetime]
      simp
    have hlr : T-σ < T+σ := by linarith [hσ]
    have hclosureV :
        closure (PParabolic.spaceTimeCylinder W (T-σ) (T+σ)) =
          closure W ×ˢ Icc (T-σ) (T+σ) := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo (ne_of_lt hlr)]
    have hVcompact : IsCompact (closure (PParabolic.spaceTimeCylinder W (T-σ) (T+σ))) := by
      rw [hclosureV]
      exact hWcompact.prod isCompact_Icc
    have hVsubset : closure (PParabolic.spaceTimeCylinder W (T-σ) (T+σ)) ⊆ U := by
      rw [hclosureV]
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      change x ∈ d.domain.carrier ∧ d.bottom < t
      exact ⟨hWclosure hx, hbottomσ.trans_le ht.1⟩
    have hE := hG.2 W hWopen (T-σ) (T+σ) hlr hVcompact hVsubset
    have hgradη : MemLp
        (fun z : Space n × ℝ => FunctionSpaces.smoothSpatialGradient η z.1)
        p.q μcyl := by
      simpa only [μcyl, Equation.LocalEnergy.Weak.cylinderMeasure,
        Measure.volume_eq_prod] using
        (FunctionSpaces.Internal.memLp_smoothSpatialGradient p hηsmooth hηcompact).comp_fst
          (volume.restrict (Ioo (T-σ) (T+σ)))
    have hfluxInt : Integrable
        (fun z : Space n × ℝ => inner ℝ (Equation.pFlux p (G z))
          (FunctionSpaces.smoothSpatialGradient η z.1)) μcyl :=
      Equation.Internal.integrable_pFlux_inner p hE.gradient_memLp hgradη
    have hθmeas (k : ℕ) : AEStronglyMeasurable
        (fun z : Space n × ℝ => θ k z.2) μcyl :=
      ((hθdata k).1.continuous.comp continuous_snd).aestronglyMeasurable
    have hfluxlimCyl := box_dominated_shrinking_time_factor μcyl Prod.snd T
      (fun z : Space n × ℝ => inner ℝ (Equation.pFlux p (G z))
        (FunctionSpaces.smoothSpatialGradient η z.1)) hfluxInt hseq hseqtendsto
      θ hθmeas hθbound hθzero hslice
    let V : Set (Space n × ℝ) := W ×ˢ Ioo (T-σ) (T+σ)
    have hVsubsetU : V ⊆ U := by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      exact ⟨hWclosure (subset_closure hx), hbottomσ.trans ht.1⟩
    have hfluxzeroV (k : ℕ) (z : Space n × ℝ) (hz : z ∉ V) :
        θ k z.2 * inner ℝ (Equation.pFlux p (G z))
          (FunctionSpaces.smoothSpatialGradient η z.1) = 0 := by
      by_cases hx : z.1 ∈ W
      · have ht : z.2 ∉ Ioo (T-σ) (T+σ) := by
          intro ht
          exact hz ⟨hx,ht⟩
        have ht' : z.2 ∉ tsupport (θ k) := fun hs => ht (hθsupportTube k hs)
        have hθz : θ k z.2 = 0 :=
          image_eq_zero_of_notMem_tsupport ht'
        rw [hθz, zero_mul]
      · have hgrad : FunctionSpaces.smoothSpatialGradient η z.1 = 0 := by
          apply PiLp.ext
          intro i
          change fderiv ℝ η z.1 (FunctionSpaces.Internal.basisVec i) = 0
          rw [fderiv_of_notMem_tsupport ℝ
            (fun hs => hx (hηW hs)), zero_apply]
        rw [hgrad, inner_zero_right, mul_zero]
    have hfluxzeroU (k : ℕ) (z : Space n × ℝ) (hz : z ∉ U) :
        θ k z.2 * inner ℝ (Equation.pFlux p (G z))
          (FunctionSpaces.smoothSpatialGradient η z.1) = 0 :=
      hfluxzeroV k z (fun hzV => hz (hVsubsetU hzV))
    have hfluxEq (k : ℕ) :
        (∫ z in U, θ k z.2 * inner ℝ (Equation.pFlux p (G z))
          (FunctionSpaces.smoothSpatialGradient η z.1)) =
        ∫ z, θ k z.2 * inner ℝ (Equation.pFlux p (G z))
          (FunctionSpaces.smoothSpatialGradient η z.1) ∂μcyl := by
      calc
        _ = ∫ z, θ k z.2 * inner ℝ (Equation.pFlux p (G z))
            (FunctionSpaces.smoothSpatialGradient η z.1) :=
          setIntegral_eq_integral_of_forall_compl_eq_zero (hfluxzeroU k)
        _ = ∫ z in V, θ k z.2 * inner ℝ (Equation.pFlux p (G z))
            (FunctionSpaces.smoothSpatialGradient η z.1) :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero (hfluxzeroV k)).symm
        _ = _ := by
          dsimp only [μcyl, Equation.LocalEnergy.Weak.cylinderMeasure,
            V, PParabolic.spaceTimeCylinder]
          rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hfluxlim : Tendsto (fun k =>
        ∫ z in U, θ k z.2 * inner ℝ (Equation.pFlux p (G z))
          (FunctionSpaces.smoothSpatialGradient η z.1)) atTop (𝓝 0) := by
      convert hfluxlimCyl using 1
      funext k
      exact hfluxEq k
    have hηN : tsupport η ⊆ N := hηsupport
    have hηD : tsupport η ⊆ d.domain.carrier := hηdomain
    have hmeasureTerm (k : ℕ) : Integrable
        (fun z : U => η z.val.1 * θ k z.val.2) μ := by
      have hi := @PParabolic.Capacity.Internal.Necessity.box_contact_product_test_from_riesz_representation_open
        n p d.domain.carrier d.bottom u G μ hμloc hrepresentation η (θ k)
        hηsmooth hηcompact hηD (hθdata k).1 (hθdata k).2.1 (hθbottom k)
        (PParabolic.Capacity.Internal.Necessity.box_contact_time_test_integrable_open
          U u d.height hPmeas hPbound η (θ k) hηsmooth hηcompact
          (hθdata k).1 (hθdata k).2.1)
      exact hi.1
    have hζ0 (k : ℕ) (z : U) : 0 ≤ η z.val.1 * θ k z.val.2 :=
      mul_nonneg (hηnonneg z.val.1) ((hθdata k).2.2.2.2.1 z.val.2).1
    have hζK (k : ℕ) (z : U) (hz : z ∈ K) : η z.val.1 * θ k z.val.2 = 1 := by
      rcases hz with ⟨hx,ht⟩
      have hηx := hηoneC z.val.1 hx
      have hTplateau : T ∈ Icc (T-hseq k) (T+hseq k) := by
        constructor <;> linarith [hseqpos k]
      have hθT := (hθdata k).2.2.2.1 T hTplateau
      rw [ht, hηx, hθT, one_mul]
    have hidentity (k : ℕ) :
        (∫ z : U, η z.val.1 * θ k z.val.2 ∂μ) =
          -(∫ z in U, u z * (η z.1 * deriv (θ k) z.2)) +
            ∫ z in U, θ k z.2 * inner ℝ (Equation.pFlux p (G z))
              (FunctionSpaces.smoothSpatialGradient η z.1) := by
      have hi := @PParabolic.Capacity.Internal.Necessity.box_contact_product_test_from_riesz_representation_open
        n p d.domain.carrier d.bottom u G μ hμloc hrepresentation η (θ k)
        hηsmooth hηcompact hηD (hθdata k).1 (hθdata k).2.1 (hθbottom k)
        (PParabolic.Capacity.Internal.Necessity.box_contact_time_test_integrable_open
          U u d.height hPmeas hPbound η (θ k) hηsmooth hηcompact
          (hθdata k).1 (hθdata k).2.1)
      exact hi.2.2
    have htimeBound (k : ℕ) :
        |∫ z in U, u z * (η z.1 * deriv (θ k) z.2)| ≤
          4*B*ε*(∫ x, η x) := by
      have hint := PParabolic.Capacity.Internal.Necessity.box_contact_time_test_integrable_open
        U u d.height hPmeas hPbound η (θ k) hηsmooth hηcompact
        (hθdata k).1 (hθdata k).2.1
      have hclose : ∀ z ∈ U, η z.1 ≠ 0 → deriv (θ k) z.2 ≠ 0 →
          |u z-d.height| ≤ ε := by
        intro z hz he hderiv
        have hx : z.1 ∈ N := hηN (subset_tsupport η he)
        have htimeSupport : z.2 ∈ tsupport (deriv (θ k)) :=
          subset_tsupport (deriv (θ k)) hderiv
        have htimeNear : z.2 ∈ Ioo (T-σ) (T+σ) := by
          have ht := hθdata k |>.2.2.1 (tsupport_deriv_subset htimeSupport)
          constructor <;> linarith [hseqsmall k, ht.1, ht.2]
        let zz : GeneralReference.continuation d.domain d.bottom := ⟨z,hz⟩
        have hlowE := (hTube zz hx.1 htimeNear).1
        have hlow : d.height-ε ≤ u z := by
          have huBal' : (u z : EReal) =
              GeneralReference.balayage p d.domain d.bottom
                (GeneralReference.compactObstacle d) zz := by
            simpa [zz] using huBal zz
          apply EReal.coe_le_coe_iff.mp
          exact hlowE.trans (le_of_eq huBal'.symm)
        have hup := huBound z hz
        apply abs_le.mpr
        constructor <;> linarith
      exact box_time_integral_bound d.domain.carrier hDopen d.bottom T
        d.height ε (hseq k) B η (θ k) u hηsmooth hηcompact hηD hηnonneg
        (hθdata k).1 (hθdata k).2.1 (hθbottom k) (hseqpos k) hε.le
        (hθdata k).2.2.1 (hθdata k).2.2.2.2.2.1 hint hclose
    have hboundK := box_measure_bound_from_cutoffs μ K hKmeas
      (4*B*ε*(∫ x, η x)) (fun k z => η z.val.1 * θ k z.val.2)
      (fun k => ∫ z in U, u z * (η z.1 * deriv (θ k) z.2))
      (fun k => ∫ z in U, θ k z.2 * inner ℝ (Equation.pFlux p (G z))
        (FunctionSpaces.smoothSpatialGradient η z.1))
      hζ0 hζK hmeasureTerm hidentity htimeBound hfluxlim
    have hcoef : 4*B*ε*(∫ x, η x) ≤ 4*B*ε*(volume (closure W)).toReal := by
      have hmul : 0 ≤ 4*B*ε := by positivity
      exact mul_le_mul_of_nonneg_left hηintBound hmul
    have hcoef' : 4*B*ε*(∫ x, η x) ≤
        (4*B*(volume (closure W)).toReal)*ε := by
      calc
        _ ≤ 4*B*ε*(volume (closure W)).toReal := hcoef
        _ = (4*B*(volume (closure W)).toReal)*ε := by ring
    exact hboundK.trans (ENNReal.ofReal_le_ofReal hcoef')
  have hA : 0 ≤ 4*B*(volume (closure W)).toReal := by positivity
  have hzero := box_uniform_linear_bound_zero (μ K)
    (4*B*(volume (closure W)).toReal)
    hA hmeasureBound
  change GeneralReference.continuationMeasure hn p (Or.inr hp) d
    (Subtype.val ⁻¹' (C ×ˢ ({T} : Set ℝ))) = 0
  exact hzero

private theorem box_family_tube {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j))) :
    ∀ j ε, 0 < ε → ∃ N₀ : Set (Space n), ∃ σ : ℝ,
      IsOpen N₀ ∧
      Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ⊆ N₀ ∧
      closure N₀ ⊆ d.domain.carrier ∧
      0 < σ ∧ d.bottom < T j - σ ∧
      ∀ (z : GeneralReference.continuation d.domain d.bottom),
        z.val.1 ∈ N₀ → z.val.2 ∈ Ioo (T j - σ) (T j + σ) →
        ((d.height - ε : ℝ) : EReal) ≤
          GeneralReference.balayage p d.domain d.bottom
            (GeneralReference.compactObstacle d) z ∧
        GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z ≤ (d.height : EReal) := by
  intro j ε hε
  have hbox :
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j)) ⊆
        d.compactSet := by
    intro y hy
    rw [hK]
    exact Set.mem_iUnion.mpr ⟨j, hy⟩
  obtain ⟨x, hx⟩ := hInterior j
  have hs : d.bottom < s j := by
    have hzK : (x, s j) ∈ d.compactSet :=
      hbox ⟨interior_subset hx, ⟨le_rfl, (hst j).le⟩⟩
    exact (d.subset hzK).2.1
  exact box_top_tube hn p hp d (s j) (T j) hs (hst j)
    (lo j) (hi j) (hInterior j) hbox ε hε

private theorem box_family_contact {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j))) :
    ∀ j (z : GeneralReference.continuation d.domain d.bottom),
      z.val ∈ Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ
        Ioc (s j) (T j) →
      GeneralReference.balayage p d.domain d.bottom
        (GeneralReference.compactObstacle d) z = (d.height : EReal) := by
  intro j z hz
  have hpre : d.bottom < s j := by
    obtain ⟨x, hx⟩ := hInterior j
    have hbox :
        (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j)) ⊆
          d.compactSet := by
      intro y hy
      rw [hK]
      exact Set.mem_iUnion.mpr ⟨j, hy⟩
    have hzK : (x, s j) ∈ d.compactSet :=
      hbox ⟨interior_subset hx, ⟨le_rfl, (hst j).le⟩⟩
    exact (d.subset hzK).2.1
  rcases hz with ⟨hx, ht⟩
  by_cases httop : z.val.2 < T j
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcontact, _⟩ :=
      box_pre_top hn p hp d (s j) (T j) hpre (hst j)
        (lo j) (hi j) (hInterior j) (by
          intro y hy
          rw [hK]
          exact Set.mem_iUnion.mpr ⟨j, hy⟩)
    exact hcontact z ⟨hx, ⟨ht.1, httop⟩⟩
  · have htime : z.val.2 = T j := le_antisymm ht.2 (le_of_not_gt httop)
    have hupper := PParabolic.GeneralReference.balayage_le_height_of_compactObstacle hn p hp d z
    have hbottom := PParabolic.GeneralReference.balayage_nonneg_of_compactObstacle hn p hp d z
    have htop :
        GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top d.height) hupper
    have hbot :
        GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z ≠ ⊥ :=
      ne_of_gt ((EReal.bot_lt_coe (0 : ℝ)).trans_le hbottom)
    have hreal :
        ((GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z).toReal : EReal) =
          GeneralReference.balayage p d.domain d.bottom
            (GeneralReference.compactObstacle d) z :=
      EReal.coe_toReal htop hbot
    have hheight : (d.height : EReal) ≤
        GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z := by
      by_contra hnot
      have hlt := lt_of_not_ge hnot
      have hrealLt : (GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z).toReal < d.height := by
        exact EReal.coe_lt_coe_iff.mp (by simpa [hreal] using hlt)
      let ε : ℝ := (d.height -
        (GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z).toReal) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨N₀, σ, hNopen, hCN, hNclosure, hσ, hbottomσ, hTube⟩ :=
        box_family_tube hn p hp d lo hi s T hInterior hst hK j ε hε
      have hTtube : T j ∈ Ioo (T j - σ) (T j + σ) := by
        constructor <;> linarith
      have hztube : z.val.2 ∈ Ioo (T j - σ) (T j + σ) := by
        rw [htime]
        exact hTtube
      have hlow := (hTube z (hCN hx) hztube).1
      have hrealLow : d.height - ε ≤
          (GeneralReference.balayage p d.domain d.bottom
            (GeneralReference.compactObstacle d) z).toReal := by
        exact EReal.coe_le_coe_iff.mp (by simpa [hreal] using hlow)
      dsimp [ε] at hrealLow
      linarith
    exact le_antisymm hupper hheight

/-- For the one fixed
finite-box-union datum, prove contact through every box's top face, a two-sided
top tube on a compactly contained neighborhood, and zero continuation Riesz
mass on each top slice. Overlapping boxes retain the same potential and measure. -/
theorem box_contact {n N : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val)
    (d : GeneralReference.CapacityDatum n)
    (lo hi : Fin N → Space n) (s T : Fin N → ℝ)
    (hInterior : ∀ j,
      (interior (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)))).Nonempty)
    (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j))) :
    let C : Fin N → Set (Space n) := fun j =>
      Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i))
    let μ := GeneralReference.continuationMeasure hn p (Or.inr hp) d
    (∀ j (z : GeneralReference.continuation d.domain d.bottom),
      z.val ∈ C j ×ˢ Ioc (s j) (T j) →
      GeneralReference.balayage p d.domain d.bottom
        (GeneralReference.compactObstacle d) z = (d.height : EReal)) ∧
    (∀ j ε, 0 < ε → ∃ N₀ : Set (Space n), ∃ σ : ℝ,
      IsOpen N₀ ∧ C j ⊆ N₀ ∧ closure N₀ ⊆ d.domain.carrier ∧
      0 < σ ∧ d.bottom < T j - σ ∧
      ∀ (z : GeneralReference.continuation d.domain d.bottom),
        z.val.1 ∈ N₀ → z.val.2 ∈ Ioo (T j - σ) (T j + σ) →
        ((d.height - ε : ℝ) : EReal) ≤
          GeneralReference.balayage p d.domain d.bottom
            (GeneralReference.compactObstacle d) z ∧
        GeneralReference.balayage p d.domain d.bottom
          (GeneralReference.compactObstacle d) z ≤ (d.height : EReal)) ∧
    (∀ j, μ (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0) := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact box_family_contact hn p hp d lo hi s T hInterior hst hK
  · exact box_family_tube hn p hp d lo hi s T hInterior hst hK
  · intro j
    have hbox :
        (Set.pi Set.univ (fun i : Fin n => Icc (lo j i) (hi j i)) ×ˢ Icc (s j) (T j)) ⊆
          d.compactSet := by
      intro y hy
      rw [hK]
      exact Set.mem_iUnion.mpr ⟨j, hy⟩
    obtain ⟨x,hx⟩ := hInterior j
    have hs : d.bottom < s j := by
      have hxK : (x,s j) ∈ d.compactSet :=
        hbox ⟨interior_subset hx, ⟨le_rfl,(hst j).le⟩⟩
      exact (d.subset hxK).2.1
    exact box_top_slice_mass_zero hn p hp d (s j) (T j)
      hs (hst j) (lo j) (hi j) (hInterior j) hbox

end PParabolic.Internal.TierC.ExistsParabolicCapacityHeightComparison

end
