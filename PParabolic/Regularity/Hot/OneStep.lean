/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.IntrinsicOneStepReduction
public import PParabolic.Regularity.Degenerate.SeparatorNegativeMoments
public import PParabolic.Regularity.Degenerate.ExponentialSupersolutionTransport
public import PParabolic.Regularity.Degenerate.LogarithmicBandsReceiver
public import PParabolic.Regularity.Degenerate.GeneralPositiveSetExpansion
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Analysis.Standard.Measure
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.Analysis.PositivePartEnergy
public import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
public import PParabolic.Regularity.Degenerate.SourceEnergyData
import PParabolic.Equation.Weak.Trace.Profile
import PParabolic.Regularity.Power.Extension
import PParabolic.Regularity.Nonlinear.Time.FullEnergy
public import PParabolic.Equation.Evolution.PositiveDifferenceTestDensity
public import PParabolic.Equation.Weak.JointTest
import PParabolic.Equation.Evolution.TruncationDissipativity
import PParabolic.Equation.Weak.Trace.LocalPath
import PParabolic.FunctionSpaces.Sobolev.Multiplier.PowerCutoff
import PParabolic.Regularity.Caccioppoli.Integrability
import PParabolic.Equation.Operator.FluxLpContinuity
import PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Regularity.Power.LipschitzCaccioppoliSource
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.NonnegativeDensity
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevZeroTrace
public import PParabolic.Equation.Scaling.Equation
public import PParabolic.Equation.Scaling.Energy
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Hot
end Wiener.LocalEnergy.Hot
namespace Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace
end Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Raw
end Wiener.LocalEnergy.Weak.Raw
namespace Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn
end Wiener.LocalEnergy.Weak.Raw.IsWeakSupersolutionOn

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Hot

@[expose] def _root_.PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (s T : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) : Prop :=
  PParabolic.IsWeakSupersolutionWith p ({x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo s T) u G ∧
  (∃ M : ℝ, ∀ᵐ z ∂volume.restrict ({x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo s T),
    0 ≤ u z ∧ u z ≤ M) ∧
  (∀ (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D),
    closure D ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x < 8} →
    ∀ a b : ℝ, s < a → a < b → b < T →
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          (∫ x, u (x,t.val) * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) * deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b)) ∧
  ∀ R : ℝ, 0 < R → R < 8 → ∀ t ∈ Ico s T,
    MemLp (fun x => u (x,t)) 2 (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength x < R}) ∧
    Tendsto (fun τ : ℝ => eLpNorm (fun x => u (x,τ)-u (x,t)) 2
      (volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength x < R})) (𝓝[Ico s T] t) (𝓝 0)

/-- The literal safe loss is positive, at most one half, and strictly below
its original positive level. Its base-two decay exponent is positive. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.safe_loss_constants (μo : ℝ) (hμo : 0 < μo) :
    0 < (1/2:ℝ)*min μo 1 ∧ (1/2:ℝ)*min μo 1 ≤ 1/2 ∧
    (1/2:ℝ)*min μo 1 < μo ∧
    0 < -Real.log ((1/2:ℝ)*min μo 1) / Real.log 2 := by
  have hm : 0 < min μo 1 := lt_min hμo zero_lt_one
  have hh : 0 < (1/2:ℝ)*min μo 1 := mul_pos (by norm_num) hm
  have hle : (1/2:ℝ)*min μo 1 ≤ 1/2 := by
    have h := min_le_right μo 1
    linarith only [h]
  have hlt : (1/2:ℝ)*min μo 1 < μo := by
    have h := min_le_left μo 1
    linarith only [h, hμo]
  refine ⟨hh, hle, hlt, ?_⟩
  exact div_pos (neg_pos.mpr (Real.log_neg hh (by linarith only [hle])))
    (Real.log_pos (by norm_num))

/-- Passing to the safe loss gives a strict seed at any positive height. -/
private theorem safe_loss_strict_seed (μo N v : ℝ) (hμo : 0 < μo) (hN : 0 < N)
    (hv : μo*N ≤ v) : (1/2:ℝ)*min μo 1*N < v := by
  exact (mul_lt_mul_of_pos_right (PParabolic.Regularity.Internal.LocalEnergy.Hot.safe_loss_constants μo hμo).2.2.1 hN).trans_le hv

/-- Scalar part of the separating function used in the persistence estimate. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.separator_profile_bounds (L u φ : ℝ) (hL : 0 < L)
    (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    0 ≤ φ*(1-min 1 (2*max (L-u) 0/L)) ∧
    φ*(1-min 1 (2*max (L-u) 0/L)) ≤ 1 := by
  have hz : 0 ≤ 2*max (L-u) 0/L := div_nonneg (by positivity) hL.le
  have hb : 0 ≤ 1-min 1 (2*max (L-u) 0/L) := sub_nonneg.mpr (min_le_left _ _)
  have ht : 1-min 1 (2*max (L-u) 0/L) ≤ 1 := by
    have hm := le_min (show (0:ℝ) ≤ 1 by norm_num) hz
    linarith only [hm]
  exact ⟨mul_nonneg hφ0 hb, (mul_le_mul hφ1 ht hb (by norm_num)).trans_eq (one_mul 1)⟩

/-- At the high level the separating profile is precisely its spatial cutoff. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.separator_profile_high (L u φ : ℝ) (hu : L ≤ u) :
    φ*(1-min 1 (2*max (L-u) 0/L)) = φ := by
  rw [max_eq_right (sub_nonpos.mpr hu)]
  simp only [mul_zero, zero_div, min_eq_right (show (0:ℝ) ≤ 1 by norm_num),
    sub_zero, mul_one]

/-- At the lower level the separating profile vanishes. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.separator_profile_low (L u φ : ℝ) (hL : 0 < L) (hu : u ≤ L/2) :
    φ*(1-min 1 (2*max (L-u) 0/L)) = 0 := by
  have hmax := le_max_left (L-u) 0
  have hratio : 1 ≤ 2*max (L-u) 0/L := (le_div_iff₀ hL).mpr (by linarith only [hu,hmax])
  rw [min_eq_left hratio, sub_self, mul_zero]

/-- The decay-removal coefficient is fixed solely from p and c1. -/
private theorem exists_decay_removal_coefficient (p c1 : ℝ) (hp : 2 < p) (hc : 0 < c1) :
    ∃ κ : ℝ, 0 < κ ∧ κ*(p-2) = c1 := by
  refine ⟨c1/(p-2), div_pos hc (sub_pos.mpr hp), ?_⟩
  exact div_mul_cancel₀ c1 (sub_pos.mpr hp).ne'

/-- Exact derivative of the inverse exponential time change. -/
private theorem inverse_exponential_time_derivative (a N p s : ℝ) (ha : 0 < a) (hN : 0 < N) :
    HasDerivAt (fun s : ℝ => (Real.exp (a*s)-1)/(a*N^(p-2)))
      (N^(2-p)*Real.exp (a*s)) s := by
  have hd := (((hasDerivAt_id s).const_mul a).exp.sub_const 1).div_const (a*N^(p-2))
  dsimp only [id_eq] at hd
  convert! hd using 1
  rw [show 2-p = -(p-2) by ring, Real.rpow_neg hN.le]
  field_simp

/-- The exponential time change is inverse to its stated logarithmic map. -/
private theorem exponential_time_log_inverse (a N p s : ℝ) (ha : 0 < a) (hN : 0 < N) :
    Real.log (1+a*N^(p-2)*((Real.exp (a*s)-1)/(a*N^(p-2))))/a = s := by
  have hn : a*N^(p-2) ≠ 0 := (mul_pos ha (Real.rpow_pos_of_pos hN _)).ne'
  rw [mul_div_cancel₀ _ hn]
  rw [show 1+(Real.exp (a*s)-1) = Real.exp (a*s) by ring, Real.log_exp]
  exact mul_div_cancel_left₀ s ha.ne'

/-- The original decaying denominator is exactly the exponential after transport. -/
private theorem exponential_time_decay_balance (a N p s : ℝ) (ha : 0 < a) (hN : 0 < N) :
    1+a*N^(p-2)*((Real.exp (a*s)-1)/(a*N^(p-2))) = Real.exp (a*s) := by
  rw [mul_div_cancel₀ _ (mul_pos ha (Real.rpow_pos_of_pos hN _)).ne']
  ring

/-- The deterministic half-to-end receiver lies inside the inverse transformed slab. -/
private theorem deterministic_receiver_subset (S0 Qlo Qhi L : ℝ) (hL : 0 < L)
    (hplace : S0+Qlo ≤ (S0+Qhi)/2) :
    Ioo (L*(S0+Qhi)/2) (L*(S0+Qhi)) ⊆ Ioo (L*S0+L*Qlo) (L*S0+L*Qhi) := by
  intro t ht
  constructor
  · have h := mul_le_mul_of_nonneg_left hplace hL.le
    nlinarith only [h,ht.1]
  · nlinarith only [ht.2]

/-- Zero-safe regularization limit for the negative power. The target
uses extended powers, so a zero value has infinite negative power. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.negative_power_regularization_limit (u p : ℝ)
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun j => (ENNReal.ofReal (u+ρ j))^(2-p)) atTop
      (𝓝 ((ENNReal.ofReal u)^(2-p))) := by
  apply Filter.Tendsto.ennrpow_const
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (by simpa only [add_zero] using tendsto_const_nhds.add hρ)

/-- At a zero of the supersolution the rho-removed negative power is infinite. -/
private theorem negative_power_at_zero (p : ℝ) (hp : 2 < p) :
    (ENNReal.ofReal (0:ℝ))^(2-p) = ∞ := by
  rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (sub_neg.mpr hp)]

/-- Monotone rho removal on the actual measure, including zero values of u.
This supplies only the limit passage; the tested energy estimate is separate. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.negative_power_regularization_lintegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u w : α → ℝ) (p : ℝ) (hp : 2 < p)
    (hu : AEMeasurable u μ) (hw : AEMeasurable w μ) (hn : ∀ᵐ x ∂μ, 0 ≤ u x)
    (ρ : ℕ → ℝ) (hρpos : ∀ j, 0 < ρ j) (hρanti : Antitone ρ)
    (hρlim : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun j => ∫⁻ x, ENNReal.ofReal ((u x+ρ j)^(2-p))*ENNReal.ofReal (w x) ∂μ)
      atTop (𝓝 (∫⁻ x, (ENNReal.ofReal (u x))^(2-p)*ENNReal.ofReal (w x) ∂μ)) := by
  have heq (j : ℕ) :
      (fun x => ENNReal.ofReal ((u x+ρ j)^(2-p))*ENNReal.ofReal (w x)) =ᵐ[μ]
      (fun x => (ENNReal.ofReal (u x+ρ j))^(2-p)*ENNReal.ofReal (w x)) := by
    filter_upwards [hn] with x hx
    rw [ENNReal.ofReal_rpow_of_pos (add_pos_of_nonneg_of_pos hx (hρpos j))]
  have hi (j : ℕ) := lintegral_congr_ae (heq j)
  simp_rw [hi]
  apply lintegral_tendsto_of_tendsto_of_monotone
  · intro j
    exact ((hu.add_const (ρ j)).ennreal_ofReal.pow_const (2-p)).mul hw.ennreal_ofReal
  · filter_upwards [hn] with x hx
    intro i j hij
    apply mul_le_mul_of_nonneg_right _ bot_le
    rw [ENNReal.ofReal_rpow_of_pos (add_pos_of_nonneg_of_pos hx (hρpos i)),
      ENNReal.ofReal_rpow_of_pos (add_pos_of_nonneg_of_pos hx (hρpos j))]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
      (add_pos_of_nonneg_of_pos hx (hρpos j)) (by linarith only [hρanti hij]) (sub_neg.mpr hp).le)
  · exact ae_of_all _ (fun x =>
      (ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).continuousAt.tendsto.comp
        (PParabolic.Regularity.Internal.LocalEnergy.Hot.negative_power_regularization_limit (u x) p ρ hρlim))

/-- The band cylinder becomes exactly (0,5) before the point iteration. -/
private theorem normalized_band_time_window (ell τ : ℝ) (hell : 0 < ell) :
    2*ell+ell*τ ∈ Ioo (2*ell) (7*(2*ell)/2) ↔ τ ∈ Ioo 0 5 := by
  constructor
  · intro h
    constructor <;> nlinarith only [h.1,h.2,hell]
  · intro h
    constructor <;> nlinarith only [h.1,h.2,hell]

/-- The terminal backward receiver (4,5) is exactly the transformed positive slab. -/
private theorem normalized_receiver_time_window (ell τ : ℝ) (hell : 0 < ell) :
    2*ell+ell*τ ∈ Ioo (3*(2*ell)) (7*(2*ell)/2) ↔ τ ∈ Ioo 4 5 := by
  constructor
  · intro h
    constructor <;> nlinarith only [h.1,h.2,hell]
  · intro h
    constructor <;> nlinarith only [h.1,h.2,hell]

/-- The regularized negative-power test has the exact coercive derivative. -/
private theorem negative_power_test_derivative (u ρ p : ℝ) (hu : 0 < u+ρ) :
    HasDerivAt (fun v : ℝ => (v+ρ)^(1-p)) ((1-p)*(u+ρ)^(-p)) u := by
  have hd := ((hasDerivAt_id u).add_const ρ).rpow_const (p := 1-p) (Or.inl hu.ne')
  simpa only [id_eq, one_mul, show 1-p-1 = -p by ring] using hd

/-- The regularized time primitive differentiates to the negative-power test. -/
private theorem negative_power_primitive_derivative (u ρ p : ℝ) (hu : 0 < u+ρ) (hp : 2 < p) :
    HasDerivAt (fun v : ℝ => (v+ρ)^(2-p)/(2-p)) ((u+ρ)^(1-p)) u := by
  have hd := (((hasDerivAt_id u).add_const ρ).rpow_const
    (p := 2-p) (Or.inl hu.ne')).div_const (2-p)
  dsimp only [id_eq] at hd
  rw [one_mul, show 2-p-1 = 1-p by ring,
    mul_div_cancel_left₀ _ (sub_neg.mpr hp).ne] at hd
  exact hd


/-- Once the two exponential factors exceed their structural thresholds,
the terminal inverse-time value dominates twice the earlier one. -/
private theorem exponential_placement_of_thresholds (S a c T : ℝ) (ha : 0 < a)
    (hfirst : Real.log (a*S+1) ≤ 3*a*c*T) (hS : 0 ≤ S)
    (hgap : Real.log 3 ≤ a*c*T/2) :
    S+(Real.exp (3*a*c*T)-1)/a ≤ (S+(Real.exp (a*c*(7*T/2))-1)/a)/2 := by
  have hlow : a*S+1 ≤ Real.exp (3*a*c*T) := by
    rw [← Real.exp_log (by positivity : 0 < a*S+1)]
    exact Real.exp_le_exp.mpr hfirst
  have hthree : 3 ≤ Real.exp (a*c*T/2) := by
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 3)]
    exact Real.exp_le_exp.mpr hgap
  have he : Real.exp (a*c*(7*T/2)) = Real.exp (3*a*c*T)*Real.exp (a*c*T/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hm := mul_le_mul_of_nonneg_left hthree (Real.exp_pos (3*a*c*T)).le
  rw [← he] at hm
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  apply (mul_le_mul_iff_right₀ ha).mp
  field_simp
  ring_nf at hlow hm ⊢
  nlinarith only [hlow,hm]

/-- A threshold for deterministic placement exists before the band depth is chosen. -/
private theorem exists_exponential_placement_threshold (S a c : ℝ) (hS : 0 ≤ S)
    (ha : 0 < a) (hc : 0 < c) :
    ∃ B : ℝ, ∀ T : ℝ, B ≤ T →
      S+(Real.exp (3*a*c*T)-1)/a ≤ (S+(Real.exp (a*c*(7*T/2))-1)/a)/2 := by
  let B := max (Real.log (a*S+1)/(3*a*c)) (2*Real.log 3/(a*c))
  refine ⟨B, fun T hT => exponential_placement_of_thresholds S a c T ha ?_ hS ?_⟩
  · have ht := (le_max_left (Real.log (a*S+1)/(3*a*c)) (2*Real.log 3/(a*c))).trans hT
    simpa only [mul_comm T] using (div_le_iff₀ (by positivity : 0 < 3*a*c)).mp ht
  · have ht := (le_max_right (Real.log (a*S+1)/(3*a*c)) (2*Real.log 3/(a*c))).trans hT
    have hh := (div_le_iff₀ (mul_pos ha hc)).mp ht
    linarith only [hh]

/-- The source dyadic intrinsic band clocks tend to infinity for every p>2. -/
private theorem band_clock_tendsto_atTop (p : ℝ) (hp : 2 < p) :
    Tendsto (fun M : ℕ => (2:ℝ)^(1+(M:ℝ)*(p-2))) atTop atTop := by
  have hn : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hs := tendsto_atTop_add_const_left atTop 1 (hn.atTop_mul_const (sub_pos.mpr hp))
  exact (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp hs

/-- Deterministic half-to-end placement holds for all sufficiently deep bands. -/
private theorem band_clock_eventually_placed (S a c p : ℝ) (hS : 0 ≤ S)
    (ha : 0 < a) (hc : 0 < c) (hp : 2 < p) :
    ∀ᶠ M : ℕ in atTop,
      let T := (2:ℝ)^(1+(M:ℝ)*(p-2))
      S+(Real.exp (3*a*c*T)-1)/a ≤ (S+(Real.exp (a*c*(7*T/2))-1)/a)/2 := by
  obtain ⟨B,hB⟩ := exists_exponential_placement_threshold S a c hS ha hc
  exact ((band_clock_tendsto_atTop p hp).eventually_ge_atTop B).mono (fun M hM => hB _ hM)

/-- The low-measure band factor tends to zero, permitting any fixed De Giorgi threshold. -/
private theorem band_smallness_tendsto_zero (p C : ℝ) (hp : 2 < p) :
    Tendsto (fun M : ℕ => C*(M:ℝ)^(-(p-1)/p)) atTop (𝓝 0) := by
  have he : -(p-1)/p < 0 := div_neg_of_neg_of_pos (by linarith only [hp]) (by linarith only [hp])
  have ht0 : Tendsto (fun x : ℝ => x^(-(p-1)/p)) atTop (𝓝 0) := by
    simpa only [neg_neg] using (tendsto_rpow_neg_atTop (neg_pos.mpr he))
  have ht := ht0.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop)
  simpa only [Function.comp_apply, mul_zero] using ht.const_mul C

/-- The same band depth can meet smallness and the deterministic placement condition. -/
private theorem exists_band_depth_small_and_placed (S a c p C ε : ℝ) (hS : 0 ≤ S)
    (ha : 0 < a) (hc : 0 < c) (hp : 2 < p) (hε : 0 < ε) (M0 : ℕ) :
    ∃ M : ℕ, M0 ≤ M ∧ C*(M:ℝ)^(-(p-1)/p) < ε ∧
      let T := (2:ℝ)^(1+(M:ℝ)*(p-2))
      S+(Real.exp (3*a*c*T)-1)/a ≤ (S+(Real.exp (a*c*(7*T/2))-1)/a)/2 := by
  have hsmall := (band_smallness_tendsto_zero p C hp).eventually (gt_mem_nhds hε)
  have hplace := band_clock_eventually_placed S a c p hS ha hc hp
  exact (hsmall.and (hplace.and (eventually_ge_atTop M0))).exists.imp
    (fun M hM => ⟨hM.2.2,hM.1,hM.2.1⟩)

/-- Exact diffusion/time coefficient balance under the exponential transform. -/
private theorem exponential_transform_coefficient_balance (N κ p s : ℝ) (hN : 0 < N) :
    (N⁻¹*Real.exp (κ*s))*(N^(2-p)*Real.exp (κ*(p-2)*s)) =
      (N⁻¹*Real.exp (κ*s))^(p-1) := by
  rw [Real.mul_rpow (inv_nonneg.mpr hN.le) (Real.exp_pos _).le,
    Real.inv_rpow hN.le, ← Real.rpow_neg hN.le, ← Real.exp_mul,
    ← Real.rpow_neg_one N]
  calc
    _ = (N^(-1:ℝ)*N^(2-p))*(Real.exp (κ*s)*Real.exp (κ*(p-2)*s)) := by ring
    _ = N^((-1:ℝ)+(2-p))*Real.exp (κ*s+κ*(p-2)*s) := by
      rw [← Real.rpow_add hN, ← Real.exp_add]
    _ = _ := by congr 2 <;> ring

/-- Chebyshev for the zero-safe negative moment, on the actual spatial measure.
No moment bound or positive-set conclusion is assumed. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.negative_power_low_set_markov {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u : α → ℝ) (hu : AEMeasurable u μ)
    (p a : ℝ) (hp : 2 < p) :
    (ENNReal.ofReal a)^(2-p)*μ {x | u x ≤ a} ≤
      ∫⁻ x, (ENNReal.ofReal (u x))^(2-p) ∂μ := by
  have hf : AEMeasurable (fun x => (ENNReal.ofReal (u x))^(2-p)) μ :=
    hu.ennreal_ofReal.pow_const (2-p)
  have hs : {x | u x ≤ a} ⊆ {x | (ENNReal.ofReal a)^(2-p) ≤
      (ENNReal.ofReal (u x))^(2-p)} := by
    intro x hx
    change (ENNReal.ofReal a)^(2-p) ≤ (ENNReal.ofReal (u x))^(2-p)
    simp only [show 2-p = -(p-2) by ring, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.mpr
      (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) (sub_pos.mpr hp).le)
  exact (mul_le_mul_of_nonneg_left (measure_mono hs) bot_le).trans
    (mul_meas_ge_le_lintegral₀ hf ((ENNReal.ofReal a)^(2-p)))

/-- The Chebyshev threshold exponent is the source's reciprocal power. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.negative_power_chebyshev_threshold (D U p : ℝ) (hD : 0 < D)
    (hU : 0 < U) (hp : 2 < p) :
    ((2*D/U)^(-1/(p-2)))^(2-p) = 2*D/U := by
  rw [← Real.rpow_mul (by positivity : 0 ≤ 2*D/U)]
  have he : (-1/(p-2))*(2-p) = 1 := by
    calc
      _ = (p-2)/(p-2) := by ring
      _ = 1 := div_self (sub_pos.mpr hp).ne'
  rw [he, Real.rpow_one]

/-- Closed-order transfer for the original raw slices, using their actual L2
membership and norm continuity. This is independent of the PDE and p. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_closed_slice_lower_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (a b k : ℝ) (hab : a < b)
    (u : α × ℝ → ℝ)
    (hmem : ∀ t ∈ Icc a b, MemLp (fun x => u (x,t)) 2 μ)
    (htrace : ∀ t ∈ Icc a b,
      Tendsto (fun τ : ℝ => eLpNorm (fun x => u (x,τ)-u (x,t)) 2 μ)
        (𝓝[Icc a b] t) (𝓝 0))
    (horder : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ᵐ x ∂μ, k ≤ u (x,t)) :
    ∀ t ∈ Icc a b, ∀ᵐ x ∂μ, k ≤ u (x,t) := by
  let P : Icc a b → Lp ℝ 2 μ := fun t => (hmem t.val t.property).toLp (fun x => u (x,t.val))
  have hk : MemLp (fun _ : α => k) 2 μ := memLp_const k
  let K : Icc a b → Lp ℝ 2 μ := fun _ => hk.toLp (fun _ => k)
  have hP : Continuous P := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun τ : Icc a b => fun x => u (x,τ.val))
      (fun τ => hmem τ.val τ.property) (fun x => u (x,t.val)) (hmem t.val t.property)).mpr
    have ht : Tendsto (fun τ : Icc a b => τ.val) (𝓝 t) (𝓝[Icc a b] t.val) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨continuous_subtype_val.continuousAt, Eventually.of_forall (fun τ => τ.property)⟩
    exact (htrace t.val t.property).comp ht
  have hsub := (ae_restrict_iff_subtype measurableSet_Ioo).mp horder
  have hclass : ∀ᵐ t ∂(volume.comap (Subtype.val : Ioo a b → ℝ)),
      ∀ᵐ x ∂μ, K ⟨t.val,Ioo_subset_Icc_self t.property⟩ x ≤
        P ⟨t.val,Ioo_subset_Icc_self t.property⟩ x := by
    filter_upwards [hsub] with t ht
    filter_upwards [ht,hk.coeFn_toLp,
      (hmem t.val (Ioo_subset_Icc_self t.property)).coeFn_toLp] with x hx hK hPx
    change hk.toLp (fun _ => k) x ≤ (hmem t.val (Ioo_subset_Icc_self t.property)).toLp (fun x => u (x,t.val)) x
    rw [hK,hPx]
    exact hx
  have hall := PParabolic.Analysis.Internal.Analysis.order_closed_paths_of_ae hab K P continuous_const hP hclass
  intro t ht
  filter_upwards [hall ⟨t,ht⟩,hk.coeFn_toLp,(hmem t ht).coeFn_toLp] with x hx hK hPx
  change hk.toLp (fun _ => k) x ≤ (hmem t ht).toLp (fun x => u (x,t)) x at hx
  rwa [hK,hPx] at hx

/-- Every interior original slice inherits the a.e.-time bound. Endpoints are
localized strictly inside the available open slab; no future-top information is used. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_open_slice_lower_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (A B k : ℝ) (u : α × ℝ → ℝ)
    (hmem : ∀ t ∈ Ioo A B, MemLp (fun x => u (x,t)) 2 μ)
    (htrace : ∀ t ∈ Ioo A B,
      Tendsto (fun τ : ℝ => eLpNorm (fun x => u (x,τ)-u (x,t)) 2 μ)
        (𝓝[Ioo A B] t) (𝓝 0))
    (horder : ∀ᵐ t ∂volume.restrict (Ioo A B), ∀ᵐ x ∂μ, k ≤ u (x,t)) :
    ∀ t ∈ Ioo A B, ∀ᵐ x ∂μ, k ≤ u (x,t) := by
  intro t ht
  let a := (A+t)/2
  let b := (t+B)/2
  have hat : a < t := by dsimp only [a]; linarith only [ht.1]
  have htb : t < b := by dsimp only [b]; linarith only [ht.2]
  have hab : a < b := hat.trans htb
  have hsub : Icc a b ⊆ Ioo A B := by
    intro τ hτ
    constructor
    · dsimp only [a] at hτ
      linarith only [hτ.1,ht.1]
    · dsimp only [b] at hτ
      linarith only [hτ.2,ht.2]
  apply PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_closed_slice_lower_bound μ a b k hab u
    (fun τ hτ => hmem τ (hsub hτ))
    (fun τ hτ => (htrace τ (hsub hτ)).mono_left (nhdsWithin_mono _ hsub))
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Icc_self.trans hsub) horder)
    t ⟨hat.le,htb.le⟩

/-- A genuine one-sided strong trace has the source's normalized extended
Lebesgue average. No measurability or finite-real-integral convention is needed. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.right_average_of_strong_trace (f : ℝ → ℝ≥0∞)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ a in Ioo 0 h, f a)
      (𝓝[>] 0) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨d,hd,hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ENNReal.tendsto_nhds_zero.mp hf ε hε)
  filter_upwards [Ioo_mem_nhdsGT hd] with h hh
  calc
    _ ≤ ENNReal.ofReal h⁻¹*∫⁻ a in Ioo 0 h, ε := by
      apply mul_le_mul' le_rfl
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
      exact hsmall ⟨ha.1,ha.2.trans hh.2⟩
    _ = ε := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero]
      calc
        ENNReal.ofReal h⁻¹*(ε*ENNReal.ofReal h) =
            (ENNReal.ofReal h⁻¹*ENNReal.ofReal h)*ε := by ac_rfl
        _ = ε := by
          rw [← ENNReal.ofReal_mul (inv_pos.mpr hh.1).le,
            inv_mul_cancel₀ hh.1.ne',ENNReal.ofReal_one,one_mul]

/-- Approach an original energy time from the right without leaving its actual horizon. -/
private theorem time_right_into_energy_window (s T t : ℝ) (ht : t ∈ Ico s T) :
    Tendsto (fun h : ℝ => t+h) (𝓝[>] 0) (𝓝[Ico s T] t) := by
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa only [add_zero] using tendsto_const_nhds.add hid, ?_⟩
  filter_upwards [self_mem_nhdsWithin,hid.eventually (Iio_mem_nhds (sub_pos.mpr ht.2))] with h hh hsmall
  change 0 < h at hh
  constructor <;> linarith only [ht.1,hh,hsmall]

/-- Approach an interior original energy time from the left, with no post-top data. -/
private theorem time_left_into_energy_window (s T t : ℝ) (ht : t ∈ Ioo s T) :
    Tendsto (fun h : ℝ => t-h) (𝓝[>] 0) (𝓝[Ico s T] t) := by
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa only [sub_zero] using tendsto_const_nhds.sub hid, ?_⟩
  filter_upwards [self_mem_nhdsWithin,hid.eventually (Iio_mem_nhds (sub_pos.mpr ht.1))] with h hh hsmall
  change 0 < h at hh
  constructor <;> linarith only [ht.2,hh,hsmall]

/-- For the bounded energy trace in dimension at least two, the right L² Lebesgue slice is the
actual value at each time from the initial time up to the open terminal endpoint, restricted to
a centered ball of positive radius below eight. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.right_lebesgue_slice {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {s T : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G) (R t : ℝ) (hR : 0 < R) (hR8 : R < 8)
    (ht : t ∈ Ico s T) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R) u t 1 := by
  obtain ⟨hm,hl⟩ := hu.2.2.2 R hR hR8 t ht
  constructor
  · simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall,sub_zero] using hm
  · have hs := hl.comp (Wiener.LocalEnergy.Hot.time_right_into_energy_window s T t ht)
    have ha := PParabolic.Regularity.Internal.LocalEnergy.Hot.right_average_of_strong_trace _ hs
    simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall,sub_zero,one_mul,Function.comp_apply] using ha

/-- The left trace at an interior time is the literal source L2 Lebesgue slice. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.left_lebesgue_slice {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {s T : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G) (R t : ℝ) (hR : 0 < R) (hR8 : R < 8)
    (ht : t ∈ Ioo s T) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) R) u t (-1) := by
  obtain ⟨hm,hl⟩ := hu.2.2.2 R hR hR8 t ⟨ht.1.le,ht.2⟩
  constructor
  · simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall,sub_zero] using hm
  · have hs := hl.comp (Wiener.LocalEnergy.Hot.time_left_into_energy_window s T t ht)
    have ha := PParabolic.Regularity.Internal.LocalEnergy.Hot.right_average_of_strong_trace _ hs
    simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall,sub_zero,neg_one_mul,← sub_eq_add_neg,Function.comp_apply] using ha

/-- In dimension at least two and for p > 2, for bounded energy data and an initial fraction at
least δ strictly above N > 0 on the centered unit ball, a fraction at least δ/8 strictly exceeds
δ*N/8 at every time of the stated intrinsic window fitted in the energy interval. -/
private theorem exists_centered_positive_level_persistence (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s T N δ : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G → 0 < N → 0 < δ → δ < 1 → s < T →
      s+N^(2-p.val)*δ^(p.val+1)/C ≤ T →
      ENNReal.ofReal δ*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) 1) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) 1 ∧ N < u (x,s)} →
      ∀ τ ∈ Ioo s (s+N^(2-p.val)*δ^(p.val+1)/C),
        ENNReal.ofReal (δ/8)*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) 1) ≤
          volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) 1 ∧ δ*N/8 < u (x,τ)} := by
  obtain ⟨C,hC,hpersist⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_persistence_constant n hn p hp
  refine ⟨C,hC,?_⟩
  intro s T N δ u G hu hN hδ hδ1 hsT htop hseed τ hτ
  have hend : s+N^(2-p.val)*δ^(p.val+1)*(1:ℝ)^p.val/C =
      s+N^(2-p.val)*δ^(p.val+1)/C := by rw [Real.one_rpow,mul_one]
  apply hpersist 1 N δ s 0 (by norm_num) hN hδ hδ1.le
    ({x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo s T) u G
  · have hx : IsOpen {x : PParabolic.Space n | PParabolic.spatialLength x < 8} := PParabolic.Analysis.isOpen_euclideanBall 8
    exact hx.prod isOpen_Ioo
  · rw [hend]
    intro z hz
    constructor
    · have hzx : PParabolic.spatialLength z.1 < 2 := by
        simpa only [PParabolic.FunctionSpaces.quantitativePhysicalBall,sub_zero,mul_one,mem_ofPred_eq] using hz.1
      exact hzx.trans (by norm_num)
    · exact ⟨hz.2.1,hz.2.2.trans_le htop⟩
  · exact hu.1
  · exact hu.2.1.choose_spec.mono (fun _ hz => hz.1)
  · simpa only [mul_one] using (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.right_lebesgue_slice (hu := hu) (3/2) s (by norm_num) (by norm_num) ⟨le_rfl,hsT⟩)
  · exact hseed
  · rw [hend]
    exact hτ
  · have hτT : τ ∈ Ioo s T := ⟨hτ.1,hτ.2.trans_le htop⟩
    simpa only [mul_one] using (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.left_lebesgue_slice (hu := hu) (3/2) τ (by norm_num) (by norm_num) hτT)

/-- Every compact spatial subregion of the original open ambient ball has
an origin-centered trace buffer strictly below radius eight. -/
private theorem exists_compact_radial_trace_buffer {n : ℕ} (D : Set (PParabolic.Space n))
    (hD : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8) :
    ∃ R : ℝ, 0 < R ∧ R < 8 ∧ D ⊆ PParabolic.euclideanBall R := by
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  by_cases hne : (closure D).Nonempty
  · obtain ⟨x,hx,hmax⟩ := hD.exists_isMaxOn hne hc.continuousOn
    have hx8 : PParabolic.spatialLength x < 8 := hD8 hx
    let m := max (PParabolic.spatialLength x) 0
    have hm8 : m < 8 := max_lt hx8 (by norm_num)
    refine ⟨(m+8)/2, by dsimp only [m]; positivity, by linarith only [hm8], ?_⟩
    intro z hz
    have hzmax := hmax (subset_closure hz)
    have hzm : PParabolic.spatialLength z ≤ m := hzmax.trans (le_max_left _ _)
    change PParabolic.spatialLength z < (m+8)/2
    linarith only [hzm,hm8]
  · refine ⟨4,by norm_num,by norm_num,?_⟩
    intro z hz
    exact (hne ⟨z,subset_closure hz⟩).elim

/-- For bounded energy data in dimension at least two, the raw L² trace at any energy time before
the terminal endpoint restricts to each precompact subregion with closure contained in the
radius-eight ball. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {s T : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G) (D : Set (PParabolic.Space n))
    (hD : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (t : ℝ) (ht : t ∈ Ico s T) :
    MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      Tendsto (fun τ : ℝ => eLpNorm (fun x => u (x,τ)-u (x,t)) 2 (volume.restrict D))
        (𝓝[Ico s T] t) (𝓝 0) := by
  obtain ⟨R,hR,hR8,hsub⟩ := Wiener.LocalEnergy.Hot.exists_compact_radial_trace_buffer D hD hD8
  have hm : (volume : Measure (PParabolic.Space n)).restrict D ≤ volume.restrict (PParabolic.euclideanBall R) :=
    Measure.restrict_mono hsub le_rfl
  obtain ⟨hmem,hlim⟩ := hu.2.2.2 R hR hR8 t ht
  refine ⟨hmem.mono_measure hm,?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le)
  exact fun τ => eLpNorm_mono_measure (fun x => u (x,τ)-u (x,t)) hm

/-- Every compact spatial region carries the source right Lebesgue slice at
any prescribed original energy time. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.right_lebesgue_slice_on_compact
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G) (D : Set (PParabolic.Space n))
    (hD : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (t : ℝ) (ht : t ∈ Ico s T) : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t 1 := by
  obtain ⟨hm,hl⟩ := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) D hD hD8 t ht)
  refine ⟨hm,?_⟩
  simpa only [one_mul,Function.comp_apply] using
    PParabolic.Regularity.Internal.LocalEnergy.Hot.right_average_of_strong_trace _ (hl.comp (Wiener.LocalEnergy.Hot.time_right_into_energy_window s T t ht))

/-- Every compact spatial region carries the source left Lebesgue slice at
any interior original energy time. -/
private theorem HasBoundedEnergyTrace.left_lebesgue_slice_on_compact
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G) (D : Set (PParabolic.Space n))
    (hD : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (t : ℝ) (ht : t ∈ Ioo s T) : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t (-1) := by
  obtain ⟨hm,hl⟩ := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) D hD hD8 t ⟨ht.1.le,ht.2⟩)
  refine ⟨hm,?_⟩
  simpa only [neg_one_mul,← sub_eq_add_neg,Function.comp_apply] using
    PParabolic.Regularity.Internal.LocalEnergy.Hot.right_average_of_strong_trace _ (hl.comp (time_left_into_energy_window s T t ht))

/-- In dimension at least two and for p > 2, take bounded energy data on the radius-eight
carrier and a translated ball whose double lies inside it. A fraction at least δ strictly above
N > 0 on an admissible initial slice gives a fraction at least δ/8 strictly above δ*N/8 at every
later time of the prescribed intrinsic window fitted in the energy interval. -/
private theorem exists_positive_level_persistence_on_hot_carrier (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s T t r N δ : ℝ) (y : PParabolic.Space n)
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G → t ∈ Ico s T → 0 < r → 0 < N → 0 < δ → δ < 1 →
      PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r) ⊆ PParabolic.euclideanBall 8 →
      t+N^(2-p.val)*δ^(p.val+1)*r^p.val/C ≤ T →
      ENNReal.ofReal δ*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
        volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ N < u (x,t)} →
      ∀ τ ∈ Ioo t (t+N^(2-p.val)*δ^(p.val+1)*r^p.val/C),
        ENNReal.ofReal (δ/8)*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y r) ≤
          volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall y r ∧ δ*N/8 < u (x,τ)} := by
  obtain ⟨C,hC,hpersist⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_positive_level_persistence_constant n hn p hp
  refine ⟨C,hC,?_⟩
  intro s T t r N δ y u G hu ht hr hN hδ hδ1 hball htop hseed τ hτ
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall y (3*r/2)
  have hDc : IsCompact (closure D) := (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (3*r/2)).isCompact_closure
  have hD8 : closure D ⊆ PParabolic.euclideanBall 8 := by
    have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-y)) := by
      simp only [PParabolic.Analysis.spatialLength_eq_norm]
      exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
    have hclosed : closure D ⊆ {x | PParabolic.spatialLength (x-y) ≤ 3*r/2} :=
      closure_minimal (fun _ hx => (show PParabolic.spatialLength (_-y) < 3*r/2 from hx).le)
        (isClosed_le hlen continuous_const)
    intro x hx
    apply hball
    exact (hclosed hx).trans_lt (by linarith only [hr] : 3*r/2 < 2*r)
  apply hpersist r N δ t y hr hN hδ hδ1.le
    (PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo s T) u G ((PParabolic.Analysis.isOpen_euclideanBall 8).prod isOpen_Ioo)
  · intro z hz
    exact ⟨hball hz.1,⟨lt_of_le_of_lt ht.1 hz.2.1,hz.2.2.trans_le htop⟩⟩
  · exact hu.1
  · exact hu.2.1.choose_spec.mono (fun _ hz => hz.1)
  · exact (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.right_lebesgue_slice_on_compact (hu := hu) D hDc hD8 t ht)
  · exact hseed
  · exact hτ
  · exact (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.left_lebesgue_slice_on_compact (hu := hu) D hDc hD8 τ
      ⟨lt_of_le_of_lt ht.1 hτ.1,hτ.2.trans_le htop⟩)

/-- Product-a.e. order on a compact spatial region extends to EVERY original
energy slice in an interior slab, using the literal raw L2 paths and Fubini. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.lower_bound_every_slice_on_compact
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G) (D : Set (PParabolic.Space n))
    (hD : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (A B k : ℝ) (hwindow : Ioo A B ⊆ Ico s T)
    (horder : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo A B), k ≤ u z) :
    ∀ τ ∈ Ioo A B, ∀ᵐ x ∂volume.restrict D, k ≤ u (x,τ) := by
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (hD.isBounded.subset subset_closure).measure_lt_top.ne
  have hprod : ∀ᵐ z ∂μ.prod (volume.restrict (Ioo A B)), k ≤ u z := by
    simpa only [μ,Measure.prod_restrict,← Measure.volume_eq_prod] using horder
  apply PParabolic.Regularity.Internal.LocalEnergy.Hot.raw_open_slice_lower_bound μ A B k u
    (fun τ hτ => ((PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) D hD hD8 τ (hwindow hτ))).1)
    (fun τ hτ => ((PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) D hD hD8 τ (hwindow hτ))).2.mono_left
      (nhdsWithin_mono _ hwindow))
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hprod)

/-- The doubled receiver has a genuine compact closure inside the available
fourfold open ball, leaving the trace buffer required for every-slice transfer. -/
private theorem doubled_receiver_compact_inside {n : ℕ} (y : PParabolic.Space n) (r : ℝ) (hr : 0 < r)
    (hball : PParabolic.FunctionSpaces.quantitativePhysicalBall y (4*r) ⊆ PParabolic.euclideanBall 8) :
    IsCompact (closure (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r))) ∧
      closure (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r)) ⊆ PParabolic.euclideanBall 8 := by
  refine ⟨(PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (2*r)).isCompact_closure,?_⟩
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-y)) := by
    simp only [PParabolic.Analysis.spatialLength_eq_norm]
    exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
  have hcl : closure (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r)) ⊆
      {x | PParabolic.spatialLength (x-y) ≤ 2*r} :=
    closure_minimal (fun _ hx => (show PParabolic.spatialLength (_-y) < 2*r from hx).le)
      (isClosed_le hlen continuous_const)
  exact fun x hx => hball ((hcl hx).trans_lt (by linarith only [hr] : 2*r < 4*r))

/-- Assuming the product-almost-everywhere lower bound `hbound` on the receiver,
the bounded energy trace transfers it to a strict lower bound on every slice in
the stated interval. -/
private theorem HasBoundedEnergyTrace.scaled_receiver_safe_seed
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G) (Tδ μo : ℝ) (hTδ : 0 < Tδ) (hμo : 0 < μo)
    (y : PParabolic.Space n) (r N t : ℝ) (hr : 0 < r) (hN : 0 < N) (ht : t ∈ Ico s T)
    (hball : {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 4*r} ⊆ {x | PParabolic.spatialLength x < 8})
    (hend : t+Tδ*N^(2-p.val)*r^p.val ≤ T)
    (hbound : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r} ×ˢ
        Ioo (t+Tδ*N^(2-p.val)*r^p.val/2) (t+Tδ*N^(2-p.val)*r^p.val)), μo*N ≤ u z) :
    ∀ τ ∈ Ioo (t+Tδ*N^(2-p.val)*r^p.val/2) (t+Tδ*N^(2-p.val)*r^p.val),
      ∀ᵐ x ∂volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r},
        (1/2:ℝ)*min μo 1*N < u (x,τ) := by
  obtain ⟨hc,hsub⟩ := doubled_receiver_compact_inside y r hr hball
  have hd : 0 < Tδ*N^(2-p.val)*r^p.val :=
    mul_pos (mul_pos hTδ (Real.rpow_pos_of_pos hN _)) (Real.rpow_pos_of_pos hr _)
  have hwindow : Ioo (t+Tδ*N^(2-p.val)*r^p.val/2) (t+Tδ*N^(2-p.val)*r^p.val) ⊆ Ico s T := by
    intro τ hτ
    constructor <;> linarith only [ht.1,hτ.1,hτ.2,hd,hend]
  have hall := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.lower_bound_every_slice_on_compact (hu := hu)
    (PParabolic.FunctionSpaces.quantitativePhysicalBall y (2*r)) hc hsub _ _ (μo*N) hwindow hbound)
  intro τ hτ
  exact (hall τ hτ).mono (fun _ hx => safe_loss_strict_seed μo N _ hμo hN hx)

/-- Construct the actual local H path from the original raw energy slices.
Every closed-time value retains its original AE class, including both endpoints. -/
private theorem HasBoundedEnergyTrace.exists_original_l2_path
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G) (D : Set (PParabolic.Space n))
    (hD : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (a c : ℝ) (hsa : s < a) (_hac : a < c) (hcT : c < T) :
    ∃ P : PParabolic.FunctionSpaces.Evolution.HPath D a c, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t.val)) := by
  have hwindow : Icc a c ⊆ Ico s T := by
    intro t ht
    exact ⟨(hsa.trans_le ht.1).le,ht.2.trans_lt hcT⟩
  have hm (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
      MemLp (fun x => u (x,t.val)) 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ((PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) D hD hD8 t.val (hwindow t.property))).1
  let P : PParabolic.FunctionSpaces.Evolution.ClosedTime a c → Lp ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    fun t => (hm t).toLp (fun x => u (x,t.val))
  have hP : Continuous P := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun τ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c => fun x => u (x,τ.val)) hm
      (fun x => u (x,t.val)) (hm t)).mpr
    have ht : Tendsto (fun τ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c => τ.val) (𝓝 t) (𝓝[Ico s T] t.val) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨continuous_subtype_val.continuousAt,Eventually.of_forall (fun τ => hwindow τ.property)⟩
    exact ((PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) D hD hD8 t.val (hwindow t.property))).2.comp ht
  refine ⟨⟨P,hP⟩,?_⟩
  intro t
  exact (hm t).coeFn_toLp

/-- The original continuous raw path, full Sobolev profile and dual derivative
form a full-energy witness with ALL closed-time values and both physical profiles. -/
private theorem HasBoundedEnergyTrace.exists_local_original_full_energy_witness
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} (hp : 2 < p.val) {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hDc : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (a c : ℝ) (hsa : s < a) (hac : a < c) (hcT : c < T) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
      (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) P z d ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t.val))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t.val)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t.val))) := by
  have hQ : closure D ×ˢ Icc a c ⊆ PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo s T := by
    intro y hy
    exact ⟨hD8 hy.1,⟨hsa.trans_le hy.2.1,hy.2.2.trans_lt hcT⟩⟩
  have hE := hu.1.1.2.2 D ho hDc a c hac hQ
  obtain ⟨z0,hz0,hzshare⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) ho hb)
  let z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho := fun t => z0 t.val
  have hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time hz0
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t.val)) ∧
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => G (x,t.val)) :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp hzshare
  obtain ⟨P,hPraw⟩ := (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.exists_original_l2_path (hu := hu) D hDc hD8 a c hsa hac hcT)
  obtain ⟨d,hd,hder⟩ := hu.2.2.1 D ho hb hD8 a c hsa hac hcT
  let hpE := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp
  have hderP : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hpE P d := by
    intro v φ hφ hcφ hsφ
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
          (∫ x, u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv φ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
        apply integral_congr_ae
        filter_upwards with t
        congr 1
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hPraw (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hpE v] with x hx hv
        change inner ℝ (P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE v x) = _
        rw [hx,hv]
        exact mul_comm _ _
      _ = _ := hder v φ hφ hcφ hsφ
  refine ⟨P,z,d,⟨hz,?_,?_,hderP⟩,hPraw,hshare⟩
  · exact hd
  · filter_upwards [hshare] with t ht
    exact ht.1.trans (hPraw (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm

/-- The literal dual derivative and Raw Sobolev data produce the complete
source-energy witness. No solution equation, energy identity or strengthened
regularity assumption is supplied as a premise. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_source_energy_paths
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} (hp : 2 < p.val) {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G) :
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      (PParabolic.euclideanBall 8) s T u G := by
  intro D ho hb hDc hD8 a c hsa hac hcT
  obtain ⟨P,z,d,he,hP,hshare⟩ := (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.exists_local_original_full_energy_witness (hu := hu) hp D ho hb hDc hD8 a c hsa hac hcT)
  refine ⟨P,z,d,he,?_⟩
  filter_upwards [hshare] with t ht
  exact ⟨(hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm,ht.2.symm⟩

/-- A genuine globally admissible convex primitive for the reflected
regularized negative-power test. On the whole nonpositive state half-line it
has the exact source formula; the global derivative bound depends only on rho,p. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_reflected_negative_power_extension (p ρ : ℝ) (hp : 2 < p) (hρ : 0 < ρ) :
    ∃ (J N : ℝ → ℝ) (A : ℝ),
      (∀ x, HasDerivAt J (N x) x) ∧ ContDiff ℝ 1 N ∧ Monotone N ∧
      ConvexOn ℝ univ J ∧ 0 ≤ A ∧ (∀ x, |deriv N x| ≤ A) ∧
      (∀ x, 0 < N x) ∧ ∀ x : ℝ, x ≤ 0 →
        J x = (ρ-x)^(2-p)/(p-2) ∧ N x = (ρ-x)^(1-p) ∧
          deriv N x = (p-1)*(ρ-x)^(-p) := by
  let K : ℝ → ℝ := fun x => (p-1)*(ρ-min x 0)^(-p)
  have hden (x : ℝ) : 0 < ρ-min x 0 := by
    have hm := min_le_right x (0:ℝ)
    linarith only [hm,hρ]
  have hK : Continuous K := continuous_const.mul
    ((continuous_const.sub (continuous_id.min continuous_const)).rpow_const
      (fun x => Or.inl (hden x).ne'))
  have hp1 : 0 < p-1 := by linarith only [hp]
  have hK0 (x : ℝ) : 0 ≤ K x := mul_nonneg hp1.le (Real.rpow_nonneg (hden x).le _)
  let N : ℝ → ℝ := fun x => ρ^(1-p)+∫ t in (0:ℝ)..x, K t
  have hN (x : ℝ) : HasDerivAt N (K x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hK.intervalIntegrable 0 x)
      hK.aestronglyMeasurable.stronglyMeasurableAtFilter hK.continuousAt).const_add _
  have hNd : deriv N = K := funext (fun x => (hN x).deriv)
  have hNc : ContDiff ℝ 1 N := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hN x).differentiableAt,hNd.symm ▸ hK⟩
  have hNm : Monotone N := monotone_of_hasDerivAt_nonneg hN hK0
  have hNeq (x : ℝ) (hx : x ≤ 0) : N x = (ρ-x)^(1-p) := by
    have hd (t : ℝ) (ht : t ∈ uIcc 0 x) :
        HasDerivAt (fun v : ℝ => (ρ-v)^(1-p)) (K t) t := by
      rw [uIcc_of_ge hx] at ht
      have hb : 0 < ρ-t := by linarith only [hρ,ht.2]
      have hd := ((hasDerivAt_const t ρ).sub (hasDerivAt_id t)).rpow_const
        (p := 1-p) (Or.inl hb.ne')
      simp only [Pi.sub_apply,id_eq] at hd
      rw [show 1-p-1 = -p by ring] at hd
      dsimp only [K]
      rw [min_eq_left ht.2]
      convert! hd using 1
      ring
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hK.intervalIntegrable 0 x)
    dsimp only [N]
    rw [hi,sub_zero]
    ring
  let J : ℝ → ℝ := fun x => ρ^(2-p)/(p-2)+∫ t in (0:ℝ)..x, N t
  have hJ (x : ℝ) : HasDerivAt J (N x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hNc.continuous.intervalIntegrable 0 x)
      hNc.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hNc.continuous.continuousAt).const_add _
  have hJd : deriv J = N := funext (fun x => (hJ x).deriv)
  have hJc : ConvexOn ℝ univ J :=
    (hJd.symm ▸ hNm).convexOn_univ_of_deriv (fun x => (hJ x).differentiableAt)
  have hJeq (x : ℝ) (hx : x ≤ 0) : J x = (ρ-x)^(2-p)/(p-2) := by
    have hd (t : ℝ) (ht : t ∈ uIcc 0 x) :
        HasDerivAt (fun v : ℝ => (ρ-v)^(2-p)/(p-2)) (N t) t := by
      rw [uIcc_of_ge hx] at ht
      rw [hNeq t ht.2]
      have hb : 0 < ρ-t := by linarith only [hρ,ht.2]
      have hd := (((hasDerivAt_const t ρ).sub (hasDerivAt_id t)).rpow_const
        (p := 2-p) (Or.inl hb.ne')).div_const (p-2)
      simp only [Pi.sub_apply,id_eq] at hd
      rw [show 2-p-1 = 1-p by ring] at hd
      convert! hd using 1
      have hcoef : (0-1)*(2-p) = p-2 := by ring
      rw [hcoef,mul_div_cancel_left₀ _ (sub_pos.mpr hp).ne']
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hNc.continuous.intervalIntegrable 0 x)
    dsimp only [J]
    rw [hi,sub_zero]
    ring
  refine ⟨J,N,(p-1)*ρ^(-p),hJ,hNc,hNm,hJc,by positivity,?_,?_,?_⟩
  · intro x
    rw [hNd,abs_of_nonneg (hK0 x)]
    apply mul_le_mul_of_nonneg_left _ hp1.le
    apply Real.rpow_le_rpow_of_nonpos hρ
    · have hm := min_le_right x (0:ℝ)
      linarith only [hm]
    · linarith only [hp]
  · intro x
    rcases le_total x 0 with hx | hx
    · rw [hNeq x hx]
      exact Real.rpow_pos_of_pos (by linarith only [hρ,hx]) _
    · have hzero : N 0 = ρ^(1-p) := by dsimp only [N]; rw [intervalIntegral.integral_same,add_zero]
      exact (hzero.symm ▸ Real.rpow_pos_of_pos hρ (1-p)).trans_le (hNm hx)
  · intro x hx
    refine ⟨hJeq x hx,hNeq x hx,?_⟩
    rw [hNd]
    dsimp only [K]
    rw [min_eq_left hx]

/-- The monotone signed negative-power test and its convex primitive on the
original nonnegative state range, with globally admissible derivatives. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_negative_power_convex_extension (p ρ : ℝ) (hp : 2 < p) (hρ : 0 < ρ) :
    ∃ (J N : ℝ → ℝ) (A : ℝ),
      (∀ x, HasDerivAt J (N x) x) ∧ ContDiff ℝ 1 N ∧ Monotone N ∧
      ConvexOn ℝ univ J ∧ 0 ≤ A ∧ (∀ x, |deriv N x| ≤ A) ∧
      (∀ x, N x < 0) ∧ ∀ x : ℝ, 0 ≤ x →
        J x = (x+ρ)^(2-p)/(p-2) ∧ N x = -(x+ρ)^(1-p) ∧
          deriv N x = (p-1)*(x+ρ)^(-p) := by
  obtain ⟨J0,N0,A,hJ0,hN0,hmono,_hconv,hA0,hA,hpos,hagree⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_reflected_negative_power_extension p ρ hp hρ
  let J : ℝ → ℝ := fun x => J0 (-x)
  let N : ℝ → ℝ := fun x => -N0 (-x)
  have hJ (x : ℝ) : HasDerivAt J (N x) x := by
    convert! (hJ0 (-x)).comp x (hasDerivAt_neg x) using 1
    ring
  have hNc : ContDiff ℝ 1 N := (hN0.comp contDiff_neg).neg
  have hNm : Monotone N := by
    intro x y hxy
    exact neg_le_neg (hmono (neg_le_neg hxy))
  have hNd (x : ℝ) : HasDerivAt N (deriv N0 (-x)) x := by
    have h := (((hN0.differentiable (by norm_num)) (-x)).hasDerivAt.comp x (hasDerivAt_neg x)).neg
    convert! h using 1
    ring
  have hJd : deriv J = N := funext (fun x => (hJ x).deriv)
  refine ⟨J,N,A,hJ,hNc,hNm,
    (hJd.symm ▸ hNm).convexOn_univ_of_deriv (fun x => (hJ x).differentiableAt),hA0,?_,?_,?_⟩
  · intro x
    rw [(hNd x).deriv]
    exact hA (-x)
  · exact fun x => neg_lt_zero.mpr (hpos (-x))
  · intro x hx
    have h := hagree (-x) (neg_nonpos.mpr hx)
    refine ⟨?_,?_,?_⟩
    · simpa only [J,sub_neg_eq_add,add_comm ρ x] using h.1
    · simpa only [N,sub_neg_eq_add,add_comm ρ x] using congrArg Neg.neg h.2.1
    · rw [(hNd x).deriv]
      simpa only [sub_neg_eq_add,add_comm ρ x] using h.2.2

/-- The nonlinear primitive chain on the original raw values, including
every closed endpoint. Full energy paths and nonlinear Dirichlet tests are
constructed internally; neither is an additional source hypothesis. -/
private theorem HasBoundedEnergyTrace.exists_local_primitive_time_identity
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} (hp : 2 < p.val) {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hDc : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (a c : ℝ) (hsa : s < a) (hac : a < c) (hcT : c < T)
    (J N : ℝ → ℝ) (hJ : ∀ x, HasDerivAt J (N x) x)
    (hN : ContDiff ℝ 1 N) (hm : Monotone N) (A : ℝ) (hA : ∀ x, |deriv N x| ≤ A)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
      (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
      (w : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) P z d ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t.val))) ∧
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      Integrable (fun t => d t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        (w t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => q x*N (u (x,t.val))) ∧
        (w t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x =>
          (q x*deriv N (u (x,t.val))) • G (x,t.val)+
            N (u (x,t.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient q x)) ∧
      ∀ α β : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, α.val ≤ β.val →
        (∫ x, q x*J (u (x,β.val)) ∂PParabolic.FunctionSpaces.spatialMeasure D)-
          (∫ x, q x*J (u (x,α.val)) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          ∫ t, d t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β := by
  obtain ⟨P,z,d,he,hPraw,hshare⟩ :=
    (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.exists_local_original_full_energy_witness (hu := hu) hp D ho hb hDc hD8 a c hsa hac hcT)
  let w := fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb q hq hcq hsq N hN hA (z t)
  obtain ⟨hwm,hwgrad,hdw,hchain⟩ := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.fullEnergy_primitive_time_identity
    (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) hac he J N hJ hN hm hA q hq hcq hsq hq0 hq1
  refine ⟨P,z,d,w,he,hPraw,hwm,hdw,?_,?_⟩
  · filter_upwards [hshare] with t ht
    constructor
    · filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_value_ae hn hb q hq hcq hsq N hN hA (z t),ht.1] with x hx hv
      rw [hx,hv]
    · filter_upwards [hwgrad t,ht.1,ht.2] with x hg hv hG
      rw [hg,hv,hG]
  · have heq (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
        PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q J (P t) =
          ∫ x, q x*J (u (x,t.val)) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hPraw t] with x hx
      rw [hx]
    intro α β hαβ
    rw [← heq β,← heq α]
    exact hchain α β hαβ

/-- Interior original slices inherit nonnegativity on every compact spatial
region from the product-AE source order and their actual L2 continuity. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.nonneg_on_compact_slice
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G) (D : Set (PParabolic.Space n))
    (hDc : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (t : ℝ) (ht : t ∈ Ioo s T) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u (x,t) := by
  have hsub : D ×ˢ Ioo s T ⊆ PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo s T :=
    Set.prod_mono (subset_closure.trans hD8) subset_rfl
  have hnon : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s T), 0 ≤ u z :=
    (hu.2.1.choose_spec.mono (fun _ hz => hz.1)).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
  exact (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.lower_bound_every_slice_on_compact (hu := hu) D hDc hD8 s T 0 Ioo_subset_Ico_self hnon t ht)

/-- The exact regularized negative-power time identity on the original
slices, for a compact C1 weight. Its test and physical gradient are constructed,
and all endpoint energies and dual pairings are genuinely integrable. -/
private theorem HasBoundedEnergyTrace.exists_negative_power_time_identity
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} (hp : 2 < p.val) {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hDc : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (a c : ℝ) (hsa : s < a) (hac : a < c) (hcT : c < T)
    (ρ : ℝ) (hρ : 0 < ρ) (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
      (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
      (w : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) P z d ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t.val))) ∧
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      Integrable (fun t => d t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        (w t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => q x*(-(u (x,t.val)+ρ)^(1-p.val))) ∧
        (w t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x =>
          (q x*((p.val-1)*(u (x,t.val)+ρ)^(-p.val))) • G (x,t.val)+
            (-(u (x,t.val)+ρ)^(1-p.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient q x)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        Integrable (fun x => q x*((u (x,t.val)+ρ)^(2-p.val)/(p.val-2))) (PParabolic.FunctionSpaces.spatialMeasure D)) ∧
      ∀ α β : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, α.val ≤ β.val →
        (∫ x, q x*((u (x,β.val)+ρ)^(2-p.val)/(p.val-2)) ∂PParabolic.FunctionSpaces.spatialMeasure D)-
          (∫ x, q x*((u (x,α.val)+ρ)^(2-p.val)/(p.val-2)) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          ∫ t, d t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β := by
  obtain ⟨J,N,A,hJ,hN,hm,_hc,_hA0,hA,_hsign,hagree⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_negative_power_convex_extension p.val ρ hp hρ
  obtain ⟨P,z,d,w,he,hPraw,hwm,hdw,htest,hchain⟩ :=
    (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.exists_local_primitive_time_identity (hu := hu) hp D ho hb hDc hD8 a c hsa hac hcT
      J N hJ hN hm A hA q hq hcq hsq hq0 hq1)
  have htime (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) : t.val ∈ Ioo s T :=
    ⟨hsa.trans_le t.property.1,t.property.2.trans_lt hcT⟩
  have hnon (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u (x,t.val) :=
    (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.nonneg_on_compact_slice (hu := hu) D hDc hD8 t.val (htime t))
  have hraw (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
      (fun x => q x*J (P t x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => q x*((u (x,t.val)+ρ)^(2-p.val)/(p.val-2))) := by
    filter_upwards [hPraw t,hnon t] with x hx hux
    rw [hx,(hagree _ hux).1]
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hI (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
      Integrable (fun x => q x*((u (x,t.val)+ρ)^(2-p.val)/(p.val-2))) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_weighted_primitive hJ
      (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hN hA) q hq.continuous.measurable hq0 hq1 (P t)).congr (hraw t)
  refine ⟨P,z,d,w,he,hPraw,hwm,hdw,?_,hI,?_⟩
  · filter_upwards [htest] with t ht
    constructor
    · filter_upwards [ht.1,hnon (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hux
      change 0 ≤ u (x,t.val) at hux
      rw [hx,(hagree _ hux).2.1]
    · filter_upwards [ht.2,hnon (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hux
      change 0 ≤ u (x,t.val) at hux
      rw [hx,(hagree _ hux).2.1,(hagree _ hux).2.2]
  · have hEeq (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
        (∫ x, q x*J (u (x,t.val)) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          ∫ x, q x*((u (x,t.val)+ρ)^(2-p.val)/(p.val-2)) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hnon t] with x hx
      rw [(hagree _ hx).1]
    intro α β hαβ
    rw [← hEeq β,← hEeq α]
    exact hchain α β hαβ

/-- The original raw supersolution sign on an actual compact nonnegative
tensor test, on any original compact interior calculation cylinder. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_tensor_supersolution_sign
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hDc : IsCompact (closure D))
    (hD8 : closure D ⊆ PParabolic.euclideanBall 8) (a c : ℝ)
    (hsa : s < a) (hac : a < c) (hcT : c < T)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ D) (hφ0 : ∀ x, 0 ≤ φ x)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a c) (hθ0 : ∀ t, 0 ≤ θ t) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest φ θ)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) ∧
      0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest φ θ) y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c := by
  have hQ : closure D ×ˢ Icc a c ⊆ PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo s T := by
    intro y hy
    exact ⟨hD8 hy.1,⟨hsa.trans_le hy.2.1,hy.2.2.trans_lt hcT⟩⟩
  have hE := hu.1.1.2.2 D ho hDc a c hac hQ
  have hsub := hu.1.neg_local_subsolution D ho hDc a c hac hQ
  have hineq := hsub.inequality (PParabolic.Equation.Internal.LocalEnergy.Weak.compactTensorTest φ hφ hcφ hsφ θ hθ hcθ hsθ)
    (fun y => mul_nonneg (hφ0 y.1) (hθ0 y.2))
  have hneg : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => -u y) (fun y => -G y) (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest φ θ) =
      fun y => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest φ θ) y := by
    funext y
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,PParabolic.Equation.Internal.Evolution.pFlux_neg,inner_neg_left]
    ring
  change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => -u y) (fun y => -G y) (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest φ θ) y
    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) ≤ 0 at hineq
  rw [hneg,integral_neg] at hineq
  exact ⟨(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hE) (hDc.isBounded.subset subset_closure)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.contDiff_tensorTest hφ hθ) (PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_tensorTest hcφ hcθ)),
    neg_nonpos.mp hineq⟩

/-- Fubini decomposition of an actual raw tensor test into its time and
physical-flux terms, retaining genuine integrability of both terms. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_tensor_integral_decomposition
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hDc : IsCompact (closure D))
    (hD8 : closure D ⊆ PParabolic.euclideanBall 8) (a c : ℝ)
    (hsa : s < a) (hac : a < c) (hcT : c < T)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
      -(∫ x, u (x,t.val)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => θ t.val*
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure D))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest φ θ) y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) =
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
        -(∫ x, u (x,t.val)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c)+
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, θ t.val*
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
  have hQ : closure D ×ˢ Icc a c ⊆ PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo s T := by
    intro y hy
    exact ⟨hD8 hy.1,⟨hsa.trans_le hy.2.1,hy.2.2.trans_lt hcT⟩⟩
  have hE := hu.1.1.2.2 D ho hDc a c hac hQ
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c
  let ψ := PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest φ θ
  have hψ := PParabolic.Equation.Internal.LocalEnergy.Weak.contDiff_tensorTest hφ hθ
  have hcψ := PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_tensorTest hcφ hcθ
  let fT := fun y : PParabolic.Space n × ℝ => -u y*(φ y.1*deriv θ y.2)
  let fF := fun y : PParabolic.Space n × ℝ => θ y.2*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1)
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr
    (hDc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a c))))
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hTi : Integrable fT μ := by
    have h := hE.value_memLp.neg.integrable_mul (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hψ hcψ p.dual.q μ)
    apply h.congr
    exact ae_of_all _ (fun y => by
      change -u y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest φ θ) y = fT y
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest (hφ.of_le (by simp)) (hθ.of_le (by simp))])
  have hFi : Integrable fF μ := by
    have h := PParabolic.Equation.Internal.integrable_pFlux_inner p hE.gradient_memLp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hψ hcψ p.q μ)
    apply h.congr
    exact ae_of_all _ (fun y => by
      change inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest φ θ) y) = fF y
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest (hφ.of_le (by simp)) (hθ.of_le (by simp)),inner_smul_right])
  have hTin (t : ℝ) : (∫ x, fT (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      -(∫ x, u (x,t)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t := by
    calc
      _ = ∫ x, -(u (x,t)*φ x)*deriv θ t ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        apply integral_congr_ae
        exact ae_of_all _ (fun _ => by dsimp only [fT]; ring)
      _ = _ := by rw [integral_mul_const,integral_neg]
  have hFin (t : ℝ) : (∫ x, fF (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      θ t*(∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    dsimp only [fF]
    rw [integral_const_mul]
  have hTreal := hTi.integral_prod_right.congr (ae_of_all _ hTin)
  have hFreal := hFi.integral_prod_right.congr (ae_of_all _ hFin)
  refine ⟨memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time (memLp_one_iff_integrable.mpr hTreal)),
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time (memLp_one_iff_integrable.mpr hFreal)),?_⟩
  have hTEq : (∫ y, fT y ∂μ) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
      -(∫ x, u (x,t.val)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    change (∫ y, fT y ∂(volume.restrict D).prod (volume.restrict (Ioo a c))) = _
    rw [integral_prod_symm fT hTi,← integral_subtype_comap measurableSet_Ioo]
    exact integral_congr_ae (ae_of_all _ (fun t => hTin t.val))
  have hFEq : (∫ y, fF y ∂μ) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, θ t.val*
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    change (∫ y, fF y ∂(volume.restrict D).prod (volume.restrict (Ioo a c))) = _
    rw [integral_prod_symm fF hFi,← integral_subtype_comap measurableSet_Ioo]
    exact integral_congr_ae (ae_of_all _ (fun t => hFin t.val))
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ = fun y => fT y+fF y := by
    funext y
    rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest (hφ.of_le (by simp)) (hθ.of_le (by simp)),
      PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest (hφ.of_le (by simp)) (hθ.of_le (by simp)),inner_smul_right]
  change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ y ∂μ) = _
  rw [heq,integral_add hTi hFi,hTEq,hFEq]

/-- The actual physical p-flux gives a genuine local Bochner dual profile,
with its integral action identified for every V test on one full-measure time set. -/
private theorem HasBoundedEnergyTrace.exists_local_physical_flux_dual
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hDc : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (a c : ℝ) (hsa : s < a) (hac : a < c) (hcT : c < T) :
    ∃ F : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        F t v = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  have hQ : closure D ×ˢ Icc a c ⊆ PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo s T := by
    intro y hy
    exact ⟨hD8 hy.1,⟨hsa.trans_le hy.2.1,hy.2.2.trans_lt hcT⟩⟩
  have hE := hu.1.1.2.2 D ho hDc a c hac hQ
  obtain ⟨z0,hz0,hshare0⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) ho hb)
  let z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho := fun t => z0 t.val
  have hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time hz0
  let g : PParabolic.FunctionSpaces.Evolution.Time a c → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := fun t => (z t).val.snd
  have hg : MemLp g p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    hz.of_le (((WithLp.continuous_snd p.q _ _).comp continuous_subtype_val).comp_aestronglyMeasurable hz.aestronglyMeasurable)
      (ae_of_all _ (fun t => WithLp.norm_snd_le _ (z t).val))
  let K := PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
  let F := fun t : PParabolic.FunctionSpaces.Evolution.Time a c => K (PParabolic.Equation.Internal.pFluxLp p (g t))
  have hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    K.comp_memLp' (PParabolic.Equation.Internal.Evolution.memLp_flux_profile_source p D a c g hg)
  have hshare := (ae_restrict_iff_subtype measurableSet_Ioo).mp hshare0
  refine ⟨F,hF,?_⟩
  filter_upwards [hshare] with t ht
  intro v
  rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
  apply integral_congr_ae
  filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (g t),ht.2] with x hflux hraw
  rw [hflux,hraw]

/-- Smooth nonnegative tensor tests obey the ORIGINAL supersolution sign
in the actual dual-derivative plus physical-flux pairing. -/
private theorem HasBoundedEnergyTrace.local_tensor_dual_sign
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hDc : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (a c : ℝ) (hsa : s < a) (hac : a < c) (hcT : c < T)
    (d F : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hder : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (θ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (∫ x, u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hphys : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      F t v = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ D)
    (hφ0 : ∀ x, 0 ≤ φ x) (hv : v.scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a c) (hθ0 : ∀ t, 0 ≤ θ t)
    (hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => θ t.val • v) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) :
    0 ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
      d t (θ t.val • v)+F t (θ t.val • v) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
  let vφ := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := ho) (hb := hb) φ hφ hcφ hsφ
  have hvφ : vφ.scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_scalar_ae φ hφ hcφ hsφ
  have hveq : v = vφ := PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective (Lp.ext (hv.trans hvφ.symm))
  have hvgrad : v.gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] PParabolic.FunctionSpaces.smoothSpatialGradient φ := by
    rw [hveq]
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_gradient_ae φ hφ hcφ hsφ
  have hderφ : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
      (∫ x, u (x,t.val)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
    rw [← hder v θ hθ hcθ hsθ]
    apply integral_congr_ae
    filter_upwards with t
    congr 1
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]
  have hTdual : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
      -(∫ x, u (x,t.val)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    simp_rw [neg_mul]
    rw [integral_neg,hderφ,neg_neg]
  have hDi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hd hm
  have hFi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hF hm
  have hDeq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t (θ t.val • v) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by
      change d t (θ t.val • v) = d t v*θ t.val
      rw [map_smul,smul_eq_mul,mul_comm])
  have hFeq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, F t (θ t.val • v) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, θ t.val*
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    apply integral_congr_ae
    filter_upwards [hphys] with t ht
    rw [map_smul,smul_eq_mul,ht v]
    congr 1
    apply integral_congr_ae
    filter_upwards [hvgrad] with x hx
    rw [hx]
  have hdecomp := ((PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_tensor_integral_decomposition (hu := hu) D ho hDc hD8 a c hsa hac hcT φ hφ hcφ θ hθ hcθ)).2.2
  have hpos := ((PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_tensor_supersolution_sign (hu := hu) D ho hDc hD8 a c hsa hac hcT
    φ hφ hcφ hsφ hφ0 θ hθ hcθ hsθ hθ0)).2
  rw [integral_add hDi hFi,hDeq,hFeq,← hTdual,← hdecomp]
  exact hpos

/-- The integral pairing with a genuine Bochner dual profile is a continuous
linear functional, with evaluation on every actual Lp representative. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_integral_dual_functional {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] (μ : Measure α) (p : PParabolic.Exponent)
    (R : α → StrongDual ℝ X) (hR : MemLp R p.dual.q μ) :
    ∃ L : Lp X p.q μ →L[ℝ] ℝ, ∀ (f : α → X) (hf : MemLp f p.q μ),
      L (hf.toLp f) = ∫ t, R t (f t) ∂μ := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let B : StrongDual ℝ X →L[ℝ] X →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ).flip
  let L : Lp X p.q μ →L[ℝ] ℝ := B.lpPairing μ p.dual.q p.q (hR.toLp R)
  refine ⟨L,?_⟩
  intro f hf
  change B.lpPairing μ p.dual.q p.q (hR.toLp R) (hf.toLp f) = _
  rw [B.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hR.coeFn_toLp,hf.coeFn_toLp] with t ht hft
  rw [ht,hft]
  rfl

/-- The source tensor sign transported through the actual continuous
integral functional. This small lemma isolates the density input. -/
private theorem HasBoundedEnergyTrace.local_dual_tensor_functional_nonpos
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hDc : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (a c : ℝ) (hsa : s < a) (hac : a < c) (hcT : c < T)
    (d F : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hder : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (θ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (∫ x, u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hphys : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      F t v = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (L : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) →L[ℝ] ℝ)
    (heval : ∀ (f : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)),
      L (hf.toLp f) = -(∫ t, d t (f t)+F t (f t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) :
 ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, ∀ φ : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
      (v.scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ) →
      ∀ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∀ t, 0 ≤ θ t) → ∀ hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => θ t.val • v) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c),
      L (hm.toLp (fun t => θ t.val • v)) ≤ 0 := by
  intro v φ hφ hcφ hsφ hφ0 hv θ hθ hcθ hsθ hθ0 hm
  rw [heval]
  exact neg_nonpos.mpr ((Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.local_tensor_dual_sign (hu := hu) D ho hb hDc hD8 a c hsa hac hcT
    d F hd hF hder hphys v φ hφ hcφ hsφ hφ0 hv θ hθ hcθ hsθ hθ0 hm))

/-- Extend the ORIGINAL Raw supersolution sign from smooth nonnegative
tensors to actual temporally supported nonnegative Bochner V tests. The dual
profiles here are genuine derivative/physical-flux data, not energy estimates. -/
private theorem HasBoundedEnergyTrace.local_dual_nonlinear_sign
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hDc : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (a c : ℝ) (hsa : s < a) (hac : a < c) (hcT : c < T)
    (d F : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hder : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (θ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (∫ x, u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hphys : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      F t v = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (ψ t).scalarLp x)
    (htemp : ∃ α β : ℝ, a < α ∧ α < β ∧ β < c ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, t.val ∉ Icc α β → ψ t = 0) :
    Integrable (fun t => d t (ψ t)+F t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      0 ≤ ∫ t, d t (ψ t)+F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
  obtain ⟨Ld,hLd⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_integral_dual_functional (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) p d hd
  obtain ⟨LF,hLF⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_integral_dual_functional (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) p F hF
  let L : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) →L[ℝ] ℝ := -(Ld+LF)
  have hevalneg (f : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) :
      L (hf.toLp f) = -(∫ t, d t (f t)+F t (f t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
    change -(Ld (hf.toLp f)+LF (hf.toLp f)) = _
    rw [hLd,hLF,integral_add (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hd hf)
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hF hf)]
  have htest := (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.local_dual_tensor_functional_nonpos (hu := hu) D ho hb hDc hD8 a c hsa hac hcT
    d F hd hF hder hphys L hevalneg)
  have hL := PParabolic.Equation.Internal.Evolution.nonpos_of_nonpos_smooth_tensors_source hn p ho hb a c L htest ψ hψ hnonneg htemp
  rw [hevalneg] at hL
  exact ⟨(PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hd hψ).add
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hF hψ),neg_nonpos.mp hL⟩

/-- The physical dual sign on the SAME original full-energy witness used
by a nonlinear time chain. The flux profile and the raw tensor identity are
constructed from hu, so no nonlinear inequality is assumed. -/
private theorem HasBoundedEnergyTrace.local_dual_sign_of_original_witness
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} (hp : 2 < p.val) {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hDc : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (a c : ℝ) (hsa : s < a) (hac : a < c) (hcT : c < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) P z d)
    (hPraw : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t.val))) :
    ∃ F : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        F t v = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      ∀ (ψ : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
      MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (ψ t).scalarLp x) →
      (∃ α β : ℝ, a < α ∧ α < β ∧ β < c ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, t.val ∉ Icc α β → ψ t = 0) →
      Integrable (fun t => d t (ψ t)+F t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
        0 ≤ ∫ t, d t (ψ t)+F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
  obtain ⟨F,hF,hphys⟩ := (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.exists_local_physical_flux_dual (hu := hu) D ho hb hDc hD8 a c hsa hac hcT)
  have hder : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (θ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (∫ x, u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
    intro v θ hθ hcθ hsθ
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
          inner ℝ (P.interior t) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) v)*deriv θ t.val
            ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
        apply integral_congr_ae
        filter_upwards with t
        congr 1
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hPraw (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),
          PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) v] with x hx hv
        change u (x,t.val)*v.scalarLp x =
          inner ℝ (P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) v x)
        rw [hx,hv]
        exact mul_comm _ _
      _ = _ := he.2.2.2 v θ hθ hcθ hsθ
  refine ⟨F,hF,hphys,?_⟩
  intro ψ hψ hnonneg htemp
  exact (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.local_dual_nonlinear_sign (hu := hu) D ho hb hDc hD8 a c hsa hac hcT
    d F he.2.1 hF hder hphys ψ hψ hnonneg htemp)

/-- Construct both actual dual profiles and the complete Bochner-test sign
from the original carrier. No derivative profile, flux profile, nonlinear
test membership or supersolution estimate is supplied as an extra hypothesis. -/
private theorem HasBoundedEnergyTrace.exists_local_dual_supersolution
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} (hp : 2 < p.val) {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hDc : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (a c : ℝ) (hsa : s < a) (hac : a < c) (hcT : c < T) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
      (d F : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) P z d ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t.val))) ∧
      MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        F t v = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      ∀ (ψ : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
      MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (ψ t).scalarLp x) →
      (∃ α β : ℝ, a < α ∧ α < β ∧ β < c ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, t.val ∉ Icc α β → ψ t = 0) →
      Integrable (fun t => d t (ψ t)+F t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
        0 ≤ ∫ t, d t (ψ t)+F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
  obtain ⟨P,z,d,he,hPraw,_hshare⟩ :=
    (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.exists_local_original_full_energy_witness (hu := hu) hp D ho hb hDc hD8 a c hsa hac hcT)
  obtain ⟨F,hF,hphys,hsign⟩ := (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.local_dual_sign_of_original_witness (hu := hu) hp D ho hb hDc hD8
    a c hsa hac hcT P z d he hPraw)
  exact ⟨P,z,d,F,he,hPraw,hF,hphys,hsign⟩

/-- The actual regularized negative-power test obeys the ORIGINAL PDE sign
on every interior closed time pair. Both the time identity and physical test
profiles are retained; no nonlinear sign or energy bound is a new premise. -/
private theorem HasBoundedEnergyTrace.exists_negative_power_test_sign
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} (hp : 2 < p.val) {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hDc : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (a c : ℝ) (hsa : s < a) (hac : a < c) (hcT : c < T)
    (ρ : ℝ) (hρ : 0 < ρ) (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D a c) (z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho)
      (d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
      (w : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (F : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      (PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) P z d ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t.val))) ∧
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      Integrable (fun t => d t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
        (w t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => q x*(-(u (x,t.val)+ρ)^(1-p.val))) ∧
        (w t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x =>
          (q x*((p.val-1)*(u (x,t.val)+ρ)^(-p.val))) • G (x,t.val)+
            (-(u (x,t.val)+ρ)^(1-p.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient q x)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        Integrable (fun x => q x*((u (x,t.val)+ρ)^(2-p.val)/(p.val-2))) (PParabolic.FunctionSpaces.spatialMeasure D)) ∧
      ∀ α β : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, α.val ≤ β.val →
        (∫ x, q x*((u (x,β.val)+ρ)^(2-p.val)/(p.val-2)) ∂PParabolic.FunctionSpaces.spatialMeasure D)-
          (∫ x, q x*((u (x,α.val)+ρ)^(2-p.val)/(p.val-2)) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          ∫ t, d t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β) ∧
      MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        F t v = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
      ∀ α β : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, a < α.val → α.val < β.val → β.val < c →
        Integrable (fun t => d t (w t)+F t (w t)) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β) ∧
          (∫ t, d t (w t)+F t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β) ≤ 0 := by
  obtain ⟨P,z,d,w,he,hPraw,hwm,hdw,htest,hI,hchain⟩ :=
    (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.exists_negative_power_time_identity (hu := hu) hp D ho hb hDc hD8 a c hsa hac hcT ρ hρ q hq hcq hsq hq0 hq1)
  obtain ⟨F,hF,hphys,hsign⟩ := (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.local_dual_sign_of_original_witness (hu := hu) hp D ho hb hDc hD8
    a c hsa hac hcT P z d he hPraw)
  have hwpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (-(w t)).scalarLp x := by
    filter_upwards [htest] with t ht
    rw [PParabolic.FunctionSpaces.DirichletSpace.scalarLp_neg]
    filter_upwards [Lp.coeFn_neg (w t).scalarLp,ht.1,
      (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.nonneg_on_compact_slice (hu := hu) D hDc hD8 t.val
        ⟨hsa.trans t.property.1,t.property.2.trans hcT⟩)] with x hx hwx hux
    rw [hx]
    change 0 ≤ -((w t).scalarLp x)
    rw [hwx]
    simpa only [mul_neg,neg_neg] using mul_nonneg (hq0 x)
      (Real.rpow_nonneg (add_nonneg hux hρ.le) (1-p.val))
  have htotal : Integrable (fun t => d t (w t)+F t (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    hdw.add (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hF hwm)
  refine ⟨P,z,d,w,F,⟨he,hPraw,hwm,hdw,htest,hI,hchain⟩,hF,hphys,?_⟩
  intro α β haα hαβ hβc
  let E := PParabolic.FunctionSpaces.Internal.Evolution.timeSlice α β
  have hE : MeasurableSet E := PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice α β
  let ψ : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := E.indicator (fun t => -(w t))
  have hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := hwm.neg.indicator hE.nullMeasurableSet
  have hψpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (ψ t).scalarLp x := by
    filter_upwards [hwpos] with t ht
    by_cases hte : t ∈ E
    · simpa only [ψ,indicator_of_mem hte] using ht
    · simp only [ψ,indicator_of_notMem hte,PParabolic.FunctionSpaces.DirichletSpace.scalarLp_zero]
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := p.q) (μ := PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
      rw [hx]
      exact le_rfl
  have htemp : ∃ l r : ℝ, a < l ∧ l < r ∧ r < c ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, t.val ∉ Icc l r → ψ t = 0 := by
    refine ⟨α.val,β.val,haα,hαβ,hβc,ae_of_all _ (fun t ht => ?_)⟩
    apply indicator_of_notMem
    intro hte
    exact ht ⟨hte.1.le,hte.2⟩
  have hi := (hsign ψ hψ hψpos htemp).2
  have heq : (fun t => d t (ψ t)+F t (ψ t)) =
      E.indicator (fun t => -(d t (w t)+F t (w t))) := by
    funext t
    by_cases hte : t ∈ E
    · simp only [ψ,indicator_of_mem hte,map_neg,neg_add]
    · simp only [ψ,indicator_of_notMem hte,map_zero,add_zero]
  rw [heq,integral_indicator hE,integral_neg] at hi
  exact ⟨htotal.integrableOn,neg_nonneg.mp hi⟩

/-- The genuine negative-power TESTED ENERGY inequality on the original raw
values, before Young absorption. This is proved for compact C1 weights; passage
to the source Sobolev separator is a separate approximation obligation. -/
private theorem HasBoundedEnergyTrace.negative_power_tested_energy
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} (hp : 2 < p.val) {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hDc : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (a c : ℝ) (hsa : s < a) (hac : a < c) (hcT : c < T)
    (ρ : ℝ) (hρ : 0 < ρ) (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D)
    (hq0 : ∀ x, 0 ≤ q x) (hq1 : ∀ x, q x ≤ 1) :
    let Eρ := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c =>
      ∫ x, q x*((u (x,t.val)+ρ)^(2-p.val)/(p.val-2)) ∂PParabolic.FunctionSpaces.spatialMeasure D
    let H := fun t : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
      ((q x*((p.val-1)*(u (x,t.val)+ρ)^(-p.val))) • G (x,t.val)+
        (-(u (x,t.val)+ρ)^(1-p.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient q x) ∂PParabolic.FunctionSpaces.spatialMeasure D
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
      Integrable (fun x => q x*((u (x,t.val)+ρ)^(2-p.val)/(p.val-2))) (PParabolic.FunctionSpaces.spatialMeasure D)) ∧
    Integrable H (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      ∀ α β : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, a < α.val → α.val < β.val → β.val < c →
        Eρ β-Eρ α+(∫ t, H t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β) ≤ 0 := by
  obtain ⟨P,z,d,w,F,⟨he,hPraw,hwm,hdw,htest,hI,hchain⟩,hF,hphys,hsign⟩ :=
    (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.exists_negative_power_test_sign (hu := hu) hp D ho hb hDc hD8 a c hsa hac hcT ρ hρ q hq hcq hsq hq0 hq1)
  let H := fun t : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
    ((q x*((p.val-1)*(u (x,t.val)+ρ)^(-p.val))) • G (x,t.val)+
      (-(u (x,t.val)+ρ)^(1-p.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient q x) ∂PParabolic.FunctionSpaces.spatialMeasure D
  have heq : (fun t => F t (w t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a c] H := by
    filter_upwards [hphys,htest] with t ht hwt
    rw [ht (w t)]
    apply integral_congr_ae
    filter_upwards [hwt.2] with x hx
    rw [hx]
  have hFi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hF hwm
  refine ⟨hI,hFi.congr heq,?_⟩
  intro α β haα hαβ hβc
  have hi := (hsign α β haα hαβ hβc).2
  have hds : Integrable (fun t => d t (w t)) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β) := hdw.integrableOn
  have hfs : Integrable (fun t => F t (w t)) (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β) := hFi.integrableOn
  rw [integral_add hds hfs,← hchain α β hαβ.le] at hi
  have hHint : (∫ t, F t (w t) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β) =
      ∫ t, H t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β :=
    integral_congr_ae (ae_restrict_of_ae heq)
  rw [hHint] at hi
  exact hi


/-- The negative-power cutoff error has a constant independent of the
regularization parameter and the solution bound, including cutoff zeros. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_negative_power_cutoff_young_constant (p : PParabolic.Exponent) :
    ∃ C : ℝ, 0 < C ∧ ∀ v g z d : ℝ,
      0 < v → 0 ≤ g → 0 ≤ z → 0 ≤ d →
      p.val*v^(1-p.val)*g^(p.val-1)*z^(p.val-1)*d ≤
        (1/2:ℝ)*v^(-p.val)*g^p.val*z^p.val+C*d^p.val := by
  obtain ⟨C,hC,hY⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_lower_cutoff_young_constant p p.val le_rfl
  refine ⟨C,hC,?_⟩
  intro v g z d hv hg hz hd
  have h := hY 1 (g/v) z d zero_le_one (div_nonneg hg hv.le) hz hd
  have he1 : (g/v)^(p.val-1) = v^(1-p.val)*g^(p.val-1) := by
    rw [Real.div_rpow hg hv.le,show 1-p.val = -(p.val-1) by ring,Real.rpow_neg hv.le]
    ring
  have he0 : (g/v)^p.val = v^(-p.val)*g^p.val := by
    rw [Real.div_rpow hg hv.le,Real.rpow_neg hv.le]
    ring
  simp only [mul_one,Real.one_rpow,sub_self,Real.rpow_zero,he1,he0] at h
  convert h using 1 <;> ring

/-- Uniform pointwise coercivity for the exact negative-power test gradient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_negative_power_flux_lower_constant (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (A B : PParabolic.HilbertVec n) (v z : ℝ),
      0 < v → 0 ≤ z →
      (1/2:ℝ)*v^(-p.val)*‖A‖^p.val*z^p.val-C*‖B‖^p.val ≤
        inner ℝ (PParabolic.Equation.pFlux p A)
          ((z^p.val*((p.val-1)*v^(-p.val))) • A+
            (-v^(1-p.val)) • ((p.val*z^(p.val-1)) • B)) := by
  obtain ⟨C,hC,hY⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_negative_power_cutoff_young_constant p
  refine ⟨C,hC,?_⟩
  intro n A B v z hv hz
  have hi : |inner ℝ (PParabolic.Equation.pFlux p A) B| ≤ ‖A‖^(p.val-1)*‖B‖ := by
    simpa only [PParabolic.Equation.Internal.norm_pFlux] using abs_real_inner_le_norm (PParabolic.Equation.pFlux p A) B
  have hcoeff : 0 ≤ v^(1-p.val)*(p.val*z^(p.val-1)) := by positivity
  have hcross := mul_le_mul_of_nonneg_left hi hcoeff
  have hy := hY v ‖A‖ z ‖B‖ hv (norm_nonneg _) hz (norm_nonneg _)
  have hneg := le_abs_self (inner ℝ (PParabolic.Equation.pFlux p A) B)
  have hcrosslow := mul_le_mul_of_nonneg_left hneg hcoeff
  have hself : inner ℝ (PParabolic.Equation.pFlux p A) A = ‖A‖^p.val := by
    rw [real_inner_comm,PParabolic.Equation.Internal.inner_self_pFlux]
  rw [inner_add_right,inner_smul_right,inner_smul_right,inner_smul_right,hself]
  have hbase : 0 ≤ v^(-p.val)*‖A‖^p.val*z^p.val := by positivity
  have hmargin := mul_nonneg (sub_nonneg.mpr hp.le) hbase
  nlinarith only [hy,hcross,hcrosslow,hmargin]

/-- At fixed positive rho, the separate weighted principal density is
integrable from the original Lp gradient; its finite bound is not assumed. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.integrable_negative_power_gradient {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (p : PParabolic.Exponent)
    {v φ : α → ℝ} {G : α → E} {ρ : ℝ} (hρ : 0 < ρ)
    (hv : AEStronglyMeasurable v μ) (hG : MemLp G p.q μ)
    (hφ : AEStronglyMeasurable φ μ) (hvρ : ∀ᵐ y ∂μ, ρ ≤ v y)
    (hφ0 : ∀ᵐ y ∂μ, 0 ≤ φ y) (hφ1 : ∀ᵐ y ∂μ, φ y ≤ 1) :
    Integrable (fun y => v y^(-p.val)*‖G y‖^p.val*φ y^p.val) μ := by
  have hi : Integrable (fun y => ‖G y‖^p.val) μ := by
    simpa only [PParabolic.Exponent.q_toReal] using hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hvm := (hv.aemeasurable.pow_const (-p.val)).aestronglyMeasurable
  have hpm := (hφ.aemeasurable.pow_const p.val).aestronglyMeasurable
  have hw : ∀ᵐ y ∂μ, ‖v y^(-p.val)*φ y^p.val‖ ≤ ρ^(-p.val) := by
    filter_upwards [hvρ,hφ0,hφ1] with y hy h0 h1
    have hv0 := hρ.le.trans hy
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hv0 _) (Real.rpow_nonneg h0 _))]
    calc
      _ ≤ ρ^(-p.val)*1 := mul_le_mul
        (Real.rpow_le_rpow_of_nonpos hρ hy (neg_nonpos.mpr p.pos.le))
        (Real.rpow_le_one h0 h1 p.pos.le) (Real.rpow_nonneg h0 _) (by positivity)
      _ = _ := mul_one _
  apply (hi.mul_bdd (hvm.mul hpm) hw).congr
  filter_upwards with y
  dsimp only [Pi.mul_apply]
  ring

/-- Genuine integrability of the complete physical flux, with its two
separate densities controlled before the uniform absorption step. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.integrable_negative_power_flux {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (p : PParabolic.Exponent)
    {v φ : α → ℝ} {G B : α → PParabolic.HilbertVec n} {ρ : ℝ} (hρ : 0 < ρ)
    (hv : AEStronglyMeasurable v μ) (hG : MemLp G p.q μ) (hB : MemLp B p.q μ)
    (hφ : AEStronglyMeasurable φ μ) (hvρ : ∀ᵐ y ∂μ, ρ ≤ v y)
    (hφ0 : ∀ᵐ y ∂μ, 0 ≤ φ y) (hφ1 : ∀ᵐ y ∂μ, φ y ≤ 1) :
    Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y))
      ((φ y^p.val*((p.val-1)*v y^(-p.val))) • G y+
        (-v y^(1-p.val)) • ((p.val*φ y^(p.val-1)) • B y))) μ := by
  have hA := PParabolic.Regularity.Internal.LocalEnergy.Hot.integrable_negative_power_gradient p hρ hv hG hφ hvρ hφ0 hφ1
  let w : α → ℝ := fun y => -v y^(1-p.val)*(p.val*φ y^(p.val-1))
  have hwm : AEStronglyMeasurable w μ :=
    ((hv.aemeasurable.pow_const (1-p.val)).aestronglyMeasurable.neg).mul
      ((hφ.aemeasurable.pow_const (p.val-1)).aestronglyMeasurable.const_mul p.val)
  have hwb : ∀ᵐ y ∂μ, ‖w y‖ ≤ ρ^(1-p.val)*p.val := by
    filter_upwards [hvρ,hφ0,hφ1] with y hy h0 h1
    have hv0 := hρ.le.trans hy
    change ‖-v y^(1-p.val)*(p.val*φ y^(p.val-1))‖ ≤ _
    rw [norm_mul,norm_neg,Real.norm_of_nonneg (Real.rpow_nonneg hv0 _),
      Real.norm_of_nonneg (mul_nonneg p.pos.le (Real.rpow_nonneg h0 _))]
    exact mul_le_mul
      (Real.rpow_le_rpow_of_nonpos hρ hy (sub_nonpos.mpr p.one_lt.le))
      ((mul_le_mul_of_nonneg_left (Real.rpow_le_one h0 h1 (sub_nonneg.mpr p.one_lt.le))
        p.pos.le).trans_eq (mul_one _))
      (mul_nonneg p.pos.le (Real.rpow_nonneg h0 _)) (by positivity)
  have hWB : MemLp (fun y => w y • B y) p.q μ := by
    apply hB.of_le_mul (hwm.smul hB.aestronglyMeasurable) (c := ρ^(1-p.val)*p.val)
    filter_upwards [hwb] with y hy
    change ‖w y • B y‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  apply ((hA.const_mul (p.val-1)).add (PParabolic.Equation.Internal.integrable_pFlux_inner p hG hWB)).congr
  filter_upwards with y
  dsimp only [Pi.add_apply]
  have hself : inner ℝ (PParabolic.Equation.pFlux p (G y)) (G y) = ‖G y‖^p.val := by
    rw [real_inner_comm,PParabolic.Equation.Internal.inner_self_pFlux]
  rw [inner_add_right,inner_smul_right,inner_smul_right,inner_smul_right,
    hself]
  dsimp only [w]
  rw [inner_smul_right]
  ring

/-- Both literal physical densities are integrable on every original
compact interior cylinder; the state and gradient are the raw fields. -/
private theorem HasBoundedEnergyTrace.negative_power_physical_integrability
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    (hDc : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (a c : ℝ) (hsa : s < a) (hac : a < c) (hcT : c < T)
    (ρ : ℝ) (hρ : 0 < ρ) (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) :
    Integrable (fun y => (u y+ρ)^(-p.val)*‖G y‖^p.val*φ y.1^p.val)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) ∧
    Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y))
      ((φ y.1^p.val*((p.val-1)*(u y+ρ)^(-p.val))) • G y+
        (-(u y+ρ)^(1-p.val)) • ((p.val*φ y.1^(p.val-1)) • PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1)))
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) := by
  have hQ : closure D ×ˢ Icc a c ⊆ PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo s T := by
    intro y hy
    exact ⟨hD8 hy.1,⟨hsa.trans_le hy.2.1,hy.2.2.trans_lt hcT⟩⟩
  have hE := hu.1.1.2.2 D ho hDc a c hac hQ
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr
    (hDc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a c))))
  have hv : AEStronglyMeasurable (fun y => u y+ρ) μ := hE.value_memLp.aestronglyMeasurable.add_const ρ
  have hpm : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ => φ y.1) μ :=
    (hφ.continuous.comp continuous_fst).aestronglyMeasurable
  have hsub : D ×ˢ Ioo a c ⊆ PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo s T :=
    Set.prod_mono (subset_closure.trans hD8) (Ioo_subset_Ioo hsa.le hcT.le)
  have hnon : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo a c), 0 ≤ u y :=
    (hu.2.1.choose_spec.mono (fun _ hy => hy.1)).filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hvρ : ∀ᵐ y ∂μ, ρ ≤ u y+ρ := by
    have heq : μ = volume.restrict (D ×ˢ Ioo a c) := by
      simp only [μ,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rw [heq]
    exact hnon.mono (fun _ hy => le_add_of_nonneg_left hy)
  obtain ⟨K,hK⟩ := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hφ.of_le (by norm_num))).norm.bddAbove_range_of_hasCompactSupport
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcφ).norm
  have hB : MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1) p.q μ := by
    apply MemLp.of_bound ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hφ.of_le (by norm_num))).comp continuous_fst).aestronglyMeasurable K
    exact ae_of_all _ (fun y => hK (mem_range_self y.1))
  exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Hot.integrable_negative_power_gradient p hρ hv hE.gradient_memLp hpm hvρ
      (ae_of_all _ (fun y => hφ0 y.1)) (ae_of_all _ (fun y => hφ1 y.1)),
    PParabolic.Regularity.Internal.LocalEnergy.Hot.integrable_negative_power_flux p hρ hv hE.gradient_memLp hB hpm hvρ
      (ae_of_all _ (fun y => hφ0 y.1)) (ae_of_all _ (fun y => hφ1 y.1))⟩

/-- Uniform-in-rho negative-power energy for actual compact smooth cutoffs
on the ORIGINAL carrier. Constants precede all geometry and solution data.
The primitive is divided by p-2, matching the proved time chain exactly. -/
private theorem exists_smooth_negative_power_energy_constant (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (s T : ℝ)
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G →
    ∀ (D : Set (PParabolic.Space n)) (_ho : IsOpen D) (_hb : Bornology.IsBounded D),
    IsCompact (closure D) → closure D ⊆ PParabolic.euclideanBall 8 →
    ∀ a c : ℝ, s < a → a < c → c < T →
    ∀ ρ : ℝ, 0 < ρ → ∀ φ : PParabolic.Space n → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
    (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
    let Eρ := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c =>
      ∫ x, φ x^p.val*((u (x,t.val)+ρ)^(2-p.val)/(p.val-2)) ∂PParabolic.FunctionSpaces.spatialMeasure D
    let Kρ := fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
      ∫ x, (u (x,t.val)+ρ)^(-p.val)*‖G (x,t.val)‖^p.val*φ x^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
      Integrable (fun x => φ x^p.val*((u (x,t.val)+ρ)^(2-p.val)/(p.val-2))) (PParabolic.FunctionSpaces.spatialMeasure D)) ∧
    Integrable Kρ (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
    ∀ α β : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, a < α.val → α.val < β.val → β.val < c →
      Eρ β+(1/2:ℝ)*(∫ t, Kρ t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β) ≤
        Eρ α+C*(β.val-α.val)*(∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨C,hC,hY⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_negative_power_flux_lower_constant p hp
  refine ⟨C,hC,?_⟩
  intro n hn s T u G hu D ho hb hDc hD8 a c hsa hac hcT ρ hρ φ hφ hcφ hsφ hφ0 hφ1
  dsimp only
  let q := PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p φ
  obtain ⟨hI,hHint,henergy⟩ := (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.negative_power_tested_energy (hu := hu) hp D ho hb hDc hD8 a c hsa hac hcT ρ hρ
    q (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p hφ) (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_powerCutoff p hcφ)
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.tsupport_powerCutoff_subset p φ).trans hsφ)
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff_nonneg p φ hφ0) (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff_le_one p φ hφ0 hφ1))
  let A := fun y : PParabolic.Space n × ℝ => (u y+ρ)^(-p.val)*‖G y‖^p.val*φ y.1^p.val
  let B := fun y : PParabolic.Space n × ℝ => inner ℝ (PParabolic.Equation.pFlux p (G y))
    ((φ y.1^p.val*((p.val-1)*(u y+ρ)^(-p.val))) • G y+
      (-(u y+ρ)^(1-p.val)) • ((p.val*φ y.1^(p.val-1)) • PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1))
  let K := fun t : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x, A (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D
  let H := fun t : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x, B (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D
  obtain ⟨hAi,hBi⟩ := (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.negative_power_physical_integrability (hu := hu) D ho hDc hD8 a c hsa hac hcT
    ρ hρ φ hφ hcφ hφ0 hφ1)
  have hKi : Integrable K (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time (memLp_one_iff_integrable.mpr hAi.integral_prod_right))
  have hHi : Integrable H (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time (memLp_one_iff_integrable.mpr hBi.integral_prod_right))
  have hAB : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      Integrable (fun x => A (x,t.val)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      Integrable (fun x => B (x,t.val)) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have h := hAi.prod_left_ae.and hBi.prod_left_ae
    exact (ae_restrict_iff_subtype measurableSet_Ioo).mp h
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  obtain ⟨L,hL⟩ := (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hφ.of_le (by norm_num))).norm.bddAbove_range_of_hasCompactSupport
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcφ).norm
  have hgrad : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    MemLp.of_bound (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hφ.of_le (by norm_num))).aestronglyMeasurable L
      (ae_of_all _ (fun x => hL (mem_range_self x)))
  have hgradI : Integrable (fun x => ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    simpa only [PParabolic.Exponent.q_toReal] using hgrad.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hpoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (1/2:ℝ)*K t-C*(∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ H t := by
    filter_upwards [hAB] with t ht
    rw [← integral_const_mul,← integral_const_mul,← integral_sub (ht.1.const_mul _) (hgradI.const_mul _)]
    apply integral_mono_ae ((ht.1.const_mul _).sub (hgradI.const_mul _)) ht.2
    filter_upwards [(PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.nonneg_on_compact_slice (hu := hu) D hDc hD8 t.val
      ⟨hsa.trans t.property.1,t.property.2.trans hcT⟩)] with x hx
    calc
      _ = (1/2:ℝ)*(u (x,t.val)+ρ)^(-p.val)*‖G (x,t.val)‖^p.val*φ x^p.val-
          C*‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val := by dsimp only [Pi.sub_apply,A]; ring
      _ ≤ _ := hY n (G (x,t.val)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) (u (x,t.val)+ρ) (φ x)
        (add_pos_of_nonneg_of_pos hx hρ) (hφ0 x)
  refine ⟨hI,hKi,?_⟩
  intro α β haα hαβ hβc
  have he := henergy α β haα hαβ hβc
  have hHeq : (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
      ((q x*((p.val-1)*(u (x,t.val)+ρ)^(-p.val))) • G (x,t.val)+
        (-(u (x,t.val)+ρ)^(1-p.val)) • PParabolic.FunctionSpaces.smoothSpatialGradient q x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = H := by
    funext t
    apply integral_congr_ae
    filter_upwards with x
    rw [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.gradient_powerCutoff p hφ]
    rfl
  change _+_ ≤ 0 at he
  rw [hHeq] at he
  have hKs : Integrable K (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β) := hKi.integrableOn
  have hHs : Integrable H (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β) := hHi.integrableOn
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.Evolution.timeMeasure a c).restrict (PParabolic.FunctionSpaces.Internal.Evolution.timeSlice α β)))
  have hi := integral_mono_ae ((hKs.const_mul (1/2:ℝ)).sub (integrable_const
    (C*(∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)))) hHs (ae_restrict_of_ae hpoint)
  dsimp only [Pi.sub_apply] at hi
  rw [integral_sub (hKs.const_mul _) (integrable_const _),integral_const_mul,integral_const,smul_eq_mul,
    Measure.real,PParabolic.FunctionSpaces.Evolution.timeSliceMeasure,Measure.restrict_apply_univ,PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_timeSlice,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hαβ.le)] at hi
  dsimp only [q,PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff] at he
  change (∫ x, φ x^p.val*((u (x,β.val)+ρ)^(2-p.val)/(p.val-2)) ∂PParabolic.FunctionSpaces.spatialMeasure D)+
    (1/2:ℝ)*(∫ t, K t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β) ≤
    (∫ x, φ x^p.val*((u (x,α.val)+ρ)^(2-p.val)/(p.val-2)) ∂PParabolic.FunctionSpaces.spatialMeasure D)+
    C*(β.val-α.val)*(∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)
  change (1/2:ℝ)*(∫ t, K t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β)-
    (β.val-α.val)*(C*(∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)) ≤
    (∫ t, H t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β) at hi
  nlinarith only [he,hi]

/-- The source form of the smooth-weight estimate, with the literal
undivided negative-power endpoint energy and positive gradient coefficient. -/
private theorem exists_smooth_negative_power_source_energy_constant (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (s T : ℝ)
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G →
    ∀ (D : Set (PParabolic.Space n)) (_ho : IsOpen D) (_hb : Bornology.IsBounded D),
    IsCompact (closure D) → closure D ⊆ PParabolic.euclideanBall 8 →
    ∀ a c : ℝ, s < a → a < c → c < T →
    ∀ ρ : ℝ, 0 < ρ → ∀ φ : PParabolic.Space n → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
    (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
    let Eρ := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c =>
      ∫ x, φ x^p.val*(u (x,t.val)+ρ)^(2-p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D
    let Kρ := fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
      ∫ x, (u (x,t.val)+ρ)^(-p.val)*‖G (x,t.val)‖^p.val*φ x^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
      Integrable (fun x => φ x^p.val*(u (x,t.val)+ρ)^(2-p.val)) (PParabolic.FunctionSpaces.spatialMeasure D)) ∧
    Integrable Kρ (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
    ∀ α β : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, a < α.val → α.val < β.val → β.val < c →
      Eρ β+((p.val-2)/2)*(∫ t, Kρ t ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β) ≤
        Eρ α+C*(β.val-α.val)*(∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨C,hC,henergy⟩ := exists_smooth_negative_power_energy_constant p hp
  have hp2 : 0 < p.val-2 := sub_pos.mpr hp
  refine ⟨(p.val-2)*C,mul_pos hp2 hC,?_⟩
  intro n hn s T u G hu D ho hb hDc hD8 a c hsa hac hcT ρ hρ φ hφ hcφ hsφ hφ0 hφ1
  dsimp only
  obtain ⟨hI,hK,he⟩ := henergy n hn s T u G hu D ho hb hDc hD8 a c hsa hac hcT ρ hρ φ hφ hcφ hsφ hφ0 hφ1
  have hid (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
      (fun x => (p.val-2)*(φ x^p.val*((u (x,t.val)+ρ)^(2-p.val)/(p.val-2)))) =
        (fun x => φ x^p.val*(u (x,t.val)+ρ)^(2-p.val)) := by
    funext x
    field_simp
  have heq (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
      (p.val-2)*(∫ x, φ x^p.val*((u (x,t.val)+ρ)^(2-p.val)/(p.val-2)) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, φ x^p.val*(u (x,t.val)+ρ)^(2-p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [← integral_const_mul,hid t]
  refine ⟨?_,hK,?_⟩
  · intro t
    exact ((hI t).const_mul (p.val-2)).congr (ae_of_all _ (fun x => congrFun (hid t) x))
  · intro α β haα hαβ hβc
    have hm := mul_le_mul_of_nonneg_left (he α β haα hαβ hβc) hp2.le
    rw [mul_add,mul_add,heq β,heq α] at hm
    nlinarith only [hm]


/-- Spatial scalar rescaling retains the literal Euclidean gradient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.smoothSpatialGradient_const_mul {n : ℕ} {φ : PParabolic.Space n → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (b : ℝ) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => b*φ x) x = b • PParabolic.FunctionSpaces.smoothSpatialGradient φ x := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun x => b*φ x) x (PParabolic.FunctionSpaces.Internal.basisVec i) = b*fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec i)
  rw [((hφ.differentiable (by norm_num) x).hasFDerivAt.const_mul b).fderiv]
  rfl

/-- Bounded nonnegative weights preserve real power-energy convergence under
strong Lp convergence. All finite integrals are established internally. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.tendsto_weighted_norm_rpow_integral {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqt : q ≠ ⊤) {w : α → ℝ} {B : ℝ}
    (hw : AEStronglyMeasurable w μ) (hw0 : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hwB : ∀ᵐ x ∂μ, w x ≤ B) {f : ℕ → α → E} {g : α → E}
    (hf : ∀ j, MemLp (f j) q μ) (hg : MemLp g q μ)
    (ht : Tendsto (fun j => eLpNorm (fun x => f j x-g x) q μ) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, w x*‖f j x‖^q.toReal ∂μ) atTop
      (𝓝 (∫ x, w x*‖g x‖^q.toReal ∂μ)) := by
  have hq0 : q ≠ 0 := ne_of_gt (zero_lt_one.trans_le hq)
  have hwb : ∀ᵐ x ∂μ, ‖w x‖ ≤ B := by
    filter_upwards [hw0,hwB] with x h0 hB
    simpa only [Real.norm_of_nonneg h0] using hB
  have hi (v : α → E) (hv : MemLp v q μ) :
      Integrable (fun x => w x*‖v x‖^q.toReal) μ :=
    (hv.integrable_norm_rpow hq0 hqt).bdd_mul hw hwb
  have hn (v : α → E) : ∀ᵐ x ∂μ, 0 ≤ w x*‖v x‖^q.toReal :=
    hw0.mono (fun _ hx => mul_nonneg hx (Real.rpow_nonneg (norm_nonneg _) _))
  have heq (v : α → E) (hv : MemLp v q μ) := ofReal_integral_eq_lintegral_ofReal (hi v hv) (hn v)
  have h := PParabolic.Regularity.Internal.LocalEnergy.Power.tendsto_weighted_norm_rpow_source hq hqt hw hw0 hwB hf hg ht
  simp_rw [← heq _ (hf _),← heq _ hg] at h
  have hreal := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
  dsimp only [Function.comp_def] at hreal
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae (hn _))] using hreal

/-- Actual nonnegative smooth approximants of a compactly supported Sobolev
weight, retaining both its original scalar and physical-gradient Lp classes. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_nonneg_compact_sobolev_approximation {n : ℕ} (p : PParabolic.Exponent)
    {D K : Set (PParabolic.Space n)} (ho : IsOpen D) (z : PParabolic.Sobolev p ho)
    (hK : IsCompact K) (hKD : K ⊆ D)
    (hs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → z.val.fst x = 0)
    (hz0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.val.fst x) :
    ∃ φ : ℕ → PParabolic.Space n → ℝ,
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (φ j) ∧ HasCompactSupport (φ j) ∧
        tsupport (φ j) ⊆ D ∧ ∀ x, 0 ≤ φ j x) ∧
      Tendsto (fun j => eLpNorm (fun x => φ j x-z.val.fst x) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => PParabolic.FunctionSpaces.smoothSpatialGradient (φ j) x-z.val.snd x)
        p.q (PParabolic.FunctionSpaces.spatialMeasure D)) atTop (𝓝 0) := by
  obtain ⟨v,hv,hg⟩ := PParabolic.Sobolev.mem_zeroTraceGraph_of_compact_ae_support p ho z hK hKD hs
  have hv0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ v.toFun x := by
    filter_upwards [hz0,hv] with x hx hvx
    rw [← hvx]
    exact hx
  obtain ⟨φ,hφ,hlim,hgrad⟩ := PParabolic.FunctionSpaces.Internal.BoundaryTrace.exists_nonneg_supportedSmooth_physical_approximation p ho v hv0
  refine ⟨φ,hφ,?_,?_⟩
  · apply hlim.congr
    intro j
    exact eLpNorm_congr_ae (EventuallyEq.rfl.sub hv.symm)
  · apply hgrad.congr
    intro j
    apply eLpNorm_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]

/-- Smooth negative-power propagation has no imposed upper cutoff bound:
homogeneous rescaling cancels it from the structural energy constant. -/
private theorem exists_nonneg_smooth_negative_power_propagation_constant (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (s T : ℝ)
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G →
    ∀ (D : Set (PParabolic.Space n)) (_ho : IsOpen D) (_hb : Bornology.IsBounded D),
    IsCompact (closure D) → closure D ⊆ PParabolic.euclideanBall 8 →
    ∀ a c : ℝ, s < a → a < c → c < T →
    ∀ ρ : ℝ, 0 < ρ → ∀ φ : PParabolic.Space n → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
    (∀ x, 0 ≤ φ x) →
    let Eρ := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c =>
      ∫ x, φ x^p.val*(u (x,t.val)+ρ)^(2-p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
      Integrable (fun x => φ x^p.val*(u (x,t.val)+ρ)^(2-p.val)) (PParabolic.FunctionSpaces.spatialMeasure D)) ∧
    ∀ α β : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, a < α.val → α.val < β.val → β.val < c →
      Eρ β ≤
        Eρ α+C*(β.val-α.val)*(∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨C,hC,henergy⟩ := exists_smooth_negative_power_source_energy_constant p hp
  refine ⟨C,hC,?_⟩
  intro n hn s T u G hu D ho hb hDc hD8 a c hsa hac hcT ρ hρ φ hφ hcφ hsφ hφ0
  dsimp only
  obtain ⟨M,hM⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
  let b : ℝ := max 1 M
  have hbpos : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  let χ : PParabolic.Space n → ℝ := fun x => b⁻¹*φ x
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_const.mul hφ
  have hcχ : HasCompactSupport χ := hcφ.mul_left
  have hsχ : tsupport χ ⊆ D := tsupport_mul_subset_right.trans hsφ
  have hχ0 (x : PParabolic.Space n) : 0 ≤ χ x := mul_nonneg (inv_nonneg.mpr hbpos.le) (hφ0 x)
  have hχ1 (x : PParabolic.Space n) : χ x ≤ 1 := by
    have hx : φ x ≤ b := (le_abs_self _).trans ((hM (mem_range_self x)).trans (le_max_right _ _))
    change b⁻¹*φ x ≤ 1
    rw [inv_mul_le_iff₀ hbpos,mul_one]
    exact hx
  obtain ⟨hI,hK,he⟩ := henergy n hn s T u G hu D ho hb hDc hD8 a c hsa hac hcT ρ hρ χ hχ hcχ hsχ hχ0 hχ1
  have hbp : 0 < b^p.val := Real.rpow_pos_of_pos hbpos _
  have hprod : b^p.val*(b⁻¹)^p.val = 1 := by
    rw [← Real.mul_rpow hbpos.le (inv_nonneg.mpr hbpos.le),mul_inv_cancel₀ hbpos.ne',Real.one_rpow]
  have hscale (x : PParabolic.Space n) : b^p.val*(χ x)^p.val = φ x^p.val := by
    dsimp only [χ]
    rw [Real.mul_rpow (inv_nonneg.mpr hbpos.le) (hφ0 x),← mul_assoc,hprod,one_mul]
  have hval (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
      (fun x => b^p.val*(χ x^p.val*(u (x,t.val)+ρ)^(2-p.val))) =
        (fun x => φ x^p.val*(u (x,t.val)+ρ)^(2-p.val)) := by
    funext x
    rw [← mul_assoc,hscale]
  have hvalInt (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
      b^p.val*(∫ x, χ x^p.val*(u (x,t.val)+ρ)^(2-p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, φ x^p.val*(u (x,t.val)+ρ)^(2-p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [← integral_const_mul,hval]
  have hgrad (x : PParabolic.Space n) : b^p.val*‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖^p.val =
      ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.smoothSpatialGradient_const_mul hφ,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hbpos.le),
      Real.mul_rpow (inv_nonneg.mpr hbpos.le) (norm_nonneg _),← mul_assoc,hprod,one_mul]
  have hgradInt : b^p.val*(∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient φ x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ hgrad)
  refine ⟨fun t => ((hI t).const_mul (b^p.val)).congr
    (ae_of_all _ (fun x => congrFun (hval t) x)),?_⟩
  intro α β haα hαβ hβc
  have hK0 : 0 ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
      (∫ x, (u (x,t.val)+ρ)^(-p.val)*‖G (x,t.val)‖^p.val*χ x^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)
        ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure α β := by
    apply integral_nonneg
    intro t
    apply integral_nonneg_of_ae
    filter_upwards [(PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.nonneg_on_compact_slice (hu := hu) D hDc hD8 t.val
      ⟨hsa.trans t.property.1,t.property.2.trans hcT⟩)] with x hx
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (add_nonneg hx hρ.le) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (hχ0 x) _)
  have hdrop := (le_add_of_nonneg_right (mul_nonneg
    (div_nonneg (sub_nonneg.mpr hp.le) (by norm_num : (0:ℝ) ≤ 2)) hK0)).trans
      (he α β haα hαβ hβc)
  have hm := mul_le_mul_of_nonneg_left hdrop hbp.le
  rw [mul_add,hvalInt β,hvalInt α] at hm
  calc
    _ ≤ (∫ x, φ x^p.val*(u (x,α.val)+ρ)^(2-p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)+
        C*(β.val-α.val)*(b^p.val*(∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient χ x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
      nlinarith only [hm]
    _ = _ := by rw [hgradInt]

/-- The original raw trace supplies a measurable bounded regularized
negative-power weight at every closed time in an interior window. -/
private theorem HasBoundedEnergyTrace.negative_power_slice_weight
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} (hp : 2 < p.val) {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G) (D : Set (PParabolic.Space n))
    (hDc : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8)
    (ρ : ℝ) (hρ : 0 < ρ) (t : ℝ) (ht : t ∈ Ioo s T) :
    AEStronglyMeasurable (fun x => (u (x,t)+ρ)^(2-p.val)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (u (x,t)+ρ)^(2-p.val) ∧
        (u (x,t)+ρ)^(2-p.val) ≤ ρ^(2-p.val) := by
  have hm := ((PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) D hDc hD8 t ⟨ht.1.le,ht.2⟩)).1.aestronglyMeasurable
  refine ⟨((hm.add_const ρ).aemeasurable.pow_const (2-p.val)).aestronglyMeasurable,?_⟩
  filter_upwards [(PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.nonneg_on_compact_slice (hu := hu) D hDc hD8 t ht)] with x hx
  exact ⟨Real.rpow_nonneg (add_nonneg hx hρ.le) _,
    Real.rpow_le_rpow_of_nonpos hρ (le_add_of_nonneg_left hx) (sub_nonpos.mpr hp.le)⟩

/-- Negative-power propagation for the actual compact Sobolev weight.
The smooth approximants, their gradient energies and the endpoint limits are
constructed internally; no energy estimate or approximation is a premise. -/
private theorem exists_sobolev_negative_power_propagation_constant (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (s T : ℝ)
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G →
    ∀ (D : Set (PParabolic.Space n)) (ho : IsOpen D) (_hb : Bornology.IsBounded D),
    IsCompact (closure D) → closure D ⊆ PParabolic.euclideanBall 8 →
    ∀ a c : ℝ, s < a → a < c → c < T →
    ∀ (z : PParabolic.Sobolev p ho) (K : Set (PParabolic.Space n)), IsCompact K → K ⊆ D →
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → z.val.fst x = 0) →
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.val.fst x) →
    ∀ ρ : ℝ, 0 < ρ →
    let Eρ := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c =>
      ∫ x, (z.val.fst x)^p.val*(u (x,t.val)+ρ)^(2-p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
      Integrable (fun x => (z.val.fst x)^p.val*(u (x,t.val)+ρ)^(2-p.val)) (PParabolic.FunctionSpaces.spatialMeasure D)) ∧
    ∀ α β : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, a < α.val → α.val < β.val → β.val < c →
      Eρ β ≤ Eρ α+C*(β.val-α.val)*(∫ x, ‖z.val.snd x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨C,hC,henergy⟩ := exists_nonneg_smooth_negative_power_propagation_constant p hp
  refine ⟨C,hC,?_⟩
  intro n hn s T u G hu D ho hb hDc hD8 a c hsa hac hcT z K hK hKD hs hz0 ρ hρ
  dsimp only
  obtain ⟨φ,hφ,hv,hg⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_nonneg_compact_sobolev_approximation p ho z hK hKD hs hz0
  have hφLp (j : ℕ) : MemLp (φ j) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ((hφ j).1.continuous.memLp_of_hasCompactSupport (hφ j).2.1).restrict D
  have hgradLp (j : ℕ) : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient (φ j)) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hφ j).1 (hφ j).2.1
  have htime (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) : t.val ∈ Ioo s T :=
    ⟨hsa.trans_le t.property.1,t.property.2.trans_lt hcT⟩
  have hweight (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :=
    (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.negative_power_slice_weight (hu := hu) hp D hDc hD8 ρ hρ t.val (htime t))
  have hnorm (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
      (fun x => (u (x,t.val)+ρ)^(2-p.val)*‖z.val.fst x‖^p.val) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => (z.val.fst x)^p.val*(u (x,t.val)+ρ)^(2-p.val)) := by
    filter_upwards [hz0] with x hx
    rw [Real.norm_of_nonneg hx,mul_comm]
  have hI (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) :
      Integrable (fun x => (z.val.fst x)^p.val*(u (x,t.val)+ρ)^(2-p.val)) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have hi : Integrable (fun x => ‖z.val.fst x‖^p.val) (PParabolic.FunctionSpaces.spatialMeasure D) := by
      simpa only [PParabolic.Exponent.q_toReal] using
        (Lp.memLp z.val.fst).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    have hwB : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ‖(u (x,t.val)+ρ)^(2-p.val)‖ ≤ ρ^(2-p.val) := by
      filter_upwards [(hweight t).2] with x hx
      simpa only [Real.norm_of_nonneg hx.1] using hx.2
    exact (hi.bdd_mul (hweight t).1 hwB).congr (hnorm t)
  have hE (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) : Tendsto
      (fun j => ∫ x, (φ j x)^p.val*(u (x,t.val)+ρ)^(2-p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) atTop
      (𝓝 (∫ x, (z.val.fst x)^p.val*(u (x,t.val)+ρ)^(2-p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
    have ht := PParabolic.Regularity.Internal.LocalEnergy.Hot.tendsto_weighted_norm_rpow_integral (Fact.out : 1 ≤ p.q) p.q_lt_top.ne
      (hweight t).1 ((hweight t).2.mono (fun _ hx => hx.1))
      ((hweight t).2.mono (fun _ hx => hx.2)) hφLp (Lp.memLp z.val.fst) hv
    simp only [PParabolic.Exponent.q_toReal] at ht
    rw [integral_congr_ae (hnorm t)] at ht
    apply ht.congr
    intro j
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.norm_of_nonneg ((hφ j).2.2.2 x),mul_comm]
  have hgrad : Tendsto (fun j => ∫ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient (φ j) x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)
      atTop (𝓝 (∫ x, ‖z.val.snd x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
    have ht := PParabolic.Regularity.Internal.LocalEnergy.Hot.tendsto_weighted_norm_rpow_integral (Fact.out : 1 ≤ p.q) p.q_lt_top.ne
      (w := fun _ : PParabolic.Space n => 1) (B := 1) aestronglyMeasurable_const (ae_of_all _ (fun _ => zero_le_one))
      (ae_of_all _ (fun _ => le_rfl)) hgradLp (Lp.memLp z.val.snd) hg
    simpa only [PParabolic.Exponent.q_toReal,one_mul] using ht
  refine ⟨hI,?_⟩
  intro α β haα hαβ hβc
  apply le_of_tendsto_of_tendsto' (hE β) ((hE α).add (hgrad.const_mul (C*(β.val-α.val))))
  intro j
  exact (henergy n hn s T u G hu D ho hb hDc hD8 a c hsa hac hcT ρ hρ (φ j)
    (hφ j).1 (hφ j).2.1 (hφ j).2.2.1 (hφ j).2.2.2).2 α β haα hαβ hβc

/-- Zero-safe rho removal for the PDE propagation estimate with the actual
Sobolev weight. Extended powers retain infinite negative energy at zeros;
no positive lower bound or finite initial-energy hypothesis is supplied. -/
private theorem exists_sobolev_negative_power_extended_propagation_constant (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (s T : ℝ)
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G →
    ∀ (D : Set (PParabolic.Space n)) (ho : IsOpen D) (_hb : Bornology.IsBounded D),
    IsCompact (closure D) → closure D ⊆ PParabolic.euclideanBall 8 →
    ∀ a c : ℝ, s < a → a < c → c < T →
    ∀ (z : PParabolic.Sobolev p ho) (K : Set (PParabolic.Space n)), IsCompact K → K ⊆ D →
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ K → z.val.fst x = 0) →
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.val.fst x) →
    ∀ α β : PParabolic.FunctionSpaces.Evolution.ClosedTime a c, a < α.val → α.val < β.val → β.val < c →
      (∫⁻ x, (ENNReal.ofReal (u (x,β.val)))^(2-p.val)*ENNReal.ofReal ((z.val.fst x)^p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      (∫⁻ x, (ENNReal.ofReal (u (x,α.val)))^(2-p.val)*ENNReal.ofReal ((z.val.fst x)^p.val)
        ∂PParabolic.FunctionSpaces.spatialMeasure D)+
      ENNReal.ofReal (C*(β.val-α.val)*(∫ x, ‖z.val.snd x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
  obtain ⟨C,hC,henergy⟩ := exists_sobolev_negative_power_propagation_constant p hp
  refine ⟨C,hC,?_⟩
  intro n hn s T u G hu D ho hb hDc hD8 a c hsa hac hcT z K hK hKD hs hz0 α β haα hαβ hβc
  let ρ : ℕ → ℝ := fun j => 1/((j:ℝ)+1)
  have hρpos (j : ℕ) : 0 < ρ j := by dsimp only [ρ]; positivity
  have hρanti : Antitone ρ := by
    intro i j hij
    apply one_div_le_one_div_of_le (by positivity)
    have hijR : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
    linarith only [hijR]
  have hρlim : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htime (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) : t.val ∈ Ioo s T :=
    ⟨hsa.trans_le t.property.1,t.property.2.trans_lt hcT⟩
  have hu0 (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.nonneg_on_compact_slice (hu := hu) D hDc hD8 t.val (htime t))
  have hum (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) : AEMeasurable (fun x => u (x,t.val)) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    ((PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) D hDc hD8 t.val ⟨(htime t).1.le,(htime t).2⟩)).1.aestronglyMeasurable.aemeasurable
  have hwm : AEMeasurable (fun x => (z.val.fst x)^p.val) (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (Lp.memLp z.val.fst).aestronglyMeasurable.aemeasurable.pow_const _
  have hlim (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) := PParabolic.Regularity.Internal.LocalEnergy.Hot.negative_power_regularization_lintegral (PParabolic.FunctionSpaces.spatialMeasure D)
    (fun x => u (x,t.val)) (fun x => (z.val.fst x)^p.val) p.val hp (hum t) hwm (hu0 t)
    ρ hρpos hρanti hρlim
  have hEnon (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) (j : ℕ) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (z.val.fst x)^p.val*(u (x,t.val)+ρ j)^(2-p.val) := by
    filter_upwards [hz0,hu0 t] with x hz hx
    exact mul_nonneg (Real.rpow_nonneg hz _) (Real.rpow_nonneg (add_nonneg hx (hρpos j).le) _)
  have heq (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c) (j : ℕ) :
      ENNReal.ofReal (∫ x, (z.val.fst x)^p.val*(u (x,t.val)+ρ j)^(2-p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫⁻ x, ENNReal.ofReal ((u (x,t.val)+ρ j)^(2-p.val))*ENNReal.ofReal ((z.val.fst x)^p.val)
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    have hi := (henergy n hn s T u G hu D ho hb hDc hD8 a c hsa hac hcT z K hK hKD hs hz0
      (ρ j) (hρpos j)).1 t
    rw [ofReal_integral_eq_lintegral_ofReal hi (hEnon t j)]
    apply lintegral_congr_ae
    filter_upwards [hz0] with x hz
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hz _),mul_comm]
  have herr : 0 ≤ C*(β.val-α.val)*(∫ x, ‖z.val.snd x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) :=
    mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr hαβ.le))
      (integral_nonneg (fun _ => Real.rpow_nonneg (norm_nonneg _) _))
  apply le_of_tendsto_of_tendsto' (hlim β) ((hlim α).add tendsto_const_nhds)
  intro j
  have he := (henergy n hn s T u G hu D ho hb hDc hD8 a c hsa hac hcT z K hK hKD hs hz0
    (ρ j) (hρpos j)).2 α β haα hαβ hβc
  have h := ENNReal.ofReal_le_ofReal he
  rw [ENNReal.ofReal_add (integral_nonneg_of_ae (hEnon α j)) herr,heq β j,heq α j] at h
  exact h

/-- The source's literal separating profile controls its initial negative
energy, including u=0, without a supplied lower-bound or energy estimate. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.separator_initial_negative_power_bound (p L u φ : ℝ) (hp : 2 < p)
    (hL : 0 < L) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) :
    (ENNReal.ofReal u)^(2-p)*
      ENNReal.ofReal ((φ*(1-min 1 (2*max (L-u) 0/L)))^p) ≤
        ENNReal.ofReal ((L/2)^(2-p)) := by
  by_cases hlo : u ≤ L/2
  · rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.separator_profile_low L u φ hL hlo,Real.zero_rpow (by linarith only [hp] : p ≠ 0),
      ENNReal.ofReal_zero,mul_zero]
    exact bot_le
  · have hLu : L/2 ≤ u := (lt_of_not_ge hlo).le
    have hL2 : 0 < L/2 := half_pos hL
    have hu : 0 < u := hL2.trans_le hLu
    have hψ := PParabolic.Regularity.Internal.LocalEnergy.Hot.separator_profile_bounds L u φ hL hφ0 hφ1
    have hψp : ENNReal.ofReal ((φ*(1-min 1 (2*max (L-u) 0/L)))^p) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.rpow_le_one hψ.1 hψ.2 (by linarith only [hp]))
    rw [ENNReal.ofReal_rpow_of_pos hu]
    calc
      _ ≤ ENNReal.ofReal (u^(2-p))*1 := mul_le_mul_of_nonneg_left hψp bot_le
      _ = ENNReal.ofReal (u^(2-p)) := mul_one _
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hL2 hLu (sub_nonpos.mpr hp.le))

/-- Integrated initial control for the literal source separator. No positive
state restriction is imposed on the zero-weight part of the domain. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.separator_initial_negative_power_lintegral_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u φ : α → ℝ) (p L : ℝ) (hp : 2 < p) (hL : 0 < L)
    (hφ0 : ∀ᵐ x ∂μ, 0 ≤ φ x) (hφ1 : ∀ᵐ x ∂μ, φ x ≤ 1) :
    (∫⁻ x, (ENNReal.ofReal (u x))^(2-p)*
      ENNReal.ofReal ((φ x*(1-min 1 (2*max (L-u x) 0/L)))^p) ∂μ) ≤
        ENNReal.ofReal ((L/2)^(2-p))*μ univ := by
  calc
    _ ≤ ∫⁻ _ : α, ENNReal.ofReal ((L/2)^(2-p)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hφ0,hφ1] with x h0 h1
      exact PParabolic.Regularity.Internal.LocalEnergy.Hot.separator_initial_negative_power_bound p L (u x) (φ x) hp hL h0 h1
    _ = _ := lintegral_const _

/-- Finite negative-power propagation for the literal
separator. The Sobolev object is only its value/gradient representation; its
initial energy is proved from the literal definition, not assumed. -/
private theorem exists_literal_separator_negative_power_propagation_constant (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n) (s T : ℝ)
      (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G →
    ∀ (D : Set (PParabolic.Space n)) (ho : IsOpen D) (_hb : Bornology.IsBounded D),
    IsCompact (closure D) → closure D ⊆ PParabolic.euclideanBall 8 →
    ∀ a c : ℝ, s < a → a < c → c < T →
    ∀ (L : ℝ), 0 < L → ∀ (φ : PParabolic.Space n → ℝ),
    HasCompactSupport φ → tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) → (∀ x, φ x ≤ 1) →
    ∀ (z : PParabolic.Sobolev p ho) (α β : PParabolic.FunctionSpaces.Evolution.ClosedTime a c),
    a < α.val → α.val < β.val → β.val < c →
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, z.val.fst x =
      φ x*(1-min 1 (2*max (L-u (x,α.val)) 0/L))) →
    (∫⁻ x, (ENNReal.ofReal (u (x,β.val)))^(2-p.val)*ENNReal.ofReal ((z.val.fst x)^p.val)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ ENNReal.ofReal ((L/2)^(2-p.val))*(PParabolic.FunctionSpaces.spatialMeasure D) univ+
        ENNReal.ofReal (C*(β.val-α.val)*(∫ x, ‖z.val.snd x‖^p.val ∂PParabolic.FunctionSpaces.spatialMeasure D)) := by
  obtain ⟨C,hC,hprop⟩ := exists_sobolev_negative_power_extended_propagation_constant p hp
  refine ⟨C,hC,?_⟩
  intro n hn s T u G hu D ho hb hDc hD8 a c hsa hac hcT L hL φ hcφ hsφ hφ0 hφ1 z α β haα hαβ hβc hz
  have hs : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, x ∉ tsupport φ → z.val.fst x = 0 := by
    filter_upwards [hz] with x hx
    intro hxs
    rw [hx,image_eq_zero_of_notMem_tsupport hxs,zero_mul]
  have hz0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ z.val.fst x := by
    filter_upwards [hz] with x hx
    rw [hx]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Hot.separator_profile_bounds L (u (x,α.val)) (φ x) hL (hφ0 x) (hφ1 x)).1
  have he := hprop n hn s T u G hu D ho hb hDc hD8 a c hsa hac hcT z (tsupport φ)
    hcφ.isCompact hsφ hs hz0 α β haα hαβ hβc
  have hi : (∫⁻ x, (ENNReal.ofReal (u (x,α.val)))^(2-p.val)*ENNReal.ofReal ((z.val.fst x)^p.val)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ ENNReal.ofReal ((L/2)^(2-p.val))*(PParabolic.FunctionSpaces.spatialMeasure D) univ := by
    calc
      _ = ∫⁻ x, (ENNReal.ofReal (u (x,α.val)))^(2-p.val)*
          ENNReal.ofReal ((φ x*(1-min 1 (2*max (L-u (x,α.val)) 0/L)))^p.val) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
        lintegral_congr_ae (hz.mono (fun _ hx => by rw [hx]))
      _ ≤ _ := PParabolic.Regularity.Internal.LocalEnergy.Hot.separator_initial_negative_power_lintegral_bound (PParabolic.FunctionSpaces.spatialMeasure D)
        (fun x => u (x,α.val)) φ p.val L hp hL (ae_of_all _ hφ0) (ae_of_all _ hφ1)
  exact he.trans (add_le_add hi le_rfl)

end Wiener.LocalEnergy.Hot
namespace Wiener.LocalEnergy.Hot
/-- Scaled one-step expansion on the original hot energy carrier with the stated
safe loss. The constants precede the ambient, solution, center, radius, height,
and time data. -/
private theorem HasBoundedEnergyTrace.intrinsic_time_adapter
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} (hp : 2 < p.val)
    {T0 : ℝ} (hT0 : 0 < T0) {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 T0 u G) (N : ℝ) (hN : 0 < N) :
    let L : ℝ := N^(2-p.val)
    let Tn : ℝ := T0/L
    let U : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall 8 ×ˢ Ioo 0 T0
    let un : PParabolic.Space n × ℝ → ℝ := fun z => u (z.1,L*z.2)/N
    let Gn : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => N⁻¹ • G (z.1,L*z.2)
    let Un : Set (PParabolic.Space n × ℝ) := (fun z => (z.1,L*z.2)) ⁻¹' U
    IsOpen Un ∧
      (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 Tn ⊆ Un) ∧
      PParabolic.IsWeakSupersolutionWith p Un un Gn ∧
      (∀ᵐ y ∂volume.restrict Un, 0 ≤ un y) ∧
      MemLp un ∞ (volume.restrict Un) ∧
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        (PParabolic.euclideanBall 4) 0 Tn un Gn ∧
      (∀ r : ℝ, 0 < r → r < 4 →
        MemLp (fun x => un (x,0)) 2 (volume.restrict (PParabolic.euclideanBall (n := n) r)) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ a in Ioo 0 h, eLpNorm (fun x => un (x,a)-un (x,0)) 2
            (volume.restrict (PParabolic.euclideanBall (n := n) r))) (𝓝[>] 0) (𝓝 0)) := by
  let L : ℝ := N^(2-p.val)
  let Tn : ℝ := T0/L
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall 8 ×ˢ Ioo 0 T0
  have hL : 0 < L := Real.rpow_pos_of_pos hN _
  have hTn : 0 < Tn := div_pos hT0 hL
  have hLT : L*Tn = T0 := by
    dsimp only [Tn]
    exact mul_div_cancel₀ T0 hL.ne'
  have h48 : PParabolic.euclideanBall (n := n) 4 ⊆ PParabolic.euclideanBall 8 := by
    intro x hx
    change PParabolic.spatialLength x < 4 at hx
    change PParabolic.spatialLength x < 8
    exact hx.trans (by norm_num)
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall 8).prod isOpen_Ioo
  have hambient : PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (L*Tn) ⊆ U := by
    intro z hz
    exact ⟨h48 hz.1, by simpa only [hLT] using hz.2⟩
  obtain ⟨M,hM⟩ := hu.2.1
  have hnonneg : ∀ᵐ z ∂volume.restrict U, 0 ≤ u z := by
    filter_upwards [hM] with z hz
    exact hz.1
  have hbound : MemLp u ∞ (volume.restrict U) := by
    apply memLp_top_of_bound hu.1.1.1 (max M 0)
    filter_upwards [hM] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2.trans (le_max_left M 0)
  have hpaths8 := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_source_energy_paths (hu := hu) hp)
  have hpaths4 : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.euclideanBall 4) 0 (L*Tn) u G := by
    intro D hD hb hDc hD4 a c ha hac hc
    have hc0 : c < T0 := by simpa only [hLT] using hc
    exact hpaths8 D hD hb hDc (hD4.trans h48) a c ha hac hc0
  have hzero : ∀ r : ℝ, 0 < r → r < 4 →
      MemLp (fun x => u (x,0)) 2 (volume.restrict (PParabolic.euclideanBall (n := n) r)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,a)-u (x,0)) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) r))) (𝓝[>] 0) (𝓝 0) := by
    intro r hr hr4
    have hslice := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.right_lebesgue_slice (hu := hu) r 0 hr
      (lt_trans hr4 (by norm_num : (4:ℝ) < 8)) ⟨le_rfl,hT0⟩)
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice, PParabolic.FunctionSpaces.quantitativePhysicalBall,
      sub_zero, PParabolic.euclideanBall, zero_add, one_mul] using hslice
  have hred := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.one_step_intrinsic_reduction hn p hp N Tn hN hTn U hU
    hambient u G hu.1 hnonneg hbound hpaths4 hzero
  rcases hred with ⟨hopen,hcover,hraw,hnormalized,hbounded,hpaths,htrace,_,_,_,_⟩
  exact ⟨hopen,hcover,hraw,hnormalized,hbounded,hpaths,htrace⟩

end Wiener.LocalEnergy.Hot


namespace Wiener.LocalEnergy.Scaling

/-- A Raw supersolution on a physical cylinder pulls back to the normalized
cylinder under an arbitrary positive spatial and temporal affine map. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.raw_supersolution_scaled_ball {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (t0 : ℝ) {R T K r a b : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hK : 0 < K)
    (hscale : T * K^(p.val-2) / R^p.val = 1)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r) ×ˢ Ioo (t0+T*a) (t0+T*b)) u G) :
    PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall r ×ˢ Ioo a b)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u) (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K G) := by
  have hsource : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
      (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r) ×ˢ Ioo (t0+T*a) (t0+T*b)) u G := hu.1
  have hdomain : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r) = PParabolic.euclideanBall r :=
    PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR r
  have htimeDomain : PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 T ⁻¹' Ioo (t0+T*a) (t0+T*b) = Ioo a b :=
    PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 hT a b
  have hsourceValue : AEStronglyMeasurable u
      ((volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r))).prod
        (volume.restrict (Ioo (t0+T*a) (t0+T*b)))) := by
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using hsource.1
  have hsourceGradient : AEStronglyMeasurable G
      ((volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r))).prod
        (volume.restrict (Ioo (t0+T*a) (t0+T*b)))) := by
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using hsource.2.1
  have hvalue : AEStronglyMeasurable (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u)
      (volume.restrict (PParabolic.euclideanBall r ×ˢ Ioo a b)) := by
    have hmeas := (PParabolic.Equation.Internal.LocalEnergy.Scaling.aestronglyMeasurable_affineSpaceTime_iff x0 t0 hR hT
      (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r)) (Ioo (t0+T*a) (t0+T*b)) u).2 hsourceValue
    rw [hdomain, htimeDomain] at hmeas
    change AEStronglyMeasurable (K⁻¹ • (u ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T)) _
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using hmeas.const_smul K⁻¹
  have hgradient : AEStronglyMeasurable (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K G)
      (volume.restrict (PParabolic.euclideanBall r ×ˢ Ioo a b)) := by
    have hmeas := (PParabolic.Equation.Internal.LocalEnergy.Scaling.aestronglyMeasurable_affineSpaceTime_iff x0 t0 hR hT
      (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r)) (Ioo (t0+T*a) (t0+T*b)) G).2 hsourceGradient
    rw [hdomain, htimeDomain] at hmeas
    change AEStronglyMeasurable ((R/K) • (G ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T)) _
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using hmeas.const_smul (R/K)
  refine ⟨⟨hvalue, hgradient, ?_⟩, ?_⟩
  · intro D hD hDc c d hcd hsub
    let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR
    have hEopen : IsOpen (e '' D) := e.isOpenMap D hD
    have hEcompact : IsCompact (closure (e '' D)) := by
      rw [← e.image_closure]
      exact hDc.image e.continuous
    have hEclosure : closure (e '' D) = e '' closure D := (e.image_closure D).symm
    have hEsub : closure (e '' D) ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r) := by
      rw [hEclosure]
      rintro z ⟨x,hx,rfl⟩
      have hx' : x ∈ PParabolic.euclideanBall r := by
        have hmem : (x,c) ∈ closure D ×ˢ Icc c d := ⟨hx, ⟨le_rfl, hcd.le⟩⟩
        exact (hsub hmem).1
      have hx'' : x ∈ PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r) := by
        rw [hdomain]
        exact hx'
      exact hx''
    have htime0 : t0+T*c < t0+T*d := by nlinarith [hcd,hT]
    have hsourceWindow : closure (e '' D) ×ˢ Icc (t0+T*c) (t0+T*d) ⊆
        PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r) ×ˢ Ioo (t0+T*a) (t0+T*b) := by
      rintro z ⟨hzx,hzt⟩
      obtain ⟨x,hx,hxz⟩ := by rw [hEclosure] at hzx; exact hzx
      have htimeN : (z.2-t0)/T ∈ Icc c d := by
        constructor
        · rw [le_div_iff₀ hT]
          linarith only [hzt.1]
        · rw [div_le_iff₀ hT]
          linarith only [hzt.2]
      have hpairMem : (x,(z.2-t0)/T) ∈ closure D ×ˢ Icc c d := ⟨hx, htimeN⟩
      have hpair := hsub hpairMem
      refine ⟨?_, ?_⟩
      · have hxball : e x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r) := by
          have hxpre : x ∈ PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r) := by
            rw [hdomain]
            exact hpair.1
          exact hxpre
        rw [← hxz]
        exact hxball
      · have hzformula : z.2 = t0 + T*((z.2-t0)/T) := by field_simp [hT.ne']; ring
        rw [hzformula]
        exact ⟨by nlinarith [hpair.2.1,hT], by nlinarith [hpair.2.2,hT]⟩
    have hsourceEnergy := hsource.2.2 (e '' D) hEopen hEcompact
      (t0+T*c) (t0+T*d) htime0 hsourceWindow
    have hscaledEnergy := PParabolic.Equation.Internal.LocalEnergy.Scaling.hasEnergyOn_scaled hsourceEnergy x0 t0 hR hT hK
    have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' (e '' D) = D := e.injective.preimage_image D
    have hc : (t0+T*c-t0)/T = c := by field_simp [hT.ne']; ring
    have hd' : (t0+T*d-t0)/T = d := by field_simp [hT.ne']; ring
    rw [hpre,hc,hd'] at hscaledEnergy
    exact hscaledEnergy
  · intro φ hφ
    have ha : (t0+T*a-t0)/T = a := by field_simp [hT.ne']; ring
    have hb : (t0+T*b-t0)/T = b := by field_simp [hT.ne']; ring
    let φ' : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.spaceTimeCylinder (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r))
          ((t0+T*a-t0)/T) ((t0+T*b-t0)/T)) :=
      ⟨φ.val, by simpa only [hdomain, ha, hb, PParabolic.spaceTimeCylinder] using φ.property⟩
    let ψ : PParabolic.Analysis.smoothTestSubmodule
        (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r) ×ˢ Ioo (t0+T*a) (t0+T*b)) :=
      ⟨PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 t0 R T φ', PParabolic.Equation.Internal.LocalEnergy.Scaling.pushedTest_mem x0 t0 hR hT
        (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r)) (t0+T*a) (t0+T*b) φ'⟩
    have hsame : φ'.val = φ.val := rfl
    have hpos : ∀ z, 0 ≤ ψ.val z := by
      intro z
      change 0 ≤ PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 t0 R T φ'.val z
      rw [hsame]
      exact hφ (R⁻¹ • (z.1-x0), (z.2-t0)/T)
    have hraw := hu.2 ψ hpos
    have hraw' : 0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r)) (t0+T*a) (t0+T*b) := by
      simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
        ← Measure.volume_eq_prod] using hraw
    have hscaled := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_weakIntegrand_scaled p x0 t0 hR hT hK hscale
      (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r)) (t0+T*a) (t0+T*b) u G φ'.property.1
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r))
        ((t0+T*a-t0)/T) ((t0+T*b-t0)/T) =
        PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) a b := by
      simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, hdomain, ha, hb]
    have htarget_eq :
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u)
          (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K G) φ.val z
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) a b) =
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u)
          (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K G) φ'.val z
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
            (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r))
            ((t0+T*a-t0)/T) ((t0+T*b-t0)/T)) := by
      calc
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u)
            (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K G) φ'.val z
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) a b := by rw [← hsame]
        _ = _ := by rw [← hmeasure]
    have hmain : 0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
        (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u) (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K G) φ.val z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r) a b := by
      rw [htarget_eq, hscaled]
      exact mul_nonneg (mul_nonneg (div_pos hT hK).le
        (inv_pos.mpr (mul_pos (pow_pos hR n) hT)).le) hraw'
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
      ← Measure.volume_eq_prod] using hmain

end Wiener.LocalEnergy.Scaling

namespace Wiener.LocalEnergy.Weak

/-- Restriction of raw source data to a smaller open carrier preserves its
literal energy and test inequality. -/
theorem _root_.PParabolic.IsWeakSupersolutionWith.restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p U u G) (hVU : V ⊆ U)
    (_hV : IsOpen V) : PParabolic.IsWeakSupersolutionWith p V u G := by
  refine ⟨?_, ?_⟩
  · refine ⟨h.1.1.mono_measure (Measure.restrict_mono hVU le_rfl),
      h.1.2.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
    intro D hD hDc a b hab hQ
    apply h.1.2.2 D hD hDc a b hab
    intro z hz
    exact hVU (hQ hz)
  · intro φ hφ
    let φU : PParabolic.Analysis.smoothTestSubmodule U :=
      ⟨φ.val, φ.property.1, φ.property.2.1, φ.property.2.2.trans hVU⟩
    have hsign := h.2 φU hφ
    have hVeq : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict V) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val
        (fun hmem => hz (φ.property.2.2 hmem))
    have hUeq : (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φU.val z ∂volume.restrict U) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φU.val z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φU.val
        (fun hmem => hz (φU.property.2.2 hmem))
    have hval : φU.val = φ.val := rfl
    rw [hval] at hUeq
    calc
      0 ≤ ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume := by
        rw [← hUeq]
        exact hsign
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict V := hVeq.symm

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Hot

/-- Assuming a bounded energy trace `hu`, affine rescaling gives a weak
supersolution on the hot cylinder, while the local energy paths and slice
traces remain indexed by the physical spatial domain. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.affine_window_adapter {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} {s T : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hp : 2 < p.val) (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (y : PParabolic.Space n) (r N t Tδ : ℝ)
    (hr : 0 < r) (hN : 0 < N) (_hTδ : 0 < Tδ)
    (ht : t ∈ Ico s T)
    (hball : PParabolic.FunctionSpaces.quantitativePhysicalBall y (4*r) ⊆ PParabolic.euclideanBall 8)
    (hwindow : t + Tδ*(N^(2-p.val)*r^p.val) ≤ T) :
    PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall 4 ×ˢ Ioo 0 Tδ)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y t r (N^(2-p.val)*r^p.val) N u)
      (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y t r (N^(2-p.val)*r^p.val) N G) ∧
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.FunctionSpaces.quantitativePhysicalBall y (4*r))
      t (t+Tδ*(N^(2-p.val)*r^p.val)) u G ∧
    ∀ D : Set (PParabolic.Space n), IsCompact (closure D) →
      closure D ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall y (4*r) →
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      Tendsto (fun τ => eLpNorm (fun x => u (x,τ)-u (x,t)) 2 (volume.restrict D))
        (𝓝[Ico s T] t) (𝓝 0) ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice D u t 1 := by
  let τ : ℝ := N^(2-p.val)*r^p.val
  have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hr _)
  have hQ : PParabolic.FunctionSpaces.quantitativePhysicalBall y (4*r) ×ˢ Ioo t (t+Tδ*τ) ⊆
      PParabolic.euclideanBall 8 ×ˢ Ioo s T := by
    intro z hz
    refine ⟨hball hz.1, ?_⟩
    exact ⟨lt_of_le_of_lt ht.1 hz.2.1, lt_of_lt_of_le hz.2.2 (by
      simpa only [τ] using hwindow)⟩
  have hrawQ := hu.1.restrict_open hQ
    ((PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (4*r)).prod isOpen_Ioo)
  have hscale : τ*N^(p.val-2)/(r^p.val) = 1 := by
    dsimp only [τ]
    have hrp : r^p.val ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    field_simp [hrp]
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.intrinsic_time_amplitude_balance p.val N hN]
  have hrawScaled := PParabolic.Regularity.Internal.LocalEnergy.Scaling.raw_supersolution_scaled_ball p y t hr hτ hN hscale
    u G (r := 4) (a := 0) (b := Tδ) (by
      simpa only [zero_mul, add_zero, mul_comm] using hrawQ)
  have hpaths8 := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_source_energy_paths (hu := hu) hp)
  have hpaths : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.FunctionSpaces.quantitativePhysicalBall y (4*r))
      t (t+Tδ*τ) u G := by
    intro D hD hb hDc hDsub a c hta hac hcT
    have hD8 : closure D ⊆ PParabolic.euclideanBall 8 := hDsub.trans hball
    exact hpaths8 D hD hb hDc hD8 a c
      (lt_of_le_of_lt ht.1 hta) hac (lt_of_lt_of_le hcT (by simpa only [τ] using hwindow))
  refine ⟨hrawScaled, hpaths, ?_⟩
  intro D hDc hDsub
  have htrace := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) D hDc (hDsub.trans hball) t ht)
  have hslice := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.right_lebesgue_slice_on_compact (hu := hu) D hDc (hDsub.trans hball) t ht)
  exact ⟨htrace.1, htrace.2, hslice⟩

end Wiener.LocalEnergy.Hot

namespace Wiener.LocalEnergy.Scaling

/-- Arbitrary positive affine space/time and amplitude scaling preserves
the actual right strong L2 trace, on the literal transformed spatial set. -/
private theorem affine_strong_l2_right_trace {n : ℕ}
    (x0 : PParabolic.Space n) (t0 s T : ℝ) (ht0 : t0 ∈ Ico s T)
    {R τ K : ℝ} (hR : 0 < R) (hτ : 0 < τ)
    (D : Set (PParabolic.Space n)) (u : PParabolic.Space n × ℝ → ℝ)
    (hm : MemLp (fun x => u (x,t0)) 2 (volume.restrict D))
    (ht : Tendsto (fun t => eLpNorm (fun x => u (x,t)-u (x,t0)) 2 (volume.restrict D))
      (𝓝[Ico s T] t0) (𝓝 0)) :
    MemLp (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,0)) 2
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) ∧
    Tendsto (fun h => eLpNorm
      (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,h)-PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,0)) 2
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D))) (𝓝[>] 0) (𝓝 0) := by
  have hmem := (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff x0 hR D (fun x => u (x,t0)) 2).2 hm
  have hmul : Tendsto (fun h : ℝ => τ*h) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hc : Continuous (fun h : ℝ => τ*h) := continuous_const.mul continuous_id
      simpa only [mul_zero] using (hc.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact mul_pos hτ hh
  have htime := (Hot.time_right_into_energy_window s T t0 ht0).comp hmul
  have hlim := ht.comp htime
  let B : ℝ≥0∞ := ENNReal.ofReal ((R^n)⁻¹)^(1/(2:ℝ≥0∞).toReal)
  have hB : B ≠ (∞ : ℝ≥0∞) := ENNReal.rpow_ne_top_of_nonneg
    (by norm_num : (0:ℝ) ≤ 1/(2:ℝ≥0∞).toReal) ENNReal.ofReal_ne_top
  have heq (h : ℝ) :
      eLpNorm (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,h)-PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,0)) 2
        (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) =
      ‖K⁻¹‖ₑ*(B*eLpNorm (fun x => u (x,t0+τ*h)-u (x,t0)) 2 (volume.restrict D)) := by
    have hfun : (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,h)-PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,0)) =
        K⁻¹ • ((fun x => u (x,t0+τ*h)-u (x,t0)) ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) := by
      funext x
      simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
        mul_zero,add_zero,mul_sub]
    rw [hfun,eLpNorm_const_smul,PParabolic.Equation.Internal.LocalEnergy.Scaling.eLpNorm_affineSpace x0 hR]
  refine ⟨?_,?_⟩
  · convert hmem.const_smul K⁻¹ using 1
    funext x
    simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      mul_zero,add_zero]
  · have h₁ := ENNReal.Tendsto.const_mul hlim (Or.inr hB : (0:ℝ≥0∞) ≠ 0 ∨ B ≠ (∞ : ℝ≥0∞))
    have h₂ := ENNReal.Tendsto.const_mul h₁
      (Or.inr enorm_ne_top : B*(0:ℝ≥0∞) ≠ 0 ∨ ‖K⁻¹‖ₑ ≠ (∞ : ℝ≥0∞))
    simp only [mul_zero] at h₂
    simpa only [heq,Function.comp_apply] using h₂

end Wiener.LocalEnergy.Scaling

namespace Wiener.LocalEnergy.Hot

/-- The original Hot trace produces the normalized initial L2 Lebesgue
slice under an arbitrary affine cylinder map. -/
private theorem HasBoundedEnergyTrace.affine_initial_lebesgue_slice
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (x0 : PParabolic.Space n) (t0 : ℝ) (ht0 : t0 ∈ Ico s T)
    {R τ K : ℝ} (hR : 0 < R) (hτ : 0 < τ)
    (D : Set (PParabolic.Space n)) (hcD : IsCompact (closure D)) (hD8 : closure D ⊆ PParabolic.euclideanBall 8) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u) 0 1 := by
  have ht := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := hu) D hcD hD8 t0 ht0)
  obtain ⟨hm,hlim⟩ := Scaling.affine_strong_l2_right_trace x0 t0 s T ht0 hR hτ D u ht.1 ht.2
  refine ⟨hm,?_⟩
  simpa only [zero_add,one_mul] using PParabolic.Regularity.Internal.LocalEnergy.Hot.right_average_of_strong_trace _ hlim

end Wiener.LocalEnergy.Hot

namespace Wiener.LocalEnergy.Hot

/-- Every radius required after affine rescaling inherits its initial Lebesgue
slice from the hot carrier. -/
private theorem HasBoundedEnergyTrace.affine_initial_ball_traces
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (y : PParabolic.Space n) (t0 : ℝ) (ht0 : t0 ∈ Ico s T)
    {R τ K : ℝ} (hR : 0 < R) (hτ : 0 < τ)
    (hball : PParabolic.FunctionSpaces.quantitativePhysicalBall y (4*R) ⊆ PParabolic.euclideanBall 8) :
    ∀ r : ℝ, 0 < r → r < 4 →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice (PParabolic.euclideanBall r)
        (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y t0 R τ K u) 0 1 := by
  intro r _hr hr4
  have hcD : IsCompact (closure (PParabolic.FunctionSpaces.quantitativePhysicalBall y (R*r))) :=
    (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall y (R*r)).isCompact_closure
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-y)) := by
    simp only [PParabolic.Analysis.spatialLength_eq_norm]
    exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
  have hcl : closure (PParabolic.FunctionSpaces.quantitativePhysicalBall y (R*r)) ⊆
      {x | PParabolic.spatialLength (x-y) ≤ R*r} :=
    closure_minimal (fun _ hx => (show PParabolic.spatialLength (_-y) < R*r from hx).le)
      (isClosed_le hlen continuous_const)
  have hD8 : closure (PParabolic.FunctionSpaces.quantitativePhysicalBall y (R*r)) ⊆ PParabolic.euclideanBall 8 := by
    intro x hx
    apply hball
    have hrr : R*r < 4*R := by nlinarith only [hR,hr4]
    exact (hcl hx).trans_lt hrr
  have hh := (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.affine_initial_lebesgue_slice (hu := hu) y t0 ht0 hR hτ
    (K := K) (PParabolic.FunctionSpaces.quantitativePhysicalBall y (R*r)) hcD hD8)
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball y hR r] using hh

end Wiener.LocalEnergy.Hot

namespace Wiener.LocalEnergy.Scaling

/-- Affine pullback is a genuine continuous linear map on the original Lp
classes, with the source Jacobian norm factor. -/
private theorem exists_affine_lp_pullback {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) (D : Set (PParabolic.Space n)) :
    ∃ F : Lp E q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
        Lp E q (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)),
      (∀ f, (F f : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x))) ∧
      ∀ f, ‖F f‖=(ENNReal.ofReal ((R^n)⁻¹)^(1/q.toReal)).toReal*‖f‖ := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)
  have hm (f : Lp E q (PParabolic.FunctionSpaces.spatialMeasure D)) : MemLp (fun x => f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff x0 hR D f q).mpr (Lp.memLp f)
  let A : Lp E q (PParabolic.FunctionSpaces.spatialMeasure D) → Lp E q μ :=
    fun f => (hm f).toLp (fun x => f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x))
  have hA (f : Lp E q (PParabolic.FunctionSpaces.spatialMeasure D)) :
      (A f : PParabolic.Space n → E) =ᵐ[μ] fun x => f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x) := (hm f).coeFn_toLp
  let L : Lp E q (PParabolic.FunctionSpaces.spatialMeasure D) →ₗ[ℝ] Lp E q μ :=
    { toFun := A
      map_add' := by
        intro f g
        apply Lp.ext
        have hfg := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff x0 hR D (fun x => (f+g) x=f x+g x)).mpr (Lp.coeFn_add f g)
        filter_upwards [hA (f+g),hA f,hA g,Lp.coeFn_add (A f) (A g),hfg] with x hx hf hg hadd hfg
        simp only [Pi.add_apply] at hadd
        rw [hx,hadd,hf,hg,hfg]
      map_smul' := by
        intro c f
        apply Lp.ext
        have hcf := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff x0 hR D (fun x => (c • f) x=c • f x)).mpr (Lp.coeFn_smul c f)
        filter_upwards [hA (c • f),hA f,Lp.coeFn_smul c (A f),hcf] with x hx hf hc hcf
        simp only [Pi.smul_apply,RingHom.id_apply] at hc ⊢
        rw [hx,hc,hf,hcf] }
  have hnorm (f : Lp E q (PParabolic.FunctionSpaces.spatialMeasure D)) :
      ‖L f‖=(ENNReal.ofReal ((R^n)⁻¹)^(1/q.toReal)).toReal*‖f‖ := by
    change ‖(hm f).toLp (fun x => f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x))‖=_
    rw [Lp.norm_toLp]
    change (eLpNorm ((f : PParabolic.Space n → E) ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) q
      (volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D))).toReal=_
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.eLpNorm_affineSpace x0 hR D f q,
      ENNReal.toReal_mul,← Lp.norm_def]
  refine ⟨L.mkContinuous (ENNReal.ofReal ((R^n)⁻¹)^(1/q.toReal)).toReal (fun f => (hnorm f).le),hA,hnorm⟩

/-- Pullback of value/physical-gradient pairs as a continuous linear map. -/
private theorem exists_affine_sobolev_pair_pullback {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) (D : Set (PParabolic.Space n)) :
    ∃ P : PParabolic.FunctionSpaces.SobolevLpPair p D →L[ℝ] PParabolic.FunctionSpaces.SobolevLpPair p (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D),
      ∀ z, ((P z).fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => z.fst (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) ∧
        ((P z).snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => R • z.snd (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) := by
  obtain ⟨F0,hF0,_hN0⟩ := exists_affine_lp_pullback (E := ℝ) p.q x0 hR D
  obtain ⟨Fg,hFg,_hNg⟩ := exists_affine_lp_pullback (E := PParabolic.HilbertVec n) p.q x0 hR D
  let D' := PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D
  let P : PParabolic.FunctionSpaces.SobolevLpPair p D →L[ℝ] PParabolic.FunctionSpaces.SobolevLpPair p D' :=
    (WithLp.prodContinuousLinearEquiv p.q ℝ _ _).symm.toContinuousLinearMap.comp
      ((F0.prodMap (R • Fg)).comp (WithLp.prodContinuousLinearEquiv p.q ℝ _ _).toContinuousLinearMap)
  have hv (z : PParabolic.FunctionSpaces.SobolevLpPair p D) :
      ((P z).fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D']
        (fun x => z.fst (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) := hF0 z.fst
  have hg (z : PParabolic.FunctionSpaces.SobolevLpPair p D) :
      ((P z).snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D']
        (fun x => R • z.snd (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) := by
    have hsm := Lp.coeFn_smul R (Fg z.snd)
    filter_upwards [hsm,hFg z.snd] with x hx hxg
    change (R • Fg z.snd) x=_
    rw [hx]
    exact congrArg (fun y : PParabolic.HilbertVec n => R • y) hxg
  exact ⟨P,fun z => ⟨hv z,hg z⟩⟩

/-- The original full Sobolev graph transports by an actual continuous
linear spatial pullback; the gradient includes the physical radius factor. -/
private theorem exists_affine_sobolev_pullback {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) (D : Set (PParabolic.Space n)) (ho : IsOpen D) :
    ∃ F : PParabolic.Sobolev p ho →L[ℝ]
      PParabolic.Sobolev p (ho.preimage (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).continuous),
      ∀ z, ((F z).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => z.val.fst (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) ∧
        ((F z).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => R • z.val.snd (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) := by
  obtain ⟨P,hrep⟩ := exists_affine_sobolev_pair_pullback p x0 hR D
  let hpull := ho.preimage (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).continuous
  have hP (z : PParabolic.Sobolev p ho) : P z.val ∈ PParabolic.FunctionSpaces.Internal.sobolevGraph p hpull := by
    have hw := PParabolic.Equation.Internal.LocalEnergy.Scaling.hasWeakGradientOn_scaled z.property x0 hR (K := 1) zero_lt_one
    simp only [inv_one,one_mul,div_one] at hw
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) (hrep z.val).1.symm)
    intro i
    filter_upwards [(hrep z.val).2] with x hx
    change R*(z.val.snd (x0+R • x)) i=((P z.val).snd x) i
    change (P z.val).snd x=R • z.val.snd (x0+R • x) at hx
    have hh := congrArg (fun y : PParabolic.HilbertVec n => y i) hx
    simpa only [PiLp.smul_apply,smul_eq_mul] using hh.symm
  let F : PParabolic.Sobolev p ho →L[ℝ] PParabolic.Sobolev p hpull :=
    (P.comp (PParabolic.FunctionSpaces.Internal.sobolevGraph p ho).subtypeL).codRestrict (PParabolic.FunctionSpaces.Internal.sobolevGraph p hpull) hP
  exact ⟨F,fun z => hrep z.val⟩

/-- Affine pullback preserves the approximation-defined zero-trace space.
No transformed boundary condition is assumed. -/
private theorem exists_affine_zero_trace_pullback {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) (D : Set (PParabolic.Space n)) (ho : IsOpen D) :
    ∃ T : PParabolic.FunctionSpaces.ZeroTraceClass p ho →L[ℝ]
      PParabolic.FunctionSpaces.ZeroTraceClass p (ho.preimage (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).continuous),
      ∀ z, ((T z).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => z.val.fst (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) ∧
        ((T z).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => R • z.val.snd (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) := by
  obtain ⟨F,hF⟩ := exists_affine_sobolev_pullback p x0 hR D ho
  let D' := PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D
  let hpull := ho.preimage (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).continuous
  have hdense (v : PParabolic.Sobolev p ho) (hv : v.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D) :
      (F v).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hpull := by
    obtain ⟨φ,hφ,hcφ,hsφ,heq⟩ := hv
    have hvφ : (v.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ := by
      rw [heq]
      exact ((hφ.continuous.memLp_of_hasCompactSupport hcφ).restrict D).coeFn_toLp
    let χ := φ ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR
    have hcχ : HasCompactSupport χ := hcφ.comp_homeomorph (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR)
    have hsχ : tsupport χ ⊆ D' := by
      dsimp only [χ]
      rw [tsupport_comp_eq_preimage]
      exact preimage_mono hsφ
    have htrans := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff x0 hR D (fun x => v.val.fst x=φ x)).mpr hvφ
    have hvχ : ((F v).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D'] χ :=
      (hF v).1.trans htrans
    exact PParabolic.Sobolev.mem_zeroTraceGraph_of_compact_ae_support p hpull (F v)
      hcχ.isCompact hsχ (hvχ.mono fun x hx hxs => hx.trans (image_eq_zero_of_notMem_tsupport hxs))
  have hclosed : IsClosed {v : PParabolic.Sobolev p ho | (F v).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hpull} :=
    (PParabolic.FunctionSpaces.Internal.isClosed_zeroTraceSubspace p hpull).preimage F.continuous
  have hclosure : closure {v : PParabolic.Sobolev p ho | v.val ∈ PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D} ⊆
      {v : PParabolic.Sobolev p ho | (F v).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hpull} := closure_minimal hdense hclosed
  let V := (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho).toContinuousLinearMap
  have hmap (v : PParabolic.FunctionSpaces.ZeroTraceClass p ho) : (F (V v)).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p hpull := by
    apply hclosure
    rw [← PParabolic.FunctionSpaces.Internal.zeroTraceSubspace_eq_closure_supportedSmoothClasses p ho]
    exact v.property
  let T : PParabolic.FunctionSpaces.ZeroTraceClass p ho →L[ℝ] PParabolic.FunctionSpaces.ZeroTraceClass p hpull :=
    ((PParabolic.FunctionSpaces.Internal.sobolevGraph p hpull).subtypeL.comp (F.comp V)).codRestrict (PParabolic.FunctionSpaces.zeroTraceGraph p hpull) hmap
  exact ⟨T,fun z => hF (V z)⟩

/-- The spatial affine test-space map on the actual Dirichlet Banach carrier,
with both physical representatives retained. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.exists_affine_dirichlet_pullback {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hb' : Bornology.IsBounded (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) :
    ∃ T : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ]
      PParabolic.FunctionSpaces.DirichletSpace hn p (ho.preimage (show Continuous (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) from (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).continuous)) hb',
      ∀ z, ((T z).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => z.scalarLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) ∧
        ((T z).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => R • z.gradientLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) := by
  obtain ⟨T,hT⟩ := Wiener.LocalEnergy.Scaling.exists_affine_zero_trace_pullback p x0 hR D ho
  let e := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := ho) (hb := hb)
  let e' := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p)
    (ho := ho.preimage (show Continuous (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) from (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).continuous)) (hb := hb')
  exact ⟨e'.symm.toContinuousLinearMap.comp (T.comp e.toContinuousLinearMap),fun z => hT (e z)⟩

/-- The literal spatial test map has an actual bounded adjoint on the
Dirichlet dual, rather than an assumed transformed functional. -/
private theorem exists_affine_dirichlet_pullback_dual {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hb' : Bornology.IsBounded (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) :
    ∃ T : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ]
      PParabolic.FunctionSpaces.DirichletSpace hn p (ho.preimage (show Continuous (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) from
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).continuous)) hb',
    ∃ Td : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
      (ho.preimage (show Continuous (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) from (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).continuous)) hb'
      →L[ℝ] PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      (∀ z, ((T z).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => z.scalarLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) ∧
        ((T z).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => R • z.gradientLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x))) ∧
      ∀ d v, Td d v=d (T v) := by
  obtain ⟨T,hT⟩ := PParabolic.Regularity.Internal.LocalEnergy.Scaling.exists_affine_dirichlet_pullback hn p x0 hR D ho hb hb'
  exact ⟨T,(ContinuousLinearMap.compL ℝ _ _ ℝ).flip T,hT,fun _ _ => rfl⟩

/-- Spatial pullback on the actual Hilbert value space. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.exists_affine_value_pullback {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) (D : Set (PParabolic.Space n)) :
    ∃ F : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] PParabolic.FunctionSpaces.ValueLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D),
      (∀ f, (F f : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x))) ∧
      ∀ f, ‖F f‖=(ENNReal.ofReal ((R^n)⁻¹)^(1/(2:ℝ))).toReal*‖f‖ := by
  let : Fact (1 ≤ (2:ℝ≥0∞)) := ⟨by norm_num⟩
  have h := Wiener.LocalEnergy.Scaling.exists_affine_lp_pullback (E := ℝ) (2:ℝ≥0∞) x0 hR D
  simpa only [ENNReal.toReal_ofNat] using h

/-- The actual value and test pullbacks obey the spatial Jacobian pairing
identity required by the distributional time-derivative transport. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.exists_affine_value_test_pairing {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hb' : Bornology.IsBounded (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) :
    ∃ F : PParabolic.FunctionSpaces.ValueLp D →L[ℝ] PParabolic.FunctionSpaces.ValueLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D),
    ∃ T : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ]
      PParabolic.FunctionSpaces.DirichletSpace hn p (ho.preimage (show Continuous (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R) from
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).continuous)) hb',
      (∀ f, (F f : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => f (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x))) ∧
      (∀ z, ((T z).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => z.scalarLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) ∧
        ((T z).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => R • z.gradientLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x))) ∧
      ∀ u v, (∫ x, F u x*(T v).scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)) =
        (R^n)⁻¹*(∫ x, u x*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨F,hF,_hFnorm⟩ := PParabolic.Regularity.Internal.LocalEnergy.Scaling.exists_affine_value_pullback x0 hR D
  obtain ⟨T,hT⟩ := PParabolic.Regularity.Internal.LocalEnergy.Scaling.exists_affine_dirichlet_pullback hn p x0 hR D ho hb hb'
  refine ⟨F,T,hF,hT,?_⟩
  intro u v
  calc
    _ = ∫ x, u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)*v.scalarLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) := by
      apply integral_congr_ae
      filter_upwards [hF u,(hT v).1] with x hx hv
      rw [hx,hv]
    _ = _ := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace x0 hR D (fun x => u x*v.scalarLp x)

/-- Actual Bochner Sobolev profiles transport through the bounded spatial
map, preserving the value and designated physical gradient. -/
private theorem affine_spatial_profile_transport {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (z : α → PParabolic.Sobolev p ho) (hz : MemLp z p.q μ) :
    ∃ w : α → PParabolic.Sobolev p (ho.preimage (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).continuous),
      MemLp w p.q μ ∧ ∀ t,
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
          (fun x => (z t).val.fst (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) ∧
        ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
          (fun x => R • (z t).val.snd (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) := by
  obtain ⟨F,hF⟩ := exists_affine_sobolev_pullback p x0 hR D ho
  exact ⟨F ∘ z,F.comp_memLp' hz,fun t => hF (z t)⟩

/-- Continuous L2 paths, including both endpoint values, transport by the
actual bounded spatial pullback. -/
private theorem affine_spatial_hpath_transport {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) (D : Set (PParabolic.Space n)) (b T : ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) :
    ∃ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) b T,
      ∀ t, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => P t (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) := by
  obtain ⟨F,hF,_hFnorm⟩ := PParabolic.Regularity.Internal.LocalEnergy.Scaling.exists_affine_value_pullback x0 hR D
  exact ⟨⟨F ∘ P,F.continuous.comp P.continuous⟩,fun t => hF (P t)⟩

/-- The spatially transported full profile and continuous path retain the
same original H values, not only separate membership estimates. -/
private theorem affine_spatial_full_profile_and_path {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) (D : Set (PParabolic.Space n))
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ}
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d) :
    ∃ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) b T,
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p (ho.preimage (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).continuous),
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
          (PParabolic.FunctionSpaces.Evolution.HPath.interior Q t : PParabolic.Space n → ℝ)) ∧
      (∀ t, ((w t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => R • (z t).val.snd (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x))) ∧
      ∀ t, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D)]
        (fun x => P t (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) := by
  obtain ⟨Q,hQ⟩ := affine_spatial_hpath_transport x0 hR D b T P
  obtain ⟨w,hw,hrep⟩ := affine_spatial_profile_transport p x0 hR D ho (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) z he.1
  refine ⟨Q,w,hw,?_,fun t => (hrep t).2,hQ⟩
  filter_upwards [he.2.2.1] with t ht
  have hshare := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff x0 hR D
    (fun x => (z t).val.fst x=PParabolic.FunctionSpaces.Evolution.HPath.interior P t x)).mpr ht
  filter_upwards [(hrep t).1,hshare,hQ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hs hq
  exact hx.trans (hs.trans hq.symm)

end Wiener.LocalEnergy.Scaling

namespace Wiener.LocalEnergy.Scaling
open Wiener.Evolution

/-- The actual positive affine chart between the two open time carriers. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine (t0 τ : ℝ) (hτ : 0 < τ) (a b : ℝ) :
    PParabolic.FunctionSpaces.Evolution.Time a b ≃ᵐ PParabolic.FunctionSpaces.Evolution.Time (t0+τ*a) (t0+τ*b) where
  toFun t := ⟨t0+τ*t.val,add_lt_add_right (mul_lt_mul_of_pos_left t.property.1 hτ) _,
    add_lt_add_right (mul_lt_mul_of_pos_left t.property.2 hτ) _⟩
  invFun t := ⟨(t.val-t0)/τ,(lt_div_iff₀ hτ).mpr (by linarith only [t.property.1]),
    (div_lt_iff₀ hτ).mpr (by linarith only [t.property.2])⟩
  left_inv t := by apply Subtype.ext;dsimp;field_simp;ring
  right_inv t := by apply Subtype.ext;dsimp;field_simp;ring
  measurable_toFun := (measurable_const.add (measurable_const.mul measurable_subtype_coe)).subtype_mk
  measurable_invFun := ((measurable_subtype_coe.sub_const t0).div_const τ).subtype_mk

/-- The closed affine time chart retains both endpoints. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyClosedTimeAffine (t0 τ : ℝ) (hτ : 0 < τ) (a b : ℝ)
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : PParabolic.FunctionSpaces.Evolution.ClosedTime (t0+τ*a) (t0+τ*b) :=
  ⟨t0+τ*t.val,add_le_add le_rfl (mul_le_mul_of_nonneg_left t.property.1 hτ.le),
    add_le_add le_rfl (mul_le_mul_of_nonneg_left t.property.2 hτ.le)⟩

private theorem continuous_energyClosedTimeAffine (t0 τ : ℝ) (hτ : 0 < τ) (a b : ℝ) :
    Continuous (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyClosedTimeAffine t0 τ hτ a b) :=
  (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _

@[simp] theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine_val (t0 τ : ℝ) (hτ : 0 < τ) (a b : ℝ) (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
    (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t).val=t0+τ*t.val := rfl

@[simp] theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyClosedTimeAffine_val (t0 τ : ℝ) (hτ : 0 < τ) (a b : ℝ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) :
    (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyClosedTimeAffine t0 τ hτ a b t).val=t0+τ*t.val := rfl

private theorem map_energyTimeAffine (t0 τ : ℝ) (hτ : 0 < τ) (a b : ℝ) :
    Measure.map (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ENNReal.ofReal τ⁻¹ • PParabolic.FunctionSpaces.Evolution.timeMeasure (t0+τ*a) (t0+τ*b) := by
  apply (MeasurableEmbedding.subtype_coe (measurableSet_Ioo : MeasurableSet (Ioo (t0+τ*a) (t0+τ*b)))).map_injective
  rw [Measure.map_smul _ measurable_subtypeVal.aemeasurable]
  simp only [PParabolic.FunctionSpaces.Evolution.timeMeasure]
  rw [map_comap_subtype_coe measurableSet_Ioo]
  rw [Measure.map_map measurable_subtype_coe (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b).measurable]
  have he : (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time (t0+τ*a) (t0+τ*b) → ℝ) ∘ PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b =
      PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 τ ∘ (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time a b → ℝ) := rfl
  rw [he,← Measure.map_map (PParabolic.Equation.Internal.LocalEnergy.Scaling.measurable_affineTime t0 τ) measurable_subtype_coe,
    map_comap_subtype_coe measurableSet_Ioo]
  have hm := PParabolic.Equation.Internal.LocalEnergy.Scaling.map_affineTime_restrict t0 hτ (Ioo (t0+τ*a) (t0+τ*b))
  rwa [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 hτ] at hm

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.memLp_energyTimeAffine {E : Type*} [NormedAddCommGroup E]
    (t0 τ : ℝ) (hτ : 0 < τ) (a b : ℝ) (q : ℝ≥0∞)
    (f : PParabolic.FunctionSpaces.Evolution.Time (t0+τ*a) (t0+τ*b) → E)
    (hf : MemLp f q (PParabolic.FunctionSpaces.Evolution.timeMeasure (t0+τ*a) (t0+τ*b))) :
    MemLp (fun t => f (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t)) q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  have hm := (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b).memLp_map_measure_iff
    (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (g := f) (p := q)
  rw [Wiener.LocalEnergy.Scaling.map_energyTimeAffine t0 τ hτ a b] at hm
  exact hm.mp (hf.smul_measure ENNReal.ofReal_ne_top)

private theorem ae_energyTimeAffine (t0 τ : ℝ) (hτ : 0 < τ) (a b : ℝ)
    (P : PParabolic.FunctionSpaces.Evolution.Time (t0+τ*a) (t0+τ*b) → Prop) :
    (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, P (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t)) ↔
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (t0+τ*a) (t0+τ*b), P t := by
  have hm := (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b).measurableEmbedding.ae_map_iff
    (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure a b) (p := P)
  rw [map_energyTimeAffine t0 τ hτ a b,Measure.ae_ennreal_smul_measure_iff (by positivity)] at hm
  exact hm.symm

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.integral_energyTimeAffine (t0 τ : ℝ) (hτ : 0 < τ) (a b : ℝ)
    (f : PParabolic.FunctionSpaces.Evolution.Time (t0+τ*a) (t0+τ*b) → ℝ) :
    (∫ t, f (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      τ⁻¹*∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (t0+τ*a) (t0+τ*b) := by
  rw [← integral_map_equiv (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b) f,
    Wiener.LocalEnergy.Scaling.map_energyTimeAffine t0 τ hτ a b,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_pos.mpr hτ).le,smul_eq_mul]

/-- The inverse spatial chart is another literal affine chart. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Scaling.inverse_affineSpace_eq {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) :
    PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-(R⁻¹ • x0)) R⁻¹ = (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).symm := by
  funext x
  rw [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph_symm_apply]
  change -(R⁻¹ • x0)+R⁻¹ • x=R⁻¹ • (x-x0)
  rw [smul_sub,sub_eq_add_neg,add_comm]

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.bounded_affine_image {n : ℕ} (x0 : PParabolic.Space n) (R : ℝ) {D : Set (PParabolic.Space n)}
    (hb : Bornology.IsBounded D) : Bornology.IsBounded (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R '' D) :=
  ((isometry_add_left x0).lipschitz.comp (lipschitzWith_smul R)).isBounded_image hb

/-- Push every normalized Dirichlet test into the actual physical domain. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.exists_pushed_dirichlet_tests {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) {R : ℝ} (hR : 0 < R) (D : Set (PParabolic.Space n)) (ho : IsOpen D)
    (hb : Bornology.IsBounded D) :
    let E := PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-(R⁻¹ • x0)) R⁻¹ ⁻¹' D
    ∃ hbE : Bornology.IsBounded E,
    ∃ J : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ]
      PParabolic.FunctionSpaces.DirichletSpace hn p (ho.preimage (show Continuous (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-(R⁻¹ • x0)) R⁻¹) from
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph (-(R⁻¹ • x0)) (inv_pos.mpr hR)).continuous)) hbE,
      (∀ v, (J v).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
        (fun x => v.scalarLp ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).symm x))) ∧
      ∀ v, (J v).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
        (fun x => R⁻¹ • v.gradientLp ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).symm x)) := by
  dsimp only
  have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-(R⁻¹ • x0)) R⁻¹ ⁻¹' D=PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R '' D := by
    rw [PParabolic.Regularity.LocalEnergy.Scaling.inverse_affineSpace_eq x0 hR]
    exact ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).image_eq_preimage_symm D).symm
  have hbE : Bornology.IsBounded (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-(R⁻¹ • x0)) R⁻¹ ⁻¹' D) :=
    he.symm ▸ PParabolic.Regularity.Internal.LocalEnergy.Scaling.bounded_affine_image x0 R hb
  obtain ⟨J,hJ⟩ := PParabolic.Regularity.Internal.LocalEnergy.Scaling.exists_affine_dirichlet_pullback hn p (-(R⁻¹ • x0)) (inv_pos.mpr hR) D ho hb hbE
  refine ⟨hbE,J,?_,?_⟩
  · intro v
    simpa only [PParabolic.Regularity.LocalEnergy.Scaling.inverse_affineSpace_eq x0 hR] using (hJ v).1
  · intro v
    simpa only [PParabolic.Regularity.LocalEnergy.Scaling.inverse_affineSpace_eq x0 hR] using (hJ v).2

end Wiener.LocalEnergy.Scaling

namespace Wiener.LocalEnergy.Hot
open Wiener.Evolution Scaling

/-- The original Hot dual identity constructs the normalized affine dual
profile and identifies its action on every actual Dirichlet test. -/
private theorem HasBoundedEnergyTrace.affine_dual_on_window
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (x0 : PParabolic.Space n) (t0 : ℝ) {R τ : ℝ} (hR : 0 < R) (hτ : 0 < τ)
    (K a b : ℝ) (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hE8 : closure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R '' D) ⊆ PParabolic.euclideanBall 8)
    (hsa : s < t0+τ*a) (hab : a < b) (hbT : t0+τ*b < T) :
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          (∫ x, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
          -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t v*φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR
  let E := PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-(R⁻¹ • x0)) R⁻¹ ⁻¹' D
  have hE : E=PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R '' D := by
    dsimp only [E]
    rw [PParabolic.Regularity.LocalEnergy.Scaling.inverse_affineSpace_eq x0 hR]
    exact (e.image_eq_preimage_symm D).symm
  let hoE : IsOpen E := ho.preimage (show Continuous (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-(R⁻¹ • x0)) R⁻¹) from
    (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph (-(R⁻¹ • x0)) (inv_pos.mpr hR)).continuous)
  obtain ⟨hbE,J,hJ,_hJgrad⟩ := PParabolic.Regularity.Internal.LocalEnergy.Scaling.exists_pushed_dirichlet_tests hn p x0 hR D ho hb
  have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' E=D := by
    rw [hE]
    exact e.injective.preimage_image D
  have hab' : t0+τ*a < t0+τ*b := add_lt_add_right (mul_lt_mul_of_pos_left hab hτ) _
  obtain ⟨d0,hd0,hder⟩ := hu.2.2.1 E hoE hbE (hE.symm ▸ hE8)
    (t0+τ*a) (t0+τ*b) hsa hab' hbT
  let A : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoE hbE →L[ℝ] PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
    (ContinuousLinearMap.compL ℝ _ _ ℝ).flip J
  let c := (τ/K)*(R^n)⁻¹
  let d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
    fun t => c • A (d0 (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t))
  have hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    (A.comp_memLp' (PParabolic.Regularity.Internal.LocalEnergy.Scaling.memLp_energyTimeAffine t0 τ hτ a b p.dual.q d0 hd0)).const_smul c
  refine ⟨d,hd,?_⟩
  intro v φ hφ hcφ hsφ
  let ψ := fun t : ℝ => φ ((t-t0)/τ)
  let et := PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph t0 hτ
  have hψeq : ψ=φ ∘ et.symm := by
    funext t
    rw [Function.comp_apply,PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph_symm_apply]
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (by fun_prop)
  have hcψ : HasCompactSupport ψ := by rw [hψeq];exact hcφ.comp_homeomorph et.symm
  have hsψ : tsupport ψ ⊆ Ioo (t0+τ*a) (t0+τ*b) := by
    rw [hψeq,tsupport_comp_eq_preimage]
    intro t ht
    have ht' := hsφ ht
    rw [show et.symm t=(t-t0)/τ from PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTimeHomeomorph_symm_apply t0 hτ t] at ht'
    exact ⟨by have hh := (lt_div_iff₀ hτ).mp ht'.1;linarith only [hh],
      by have hh := (div_lt_iff₀ hτ).mp ht'.2;linarith only [hh]⟩
  have hψder (t : ℝ) : deriv ψ t=τ⁻¹*deriv φ ((t-t0)/τ) := by
    have hh := ((hφ.differentiable (by simp)).differentiableAt (x := (t-t0)/τ)).hasDerivAt.comp t
      (((hasDerivAt_id t).sub_const t0).div_const τ)
    change HasDerivAt ψ _ t at hh
    rw [hh.deriv]
    ring
  have htψ (t : PParabolic.FunctionSpaces.Evolution.Time a b) : ψ (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t).val=φ t.val := by
    change φ ((t0+τ*t.val-t0)/τ)=_
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  have htder (t : PParabolic.FunctionSpaces.Evolution.Time a b) : deriv ψ (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t).val=τ⁻¹*deriv φ t.val := by
    rw [hψder]
    change τ⁻¹*deriv φ ((t0+τ*t.val-t0)/τ)=_
    rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  have htest : (fun x => (J v).scalarLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v.scalarLp := by
    have hh := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff x0 hR E
      (fun x => (J v).scalarLp x=v.scalarLp (e.symm x))).mpr (hJ v)
    rw [hpre] at hh
    filter_upwards [hh] with x hx
    change (J v).scalarLp (e x)=v.scalarLp (e.symm (e x)) at hx
    rw [e.symm_apply_apply] at hx
    exact hx
  let F := fun t : PParabolic.FunctionSpaces.Evolution.Time (t0+τ*a) (t0+τ*b) => ∫ x, u (x,t.val)*(J v).scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure E
  have hpair (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      (∫ x, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      K⁻¹*(R^n)⁻¹*F (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t) := by
    calc
      _ = K⁻¹*(∫ x, u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x,t0+τ*t.val)*(J v).scalarLp (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [htest] with x hx
        rw [hx]
        simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
        ring
      _ = _ := by
        have hi := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace x0 hR E (fun x => u (x,t0+τ*t.val)*(J v).scalarLp x)
        rw [hpre] at hi
        rw [hi]
        simp only [F,PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine_val]
        ring
  have hleft (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      (∫ x, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv φ t.val =
      c*(F (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t)*deriv ψ (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t).val) := by
    rw [hpair,htder]
    dsimp only [c]
    field_simp
  have hright (t : PParabolic.FunctionSpaces.Evolution.Time a b) : d t v*φ t.val=
      c*(d0 (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t) (J v)*ψ (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t).val) := by
    rw [htψ]
    change (c*(d0 (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyTimeAffine t0 τ hτ a b t) (J v)))*φ t.val=_
    ring
  simp_rw [hleft,hright]
  rw [integral_const_mul,integral_const_mul,
    PParabolic.Regularity.Internal.LocalEnergy.Scaling.integral_energyTimeAffine t0 τ hτ a b (fun t => F t*deriv ψ t.val),
    PParabolic.Regularity.Internal.LocalEnergy.Scaling.integral_energyTimeAffine t0 τ hτ a b (fun t => d0 t (J v)*ψ t.val)]
  have he := hder (J v) ψ hψ hcψ hsψ
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time (t0+τ*a) (t0+τ*b), F t*deriv ψ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure _ _) = _ at he
  rw [he]
  ring

end Wiener.LocalEnergy.Hot

namespace Wiener.LocalEnergy.Hot
open Wiener.Evolution Scaling

/-- A full normalized affine energy witness is constructed on every compact
spatial window from the original Hot carrier, including its dual derivative. -/
private theorem HasBoundedEnergyTrace.affine_full_energy_on_window
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hp : 2 < p.val) (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (x0 : PParabolic.Space n) (t0 : ℝ) {R τ K : ℝ} (hR : 0 < R) (hτ : 0 < τ) (hK : 0 < K)
    (a b : ℝ) (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hcD : IsCompact (closure D)) (hE8 : closure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R '' D) ⊆ PParabolic.euclideanBall 8)
    (hsa : s < t0+τ*a) (hab : a < b) (hbT : t0+τ*b < T) :
    ∃ (Q : PParabolic.FunctionSpaces.Evolution.HPath D a b) (z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p ho)
      (d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) Q z d ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,t.val))) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,t.val)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R τ K G (x,t.val))) := by
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR
  let E := PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-(R⁻¹ • x0)) R⁻¹ ⁻¹' D
  have hE : E=PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R '' D := by
    dsimp only [E]
    rw [PParabolic.Regularity.LocalEnergy.Scaling.inverse_affineSpace_eq x0 hR]
    exact (e.image_eq_preimage_symm D).symm
  let hoE : IsOpen E := ho.preimage (show Continuous (PParabolic.Equation.LocalEnergy.Scaling.affineSpace (-(R⁻¹ • x0)) R⁻¹) from
    (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph (-(R⁻¹ • x0)) (inv_pos.mpr hR)).continuous)
  have hbE : Bornology.IsBounded E := hE.symm ▸ PParabolic.Regularity.Internal.LocalEnergy.Scaling.bounded_affine_image x0 R hb
  have hcE : IsCompact (closure E) := by
    rw [hE]
    change IsCompact (closure (e '' D))
    rw [← e.image_closure]
    exact hcD.image e.continuous
  have hpre : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' E=D := by rw [hE];exact e.injective.preimage_image D
  have hab' : t0+τ*a < t0+τ*b := add_lt_add_right (mul_lt_mul_of_pos_left hab hτ) _
  have hQ : closure E ×ˢ Icc (t0+τ*a) (t0+τ*b) ⊆ PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo s T := by
    intro y hy
    exact ⟨(hE.symm ▸ hE8) hy.1,⟨hsa.trans_le hy.2.1,hy.2.2.trans_lt hbT⟩⟩
  have hEn := PParabolic.Equation.Internal.LocalEnergy.Scaling.hasEnergyOn_scaled (hu.1.1.2.2 E hoE hcE (t0+τ*a) (t0+τ*b) hab' hQ) x0 t0 hR hτ hK
  have haeq : (t0+τ*a-t0)/τ=a := by rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  have hbeq : (t0+τ*b-t0)/τ=b := by rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hτ.ne']
  rw [hpre,haeq,hbeq] at hEn
  obtain ⟨z0,hz0,hshare0⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hEn) ho hb)
  let z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p ho := fun t => z0 t.val
  have hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time hz0
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,t.val)) ∧
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R τ K G (x,t.val)) :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp hshare0
  obtain ⟨P,hP⟩ := (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.exists_original_l2_path (hu := hu) E hcE (hE.symm ▸ hE8)
    (t0+τ*a) (t0+τ*b) hsa hab' hbT)
  have hFex := PParabolic.Regularity.Internal.LocalEnergy.Scaling.exists_affine_value_pullback x0 hR E
  rw [hpre] at hFex
  obtain ⟨F,hF,_hFnorm⟩ := hFex
  let Q : PParabolic.FunctionSpaces.Evolution.HPath D a b := ⟨fun t => K⁻¹ • F (P (PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyClosedTimeAffine t0 τ hτ a b t)),
    (F.continuous.comp (P.continuous.comp (continuous_energyClosedTimeAffine t0 τ hτ a b))).const_smul K⁻¹⟩
  have hQraw (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,t.val)) := by
    let t' := PParabolic.Regularity.Internal.LocalEnergy.Scaling.energyClosedTimeAffine t0 τ hτ a b t
    have ht := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff x0 hR E (fun x => P t' x=u (x,t'.val))).mpr (hP t')
    rw [hpre] at ht
    filter_upwards [Lp.coeFn_smul K⁻¹ (F (P t')),hF (P t'),ht] with x hsm hf hx
    change (K⁻¹ • F (P t')) x=_
    rw [hsm,Pi.smul_apply,hf,hx]
    rfl
  obtain ⟨d,hd,hder⟩ := (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.affine_dual_on_window (hu := hu) x0 t0 hR hτ K a b D ho hb hE8 hsa hab hbT)
  let hpE := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp
  have hderQ : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hpE Q d := by
    intro v φ hφ hcφ hsφ
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b,
          (∫ x, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*
            deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
        apply integral_congr_ae
        filter_upwards with t
        congr 1
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hQraw (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hpE v] with x hx hv
        change inner ℝ (Q (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE v x)=_
        rw [hx,hv]
        exact mul_comm _ _
      _ = _ := hder v φ hφ hcφ hsφ
  refine ⟨Q,z,d,⟨hz,hd,?_,hderQ⟩,hQraw,hshare⟩
  filter_upwards [hshare] with t ht
  exact ht.1.trans (hQraw (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm

/-- The affine full-energy witness supplies every normalized local window
required by the hot-carrier estimate. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.affine_local_source_energy_paths
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hp : 2 < p.val) (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (x0 : PParabolic.Space n) (t0 : ℝ) (ht0 : t0 ∈ Ico s T)
    {R τ K B : ℝ} (hR : 0 < R) (hτ : 0 < τ) (hK : 0 < K)
    (hball : PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (4*R) ⊆ PParabolic.euclideanBall 8)
    (hwindow : t0+τ*B ≤ T) :
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      (PParabolic.euclideanBall 4) 0 B (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u) (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R τ K G) := by
  intro D ho hb hcD hD4 a b ha hab hbB
  have hE8 : closure (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R '' D) ⊆ PParabolic.euclideanBall 8 := by
    change closure ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR) '' D) ⊆ PParabolic.euclideanBall 8
    rw [← (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR).image_closure]
    rintro x ⟨y,hy,rfl⟩
    apply hball
    change PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (4*R)
    have he : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*4) := by
      have hh := hD4 hy
      rwa [← PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR 4] at hh
    simpa only [mul_comm R 4] using he
  have hsa : s < t0+τ*a := by
    have hh := mul_pos hτ ha
    linarith only [ht0.1,hh]
  have hbT : t0+τ*b < T := by
    have hh := mul_lt_mul_of_pos_left hbB hτ
    linarith only [hh,hwindow]
  obtain ⟨Q,z,d,he,hQ,hshare⟩ := (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.affine_full_energy_on_window (hu := hu) hp x0 t0 hR hτ hK
    a b D ho hb hcD hE8 hsa hab hbT)
  refine ⟨Q,z,d,he,?_⟩
  filter_upwards [hshare] with t ht
  exact ⟨(hQ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm,ht.2.symm⟩

end Wiener.LocalEnergy.Hot

namespace Wiener.LocalEnergy.Hot
open Wiener.Evolution Scaling

/-- The original literal height gives boundedness and nonnegativity on the
actual normalized radius-four cylinder. -/
private theorem HasBoundedEnergyTrace.affine_bounded_on_window
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (x0 : PParabolic.Space n) (t0 : ℝ) (ht0 : t0 ∈ Ico s T)
    {R τ K : ℝ} (hR : 0 < R) (hτ : 0 < τ) (hK : 0 < K) (B : ℝ)
    (hball : PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (4*R) ⊆ PParabolic.euclideanBall 8)
    (hwindow : t0+τ*B ≤ T) :
    (∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 B),
      0 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u y) ∧
    MemLp (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u) ∞ (volume.restrict (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 B)) := by
  let D := PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*4)
  let I := Ioo (t0+τ*0) (t0+τ*B)
  have hcover : D ×ˢ I ⊆ PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo s T := by
    intro y hy
    refine ⟨hball (by simpa only [D,mul_comm R 4] using hy.1),?_⟩
    exact ⟨by have hh : t0<y.2 := by simpa only [I,mul_zero,add_zero] using hy.2.1
              exact lt_of_le_of_lt ht0.1 hh,hy.2.2.trans_le hwindow⟩
  obtain ⟨M,hM⟩ := hu.2.1
  have hsource := hM.filter_mono (ae_mono (Measure.restrict_mono hcover le_rfl))
  have hmem : MemLp u ∞ (volume.restrict (D ×ˢ I)) := by
    apply memLp_top_of_bound (hu.1.1.1.mono_measure (Measure.restrict_mono hcover le_rfl)) (max M 0)
    filter_upwards [hsource] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg hy.1]
    exact hy.2.trans (le_max_left _ _)
  have hmem' : MemLp u ∞ ((volume.restrict D).prod (volume.restrict I)) := by
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hmem
  have hpull := (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpaceTime_iff x0 t0 hR hτ D I u ∞).mpr hmem'
  have hgeomD : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D=PParabolic.euclideanBall 4 := PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR 4
  have hgeomI : PParabolic.Equation.LocalEnergy.Scaling.affineTime t0 τ ⁻¹' I=Ioo 0 B := PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 hτ 0 B
  rw [hgeomD,hgeomI] at hpull
  have hnon : ∀ᵐ y ∂(volume.restrict D).prod (volume.restrict I), 0 ≤ u y := by
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hsource.mono (fun _ hy => hy.1)
  have hnon' := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff x0 t0 hR hτ D I (fun y => 0 ≤ u y)).mpr hnon
  rw [hgeomD,hgeomI] at hnon'
  refine ⟨?_,?_⟩
  · have hh : ∀ᵐ y ∂(volume.restrict (PParabolic.euclideanBall (n := n) 4)).prod (volume.restrict (Ioo 0 B)),
        0 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ K u y := hnon'.mono fun y hy => mul_nonneg (inv_nonneg.mpr hK.le) hy
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hh
  · have hh := hpull.const_smul K⁻¹
    change MemLp (K⁻¹ • (u ∘ PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R τ)) ∞
      (volume.restrict (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 B))
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hh

end Wiener.LocalEnergy.Hot
namespace Wiener.LocalEnergy.Scaling

/-- The exact initial positive-set fraction survives height and spatial
normalization on the original representative. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.initial_donor_affine {n : ℕ} (x0 : PParabolic.Space n) (t0 τ δ N : ℝ)
    {R : ℝ} (hR : 0 < R) (hN : 0 < N) (u : PParabolic.Space n × ℝ → ℝ)
    (hseed : ENNReal.ofReal δ*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) ≤
      volume {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ∧ N<u (x,t0)}) :
    ENNReal.ofReal δ*volume (PParabolic.euclideanBall (n := n) 1) ≤
      volume {x | x ∈ PParabolic.euclideanBall 1 ∧ 1<PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ N u (x,0)} := by
  have hb : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R=PParabolic.euclideanBall 1 := by
    simpa only [mul_one] using PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR 1
  have hs : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' {x | x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ∧ N<u (x,t0)}=
      {x | x ∈ PParabolic.euclideanBall 1 ∧ 1<PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ N u (x,0)} := by
    ext x
    change (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ∧ N<u (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x,t0)) ↔ _
    rw [show PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ↔ x∈PParabolic.euclideanBall 1 from Set.ext_iff.mp hb x]
    simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,mul_zero,add_zero,inv_mul_eq_div,
      lt_div_iff₀ hN,one_mul,Set.mem_ofPred_eq]
  have hvol := PParabolic.Equation.Internal.LocalEnergy.Scaling.volume_preimage_affineSpace x0 hR (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)
  rw [hb] at hvol
  calc
    _ = ENNReal.ofReal ((R^n)⁻¹)*(ENNReal.ofReal δ*volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) := by rw [hvol];ring
    _ ≤ ENNReal.ofReal ((R^n)⁻¹)*volume {x | x∈PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ∧ N<u (x,t0)} :=
      mul_le_mul_of_nonneg_left hseed bot_le
    _ = _ := by rw [← PParabolic.Equation.Internal.LocalEnergy.Scaling.volume_preimage_affineSpace x0 hR,hs]

/-- Product-AE receiver order returns to the original affine cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Scaling.receiver_order_affine {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R τ N : ℝ} (hR : 0 < R) (hτ : 0 < τ) (hN : 0 < N)
    (a b μ : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (horder : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo a b),
      μ ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R τ N u y) :
    ∀ᵐ y ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*2) ×ˢ Ioo (t0+τ*a) (t0+τ*b)),
      μ*N ≤ u y := by
  have hi := PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff x0 t0 hR hτ (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*2))
    (Ioo (t0+τ*a) (t0+τ*b)) (fun y => μ*N ≤ u y)
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR,PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 hτ] at hi
  simp only [Measure.prod_restrict,← Measure.volume_eq_prod] at hi
  apply hi.mp
  have hh : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo a b),
      μ*N ≤ u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R τ y) := by
    filter_upwards [horder] with y hy
    exact (le_div_iff₀ hN).mp (by simpa only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,inv_mul_eq_div] using hy)
  simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hh

end Wiener.LocalEnergy.Scaling

namespace Wiener.LocalEnergy.Hot
open Wiener.Evolution Scaling Degenerate
/-- Scaled one-step expansion on the original hot energy carrier with the stated
safe loss. The constants precede the ambient, solution, center, radius, height,
and time data. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_scaled_one_step_expansion (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ Tδ μo μhat θ : ℝ,
      0 < Tδ ∧ 0 < μo ∧ μhat = (1/2:ℝ)*min μo 1 ∧
      0 < μhat ∧ μhat ≤ 1/2 ∧
      θ = -Real.log μhat / Real.log 2 ∧ 0 < θ ∧
      ∀ (s T : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G →
      ∀ (y : PParabolic.Space n) (r N t : ℝ),
      0 < r → 0 < N → t ∈ Ico s T →
      {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 4*r} ⊆
        {x : PParabolic.Space n | PParabolic.spatialLength x < 8} →
      t+Tδ*N^(2-p.val)*r^p.val ≤ T →
      ENNReal.ofReal δ * volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r} ≤
        volume {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < r ∧ N < u (x,t)} →
      (∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r} ×ˢ
          Ioo (t+Tδ*N^(2-p.val)*r^p.val/2) (t+Tδ*N^(2-p.val)*r^p.val)),
        μo*N ≤ u z) ∧
      (∀ τ ∈ Ioo (t+Tδ*N^(2-p.val)*r^p.val/2) (t+Tδ*N^(2-p.val)*r^p.val),
        ∀ᵐ x ∂volume.restrict {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < 2*r},
          μhat*N < u (x,τ)) := by
  have hExpansion : ∀ {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val),
∀ δ : ℝ, δ ∈ Ioo 0 1 → ∃ T μ : ℝ, 0 < T ∧ 0 < μ ∧
    ∀ (N : ℝ), 0 < N → ∀ (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
    PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 (N^(2-p.val)*T) ⊆ U →
    ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
    PParabolic.IsWeakSupersolutionWith p U u G →
    (∀ᵐ z ∂volume.restrict U, 0 ≤ u z) → MemLp u ∞ (volume.restrict U) →
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
      (PParabolic.euclideanBall 4) 0 (N^(2-p.val)*T) u G →
    (∀ r : ℝ, 0 < r → r < 4 →
      MemLp (fun x => u (x,0)) 2 (volume.restrict (PParabolic.euclideanBall (n := n) r)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ a in Ioo 0 h, eLpNorm (fun x => u (x,a)-u (x,0)) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) r))) (𝓝[>] 0) (𝓝 0)) →
    ENNReal.ofReal δ * volume (PParabolic.euclideanBall (n := n) 1) ≤
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 1 ∧ N < u (x,0)} →
    ∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ
      Ioo (N^(2-p.val)*T/2) (N^(2-p.val)*T)), μ*N ≤ u z := by
    exact PParabolic.expansion_of_positivity
  obtain ⟨Tδ,μo,hTδ,hμo,hgeneral⟩ := hExpansion hn p hp δ ⟨hδ,hδ1⟩
  let μhat := (1/2:ℝ)*min μo 1
  obtain ⟨hμhat,hμhatle,_hμhato,hθ⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.safe_loss_constants μo hμo
  refine ⟨Tδ,μo,μhat,-Real.log μhat/Real.log 2,hTδ,hμo,rfl,hμhat,hμhatle,rfl,hθ,?_⟩
  intro s T u G hu y r N t hr hN ht hball hwindow hseed
  let τ := N^(2-p.val)*r^p.val
  have hτ : 0 < τ := mul_pos (Real.rpow_pos_of_pos hN _) (Real.rpow_pos_of_pos hr _)
  have hwindowA : t+Tδ*τ ≤ T := by
    have heq : t+Tδ*τ=t+Tδ*N^(2-p.val)*r^p.val := by dsimp only [τ];ring
    rw [heq]
    exact hwindow
  have hwindowB : t+τ*Tδ ≤ T := by rw [mul_comm τ Tδ];exact hwindowA
  obtain ⟨hraw,_hphysical,_hphysicalTraces⟩ := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.affine_window_adapter (hu := hu) hp y r N t Tδ
    hr hN hTδ ht hball hwindowA)
  obtain ⟨hnon,hbounded⟩ := (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.affine_bounded_on_window (hu := hu) y t ht hr hτ hN Tδ hball hwindowB)
  have hpaths := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.affine_local_source_energy_paths (hu := hu) hp y t ht hr hτ hN hball hwindowB)
  have htraces := (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.affine_initial_ball_traces (hu := hu) y t ht hr hτ (K := N) hball)
  have htraces' : ∀ r' : ℝ, 0 < r' → r' < 4 →
      MemLp (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y t r τ N u (x,0)) 2 (volume.restrict (PParabolic.euclideanBall (n := n) r')) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹*∫⁻ a in Ioo 0 h,
        eLpNorm (fun x => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y t r τ N u (x,a)-PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y t r τ N u (x,0)) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) r'))) (𝓝[>] 0) (𝓝 0) := by
    intro r' hr' hr4
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.IsL2LebesgueSlice,zero_add,one_mul] using htraces r' hr' hr4
  have hseedn := PParabolic.Regularity.Internal.LocalEnergy.Scaling.initial_donor_affine y t τ δ N hr hN u hseed
  have horder := hgeneral 1 zero_lt_one (PParabolic.euclideanBall (n := n) 4 ×ˢ Ioo 0 Tδ)
    ((PParabolic.Analysis.isOpen_euclideanBall 4).prod isOpen_Ioo)
    (by simp only [Real.one_rpow,one_mul,subset_refl])
    (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue y t r τ N u) (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient y t r τ N G) hraw hnon hbounded
    (by simpa only [Real.one_rpow,one_mul] using hpaths) htraces' hseedn
  simp only [Real.one_rpow,one_mul,mul_one] at horder
  have hback := PParabolic.Regularity.Internal.LocalEnergy.Scaling.receiver_order_affine y t hr hτ hN (Tδ/2) Tδ μo u horder
  have hstart : t+τ*(Tδ/2)=t+Tδ*N^(2-p.val)*r^p.val/2 := by dsimp only [τ];ring
  have hend : t+τ*Tδ=t+Tδ*N^(2-p.val)*r^p.val := by dsimp only [τ];ring
  have hballr : PParabolic.FunctionSpaces.quantitativePhysicalBall y (r*2)={x : PParabolic.Space n | PParabolic.spatialLength (x-y)<2*r} := by
    rw [mul_comm r 2]
    rfl
  rw [hstart,hend,hballr] at hback
  refine ⟨hback,?_⟩
  exact (Wiener.LocalEnergy.Hot.HasBoundedEnergyTrace.scaled_receiver_safe_seed (hu := hu) Tδ μo hTδ hμo y r N t hr hN ht hball hwindow hback)

end Wiener.LocalEnergy.Hot
