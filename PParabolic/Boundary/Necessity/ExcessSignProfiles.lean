/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ExcessDifferenceFromOriginalData
public import PParabolic.Regularity.Nonlinear.Time.FixedWeight
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Equation.Replacement.Order.BoundaryNorm
public import PParabolic.Equation.Evolution.PositivePartDifferenceIntegrability
public import PParabolic.Equation.Weak.WeakTruncation
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Wiener.Evolution

/-- Endpoint data for the positive-part estimate with ordered lateral
boundary values. The package records the physical monotone-flux term and the
source mass bound, without requiring equal initial values or full lateral
agreement. -/
structure _root_.PParabolic.Boundary.Internal.Necessity.SourceSignProfileEndpoint
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : X → ℝ) (M : ℝ) where
  epsilon : ℕ → ℝ
  epsilon_pos : ∀ k, 0 < epsilon k
  epsilon_tendsto_zero : Tendsto epsilon atTop (𝓝 0)
  S : ℕ → ℝ → ℝ
  J : ℕ → ℝ → ℝ
  S_monotone : ∀ k, Monotone (S k)
  S_bounds : ∀ k s, 0 ≤ S k s ∧ S k s ≤ 1
  S_zero : ∀ k s, s ≤ 0 → S k s = 0
  S_one : ∀ k s, epsilon k ≤ s → S k s = 1
  S_lipschitz : ∀ k, ∃ L : NNReal, LipschitzWith L (S k)
  J_deriv : ∀ k s, HasDerivAt (J k) (S k s) s
  J_nonneg : ∀ k s, 0 ≤ J k s
  J_below_positive_part : ∀ k s, J k s ≤ max s 0
  J_approximation : ∀ k s, max s 0 ≤ J k s + epsilon k
  volume : ℝ
  volume_nonneg : 0 ≤ volume
  constant_integrable : ∀ c : ℝ, Integrable (fun _x => c) μ
  integral_const : ∀ c : ℝ, (∫ _x, c ∂μ) = c * volume
  positive_part_integrable : Integrable (fun x => max (w x) 0) μ
  primitive_integrable : ∀ k, Integrable (fun x => J k (w x)) μ
  endpoint_inequality : ∀ k, (∫ x, J k (w x) ∂μ) ≤ M

/-- Assuming the endpoint profile data `hprofiles`, the terminal
positive-part integral is bounded by `M`. -/
private theorem sharp_l1_from_source_sign_profiles
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : X → ℝ) (M : ℝ)
    (hprofiles : PParabolic.Boundary.Internal.Necessity.SourceSignProfileEndpoint μ w M) :
    (∫ x, max (w x) 0 ∂μ) ≤ M := by
  have happrox (k : ℕ) :
      (∫ x, max (w x) 0 ∂μ) ≤ M + hprofiles.epsilon k * hprofiles.volume := by
    have hsumInt : Integrable (fun x => hprofiles.J k (w x) + hprofiles.epsilon k) μ :=
      (hprofiles.primitive_integrable k).add (hprofiles.constant_integrable _)
    have hmono := integral_mono_ae hprofiles.positive_part_integrable hsumInt
      (Filter.Eventually.of_forall fun x => hprofiles.J_approximation k (w x))
    have hsum :
        (∫ x, hprofiles.J k (w x) + hprofiles.epsilon k ∂μ) =
          (∫ x, hprofiles.J k (w x) ∂μ) + hprofiles.epsilon k * hprofiles.volume := by
      rw [integral_add (hprofiles.primitive_integrable k) (hprofiles.constant_integrable _),
        hprofiles.integral_const]
    calc
      _ ≤ ∫ x, hprofiles.J k (w x) + hprofiles.epsilon k ∂μ := hmono
      _ = (∫ x, hprofiles.J k (w x) ∂μ) + hprofiles.epsilon k * hprofiles.volume := hsum
      _ ≤ M + hprofiles.epsilon k * hprofiles.volume := by
        simpa [add_comm] using add_le_add_left (hprofiles.endpoint_inequality k)
          (hprofiles.epsilon k * hprofiles.volume)
  by_contra hnot
  have hgap : 0 < (∫ x, max (w x) 0 ∂μ) - M := sub_pos.mpr (lt_of_not_ge hnot)
  have hden : 0 < hprofiles.volume + 1 := by linarith [hprofiles.volume_nonneg]
  have hδ : 0 < ((∫ x, max (w x) 0 ∂μ) - M) / (hprofiles.volume + 1) :=
    div_pos hgap hden
  have hev : ∀ᶠ k : ℕ in atTop,
      hprofiles.epsilon k < ((∫ x, max (w x) 0 ∂μ) - M) / (hprofiles.volume + 1) :=
    hprofiles.epsilon_tendsto_zero.eventually (gt_mem_nhds hδ)
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hev
  have hε : hprofiles.epsilon N <
      ((∫ x, max (w x) 0 ∂μ) - M) / (hprofiles.volume + 1) := hN N le_rfl
  have hmul : hprofiles.epsilon N * (hprofiles.volume + 1) <
      (∫ x, max (w x) 0 ∂μ) - M := (lt_div_iff₀ hden).mp hε
  have hvolmul : hprofiles.epsilon N * hprofiles.volume ≤
      hprofiles.epsilon N * (hprofiles.volume + 1) :=
    mul_le_mul_of_nonneg_left (by linarith : hprofiles.volume ≤ hprofiles.volume + 1)
      (le_of_lt (hprofiles.epsilon_pos N))
  linarith [happrox N]

/-- Assuming endpoint data `hprofiles` for the terminal difference of the
original closed-time paths, the terminal positive-part integral is bounded by
`M`. -/
private theorem original_terminal_excess_of_source_sign_profiles
    {n : ℕ} (R : ℝ) {b T : ℝ} (hbt : b < T)
    (u v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T) (M : ℝ)
    (hprofiles : PParabolic.Boundary.Internal.Necessity.SourceSignProfileEndpoint (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))
      (fun x => u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - v (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x) M) :
    (∫ x in PParabolic.euclideanBall R,
      max (u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - v (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x) 0) ≤ M := by
  exact sharp_l1_from_source_sign_profiles (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R))
    (fun x => u (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x - v (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x) M hprofiles


end Wiener.Necessity
end


noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener.Necessity
open Wiener.Evolution Wiener.LocalEnergy.Nonlinear.Time
@[expose] def _root_.PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem _root_.PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos (k : ℕ) : 0 < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k := by
  dsimp [PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon]
  positivity

theorem _root_.PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_tendsto_zero :
    Tendsto PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0)
  exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)

/-- The source's bounded linear ramp, written as the normalized capped
positive part. -/
@[expose] def _root_.PParabolic.Boundary.Internal.Necessity.sourceSignProfile (k : ℕ) (s : ℝ) : ℝ :=
  (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart
    (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) s

/-- Its endpoint primitive is the correspondingly normalized capped energy. -/
@[expose] def _root_.PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive (k : ℕ) (s : ℝ) : ℝ :=
  (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ * PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy
    (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) s

theorem _root_.PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_eq_intervalIntegral (k : ℕ) (s : ℝ) :
    PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k s = ∫ r in (0:ℝ)..s, PParabolic.Boundary.Internal.Necessity.sourceSignProfile k r := by
  change (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ *
      (∫ r in (0:ℝ)..s,
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) r) =
    ∫ r in (0:ℝ)..s,
      (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ *
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) r
  rw [← intervalIntegral.integral_const_mul]

private theorem sourceSignProfile_monotone (k : ℕ) : Monotone (PParabolic.Boundary.Internal.Necessity.sourceSignProfile k) := by
  intro x y hxy
  have hcap : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) x ≤
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) y := by
    dsimp [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart]
    exact min_le_min_left _ (max_le_max_right _ hxy)
  exact mul_le_mul_of_nonneg_left hcap (le_of_lt (inv_pos.mpr (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k)))

theorem _root_.PParabolic.Boundary.Internal.Necessity.sourceSignProfile_bounds (k : ℕ) (s : ℝ) :
    0 ≤ PParabolic.Boundary.Internal.Necessity.sourceSignProfile k s ∧ PParabolic.Boundary.Internal.Necessity.sourceSignProfile k s ≤ 1 := by
  have he := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k
  have hcap0 : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) s :=
    le_min (le_of_lt he) (le_max_right _ _)
  have hcaple := min_le_left (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) (max s 0)
  constructor
  · exact mul_nonneg (le_of_lt (inv_pos.mpr he)) hcap0
  · rw [PParabolic.Boundary.Internal.Necessity.sourceSignProfile]
    have hcaple' : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) s ≤
        PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k := min_le_left _ _
    calc
      (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ *
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) s ≤
        (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ * PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k :=
          mul_le_mul_of_nonneg_left hcaple' (le_of_lt (inv_pos.mpr he))
      _ = 1 := inv_mul_cancel₀ (ne_of_gt he)

theorem _root_.PParabolic.Boundary.Internal.Necessity.sourceSignProfile_zero (k : ℕ) {s : ℝ} (hs : s ≤ 0) :
    PParabolic.Boundary.Internal.Necessity.sourceSignProfile k s = 0 := by
  rw [PParabolic.Boundary.Internal.Necessity.sourceSignProfile, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,
    max_eq_right hs, min_eq_right (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k).le, mul_zero]

private theorem sourceSignProfile_one (k : ℕ) {s : ℝ}
    (hs : PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k ≤ s) : PParabolic.Boundary.Internal.Necessity.sourceSignProfile k s = 1 := by
  rw [PParabolic.Boundary.Internal.Necessity.sourceSignProfile, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,
    max_eq_left (le_trans (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k).le hs), min_eq_left hs]
  exact inv_mul_cancel₀ (ne_of_gt (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k))

theorem _root_.PParabolic.Boundary.Internal.Necessity.sourceSignProfile_lipschitz (k : ℕ) :
    ∃ L : NNReal, LipschitzWith L (PParabolic.Boundary.Internal.Necessity.sourceSignProfile k) := by
  have hcap : LipschitzWith 1
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz _
  let L : NNReal := ⟨(PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹, le_of_lt (inv_pos.mpr (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k))⟩
  refine ⟨L, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hdist := hcap.dist_le_mul x y
  change dist (PParabolic.Boundary.Internal.Necessity.sourceSignProfile k x) (PParabolic.Boundary.Internal.Necessity.sourceSignProfile k y) ≤ (L : ℝ) * dist x y
  rw [Real.dist_eq, Real.dist_eq, PParabolic.Boundary.Internal.Necessity.sourceSignProfile, PParabolic.Boundary.Internal.Necessity.sourceSignProfile]
  have hdiff : |PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) x -
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) y| ≤ |x-y| := by
    norm_num at hdist
    exact hdist
  have hscale : 0 ≤ (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ :=
    le_of_lt (inv_pos.mpr (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k))
  change |(PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ *
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) x -
      (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ *
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) y| ≤
      (L : ℝ) * |x-y|
  calc
    _ = |(PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹| *
        |PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) x -
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) y| := by
          rw [← mul_sub, abs_mul]
    _ ≤ (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ * |x-y| := by
          rw [abs_of_nonneg hscale]
          exact mul_le_mul_of_nonneg_left hdiff hscale
    _ = (L : ℝ) * |x-y| := rfl

theorem _root_.PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_hasDerivAt (k : ℕ) (s : ℝ) :
    HasDerivAt (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k) (PParabolic.Boundary.Internal.Necessity.sourceSignProfile k s) s := by
  change HasDerivAt (fun x => (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ *
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) x)
    ((PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ *
      PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) s) s
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_hasDerivAt
    (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) s).const_mul ((PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹)

private theorem sourceSignPrimitive_eq_zero_of_nonpos (k : ℕ) {s : ℝ} (hs : s ≤ 0) :
    PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k s = 0 := by
  rw [PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive,
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_zero_of_nonpos
      (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k).le hs, mul_zero]

theorem _root_.PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_nonneg (k : ℕ) (s : ℝ) :
    0 ≤ PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k s :=
  mul_nonneg (le_of_lt (inv_pos.mpr (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k)))
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg
      (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k).le s)

theorem _root_.PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_le_positivePart (k : ℕ) (s : ℝ) :
    PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k s ≤ max s 0 := by
  by_cases hs : s ≤ 0
  · rw [Wiener.Necessity.sourceSignPrimitive_eq_zero_of_nonpos k hs]
    exact le_max_right _ _
  · have hs0 : 0 < s := lt_of_not_ge hs
    have hlin := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_linear
      (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k).le s
    rw [max_eq_left hs0.le] at hlin
    rw [PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive]
    have heps := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k
    have hnonneg := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg
      (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k).le s
    have hdiv : (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ *
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) s ≤ s := by
      calc
        _ ≤ (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ *
            (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k * s) :=
              mul_le_mul_of_nonneg_left hlin (le_of_lt (inv_pos.mpr heps))
        _ = s := by field_simp
    simpa [max_eq_left hs0.le] using hdiv

theorem _root_.PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_approx (k : ℕ) (s : ℝ) :
    max s 0 ≤ PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k s + PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k := by
  by_cases hs : s ≤ 0
  · rw [max_eq_right hs, Wiener.Necessity.sourceSignPrimitive_eq_zero_of_nonpos k hs]
    linarith [PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k]
  · have hs0 : 0 < s := lt_of_not_ge hs
    have hJnonneg := PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_nonneg k s
    by_cases hsmall : s ≤ PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k
    · rw [max_eq_left hs0.le]
      have hbound : s ≤ PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k := hsmall
      linarith
    · have hbig : PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k < s := lt_of_not_ge hsmall
      rw [max_eq_left hs0.le]
      have hlinear := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_linear
        (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k).le hbig.le
      rw [PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive, hlinear]
      have he := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k
      field_simp
      nlinarith [he]

end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Evolution Wiener.LocalEnergy.Nonlinear.Time Wiener.BoundaryTrace

private theorem sourceSignProfile_slope_nonneg (k : ℕ) (s : ℝ) :
    0 ≤ (if 0 < s ∧ s < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k then (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ else 0) := by
  by_cases h : 0 < s ∧ s < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k
  · simp [h, le_of_lt (inv_pos.mpr (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k))]
  · simp [h]

/-- The single remaining source-sign test construction: it supplies actual
Bochner Dirichlet tests, their value and physical-gradient chain rules, a joint
value representative, and flux-pairing integrability. The original weak
difference equation is used separately to derive the integrated tested equation. -/
structure _root_.PParabolic.Boundary.Internal.Necessity.SourceSignTestAdmissibility
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hpositive : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∃ P : PParabolic.Sobolev p ho,
        P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zU t - zV t) ∧
        P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho) where
  tests : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb
  tests_memLp : ∀ k, MemLp (tests k) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  test_value : ∀ k, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (tests k t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
  test_gradient : ∀ k, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
    (tests k t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (if 0 < PParabolic.FunctionSpaces.Evolution.HPath.interior U t x ∧
          PParabolic.FunctionSpaces.Evolution.HPath.interior U t x < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k
        then (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ else 0) •
        (((zU t).val.snd - (zV t).val.snd) x)
  jointValue : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ
  jointValue_stronglyMeasurable : StronglyMeasurable jointValue
  jointValue_slice : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
    (PParabolic.FunctionSpaces.Evolution.HPath.interior U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => jointValue (x,t)
  flux_integrable : ∀ k, Integrable
    (fun t => ∫ x, inner ℝ
      (PParabolic.Equation.pFlux p ((zU t).val.snd x) - PParabolic.Equation.pFlux p ((zV t).val.snd x))
      ((tests k t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)

structure _root_.PParabolic.Boundary.Internal.Necessity.SourceSignTestedEndpoint
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hpositive : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∃ P : PParabolic.Sobolev p ho,
        P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zU t-zV t) ∧
        P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho)
    (htests : PParabolic.Boundary.Internal.Necessity.SourceSignTestAdmissibility (hn := hn) (hb := hb)
      U zU zV hp hpositive) : Type where
  primitive_identity : ∀ k,
    (∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ t, d t (htests.tests k t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  flux_nonnegative : ∀ k, 0 ≤ ∫ t, ∫ x, inner ℝ
    (PParabolic.Equation.pFlux p ((zU t).val.snd x) - PParabolic.Equation.pFlux p ((zV t).val.snd x))
    ((htests.tests k t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  tested_endpoint_inequality : ∀ k,
    (∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x) ∂PParabolic.FunctionSpaces.spatialMeasure D) +
      ∫ t, ∫ x, inner ℝ
        (PParabolic.Equation.pFlux p ((zU t).val.snd x) - PParabolic.Equation.pFlux p ((zV t).val.snd x))
        ((htests.tests k t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ≤
      ∫ t, ∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T

/-- Positive-part data package the canonical positive part and its clipped
profiles. -/
structure _root_.PParabolic.Boundary.Internal.Necessity.SourceSignPositivePartData
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    {b T : ℝ} (zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho) where
  w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb
  w_memLp : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  w_char : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
    (w t).scalarLp x = max ((zU t).val.fst x-(zV t).val.fst x) 0 ∧
    (w t).gradientLp x =
      (if 0 < (zU t).val.fst x-(zV t).val.fst x
        then (zU t).val.snd x-(zV t).val.snd x else 0)
  clips : ∀ eps : ℝ, 0 < eps →
    ∃ v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (v t).scalarLp x = min ((w t).scalarLp x) eps ∧
        (v t).gradientLp x =
          (if 0 < (w t).scalarLp x ∧ (w t).scalarLp x < eps
            then (w t).gradientLp x else 0)

structure _root_.PParabolic.Boundary.Internal.Necessity.SourceSignClipData
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) where
  tests : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb
  tests_memLp : ∀ k, MemLp (tests k) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  test_value : ∀ k, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
    (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (tests k t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
  test_gradient : ∀ k, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
    (tests k t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
      (if 0 < PParabolic.FunctionSpaces.Evolution.HPath.interior U t x ∧ PParabolic.FunctionSpaces.Evolution.HPath.interior U t x < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k
        then (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ else 0) •
        (((zU t).val.snd - (zV t).val.snd) x)

private noncomputable def sourceSignPositivePartData_of_zeroTrace
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    {b T : ℝ} (zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hzu : MemLp zU p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hzv : MemLp zV p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hpositive : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∃ P : PParabolic.Sobolev p ho,
        P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zU t - zV t) ∧
        P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho) :
    PParabolic.Boundary.Internal.Necessity.SourceSignPositivePartData hn p ho hb hl zU zV := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  have htrace : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ xi ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D,
      PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (zU t) xi ≤ PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p ho hb hl (zV t) xi := by
    filter_upwards [hpositive] with t ht
    obtain ⟨P,hP,hPzero⟩ := ht
    obtain ⟨Q,hQv,_hQg,_hQt,hQzeroiff⟩ :=
      PParabolic.Equation.Internal.Replacement.spatialTrace_shifted_positivePart hn p D ho hb hl
        (zU t) (zV t) 0
    have hPval : P.val.fst =ᵐ[μ] fun x =>
        max ((zU t).val.fst x - (zV t).val.fst x) 0 := by
      rw [hP]
      filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (zU t-zV t),
        Lp.coeFn_sub (zU t).val.fst (zV t).val.fst] with x hx hsub
      rw [hx]
      change max (((zU t).val.fst - (zV t).val.fst) x) 0 = _
      rw [hsub, Pi.sub_apply]
    have hQval : Q.val.fst =ᵐ[μ] fun x =>
        max ((zU t).val.fst x - (zV t).val.fst x) 0 := by
      filter_upwards [hQv] with x hx
      simpa using hx
    have hPQ : P = Q :=
      PParabolic.Sobolev.value_injective p ho (Lp.ext (hPval.trans hQval.symm))
    have hQzero : Q ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho := by
      rw [← hPQ]
      exact hPzero
    simpa using hQzeroiff.mp hQzero
  let hbase := PParabolic.Equation.Internal.Replacement.exists_ordered_trace_positivePart_profile
    hn p D ho hb hl b T 0 zU zV hzu hzv (by simpa using htrace)
  let w := Classical.choose hbase
  have hbaseSpec := Classical.choose_spec hbase
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hbaseSpec.1
  have hchar : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂μ,
      (w t).scalarLp x = max ((zU t).val.fst x-(zV t).val.fst x) 0 ∧
      (w t).gradientLp x =
        (if 0 < (zU t).val.fst x-(zV t).val.fst x
          then (zU t).val.snd x-(zV t).val.snd x else 0) := by
    filter_upwards [hbaseSpec.2.1] with t ht
    filter_upwards [ht] with x hx
    simpa only [sub_zero] using hx
  exact ⟨w,hw,hchar,hbaseSpec.2.2⟩

/-- Construct the actual clipped Bochner Dirichlet tests and prove their
source value and physical-gradient identities. -/
noncomputable def _root_.PParabolic.Boundary.Internal.Necessity.sourceSignClipData_of_profiles
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    {b T : ℝ}
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Evolution.HPath.interior U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (zU t).val.fst x - (zV t).val.fst x)
    (data : PParabolic.Boundary.Internal.Necessity.SourceSignPositivePartData (hn := hn) p ho hb hl zU zV) :
    PParabolic.Boundary.Internal.Necessity.SourceSignClipData (hn := hn) (hb := hb) (U := U) (zU := zU) (zV := zV) hp := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let w := data.w
  have hchar := data.w_char
  have hclip := data.clips
  let clipData (k : ℕ) : ∃ v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂μ,
        (v t).scalarLp x = min ((w t).scalarLp x) (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) ∧
        (v t).gradientLp x =
          (if 0 < (w t).scalarLp x ∧ (w t).scalarLp x < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k
            then (w t).gradientLp x else 0) :=
    hclip (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k)
  let v : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun k => Classical.choose (clipData k)
  have hvData (k : ℕ) := Classical.choose_spec (clipData k)
  have hvMem (k : ℕ) : MemLp (v k) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := (hvData k).1
  have hvChar (k : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂μ,
      (v k t).scalarLp x = min ((w t).scalarLp x) (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k) ∧
      (v k t).gradientLp x =
        (if 0 < (w t).scalarLp x ∧ (w t).scalarLp x < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k
          then (w t).gradientLp x else 0) := (hvData k).2
  let testClip : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    fun k t => (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ • v k t
  have htestMem (k : ℕ) : MemLp (testClip k) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    change MemLp (fun t => (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ • v k t) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    exact (hvMem k).const_smul ((PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹)
  have htestVal (k : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (testClip k t) : PParabolic.Space n → ℝ) =ᵐ[μ]
        fun x => PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x) := by
    filter_upwards [hvalue, hchar, hvChar k] with t hU hwt hvt
    have hmap : PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (testClip k t) =
        (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ • PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (v k t) := by
      simp [testClip]
    rw [hmap]
    filter_upwards [hU, hwt, hvt, (v k t).toValueLp_ae hp,
      Lp.coeFn_smul (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (v k t))] with
      x hx hwtX hvtX hvTo hsmul
    rw [hsmul]
    change (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (v k t) : PParabolic.Space n → ℝ) x = _
    rw [hvTo, hvtX.1, hwtX.1, hx]
    simp [PParabolic.Boundary.Internal.Necessity.sourceSignProfile, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,
      min_comm]
  have htestGrad (k : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (testClip k t).gradientLp =ᵐ[μ] fun x =>
        (if 0 < PParabolic.FunctionSpaces.Evolution.HPath.interior U t x ∧
            PParabolic.FunctionSpaces.Evolution.HPath.interior U t x < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k
          then (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ else 0) •
          (((zU t).val.snd - (zV t).val.snd) x) := by
    filter_upwards [hvalue, hchar, hvChar k] with t hU hwt hvt
    filter_upwards [hU, hwt, hvt,
      Lp.coeFn_smul (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ (v k t).gradientLp,
      Lp.coeFn_sub (zU t).val.snd (zV t).val.snd] with
      x hx hwtX hvtX hsmul hsub
    change ((PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ • (v k t)).gradientLp x = _
    rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_smul]
    rw [hsmul]
    change (PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k)⁻¹ • (v k t).gradientLp x = _
    rw [hvtX.2, hwtX.1, hwtX.2, hsub, hx]
    let d := (zU t).val.fst x - (zV t).val.fst x
    by_cases hd : 0 < d
    · have hmax : max d 0 = d := max_eq_left hd.le
      rw [hmax]
      by_cases heps : d < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k
      · simp [d, hd, heps]
      · simp [d, hd, heps]
    · have hdle : d ≤ 0 := le_of_not_gt hd
      have hmax : max d 0 = 0 := max_eq_right hdle
      rw [hmax]
      simp [d, hd]
  exact ⟨testClip, htestMem, htestVal, htestGrad⟩

structure _root_.PParabolic.Boundary.Internal.Necessity.SourceSignDifferenceJointData
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {b T : ℝ}
    (zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho) where
  uValue : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ
  vValue : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ
  uGradient : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n
  vGradient : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n
  uValue_sm : StronglyMeasurable uValue
  vValue_sm : StronglyMeasurable vValue
  uGradient_memLp : MemLp uGradient p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
  vGradient_memLp : MemLp vGradient p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
  slices : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
    ((zU t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => uValue (x,t)) ∧
    ((zV t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => vValue (x,t)) ∧
    ((zU t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => uGradient (x,t)) ∧
    ((zV t).val.snd =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => vGradient (x,t))

/-- Assuming positive-part data `data` and `Lp` membership for both paths, the
source and comparison functions have joint value and gradient representatives. -/
private theorem sourceSignDifferenceJointData_nonempty
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) {b T : ℝ} (hbt : b < T)
    (zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hzu : MemLp zU p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hzv : MemLp zV p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (data : PParabolic.Boundary.Internal.Necessity.SourceSignPositivePartData (hn := hn) p ho hb hl zU zV) :
    Nonempty (PParabolic.Boundary.Internal.Necessity.SourceSignDifferenceJointData (hn := hn) zU zV) := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let w := data.w
  have hwpval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (w t).scalarLp =ᵐ[μ] fun x => max ((zU t).val.fst x-(zV t).val.fst x) 0 := by
    filter_upwards [data.w_char] with t ht
    filter_upwards [ht] with x hx
    exact hx.1
  obtain ⟨Uj,Vj,Gu,Gv,Gw,hUsm,hVsm,_hGusm,_hGvsm,_hGwsm,_hUlp,_hVlp,hGulp,hGvlp,
    _hGwlP,hslices,_hmask,_hfluxU,_hfluxV,_hfluxBase,_hdualPair,_hsourcePair⟩ :=
    PParabolic.Equation.Internal.Evolution.positive_part_difference_pairings_integrable hn p ho hb b T hbt
      zU zV hzu hzv w data.w_memLp hwpval (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (memLp_const (0 : StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)))
      (memLp_const (0 : StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)))
      (memLp_const (0 : StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)))
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((zU t).val.fst =ᵐ[μ] fun x => Uj (x,t)) ∧
      ((zV t).val.fst =ᵐ[μ] fun x => Vj (x,t)) ∧
      ((zU t).val.snd =ᵐ[μ] fun x => Gu (x,t)) ∧
      ((zV t).val.snd =ᵐ[μ] fun x => Gv (x,t)) := by
    filter_upwards [hslices] with t ht
    exact ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩
  exact ⟨⟨Uj,Vj,Gu,Gv,hUsm,hVsm,hGulp,hGvlp,hsections⟩⟩

/-- Assuming positive-part data `data` and `Lp` membership for both paths,
select joint value and gradient representatives for the source and comparison
functions. -/
noncomputable def _root_.PParabolic.Boundary.Internal.Necessity.sourceSignDifferenceJointData_of_profiles
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) {b T : ℝ} (hbt : b < T)
    (zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hzu : MemLp zU p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hzv : MemLp zV p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (data : PParabolic.Boundary.Internal.Necessity.SourceSignPositivePartData (hn := hn) p ho hb hl zU zV) :
    PParabolic.Boundary.Internal.Necessity.SourceSignDifferenceJointData (hn := hn) zU zV :=
  Classical.choice (Wiener.Necessity.sourceSignDifferenceJointData_nonempty hn p ho hb hl hbt
    zU zV hzu hzv data)

structure _root_.PParabolic.Boundary.Internal.Necessity.SourceSignJointData
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (clips : PParabolic.Boundary.Internal.Necessity.SourceSignClipData (hn := hn) (hb := hb) U zU zV hp) where
  jointValue : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ
  jointValue_stronglyMeasurable : StronglyMeasurable jointValue
  jointValue_slice : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
    (PParabolic.FunctionSpaces.Evolution.HPath.interior U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => jointValue (x,t)
  flux_integrable : ∀ k, Integrable
    (fun t => ∫ x, inner ℝ
      (PParabolic.Equation.pFlux p ((zU t).val.snd x) - PParabolic.Equation.pFlux p ((zV t).val.snd x))
      ((clips.tests k t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)

/-- Build the H-path joint value and prove all clipped test flux pairings
integrable using the two homogeneous/forced joint gradients. -/
noncomputable def _root_.PParabolic.Boundary.Internal.Necessity.sourceSignJointData_of_profiles
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Evolution.HPath.interior U t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => (zU t).val.fst x - (zV t).val.fst x)
    (pair : PParabolic.Boundary.Internal.Necessity.SourceSignDifferenceJointData (hn := hn) zU zV)
    (clips : PParabolic.Boundary.Internal.Necessity.SourceSignClipData (hn := hn) (hb := hb) U zU zV hp) :
    PParabolic.Boundary.Internal.Necessity.SourceSignJointData U zU zV hp clips := by
  classical
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let jointValue : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => pair.uValue y - pair.vValue y
  have hjointSlice : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Evolution.HPath.interior U t : PParabolic.Space n → ℝ) =ᵐ[μ] fun x => jointValue (x,t) := by
    filter_upwards [hvalue, pair.slices] with t hU hs
    filter_upwards [hU, hs.1, hs.2.1] with x hx hu hv
    rw [hx, hu, hv]
  have hjointSm : StronglyMeasurable jointValue := pair.uValue_sm.sub pair.vValue_sm
  have hflux (k : ℕ) : Integrable
      (fun t => ∫ x, inner ℝ
        (PParabolic.Equation.pFlux p ((zU t).val.snd x)-PParabolic.Equation.pFlux p ((zV t).val.snd x))
        ((clips.tests k t).gradientLp x) ∂μ) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    let testJointData := PParabolic.FunctionSpaces.Internal.Evolution.exists_joint_representatives U
      (clips.tests k) (clips.tests_memLp k)
    let _Utest := Classical.choose testJointData
    have hTestJoint1 := Classical.choose_spec testJointData
    let Gtest := Classical.choose hTestJoint1
    have hTestJoint2 := Classical.choose_spec hTestJoint1
    rcases hTestJoint2 with ⟨hjoint,_hUtestLp,hGtestLp⟩
    change _ ∧ _ ∧ _ at hjoint
    rcases hjoint with ⟨_hUae,_hGae,hjointSlices⟩
    have hpairU := PParabolic.Equation.Internal.integrable_pFlux_inner p pair.uGradient_memLp hGtestLp
    have hpairV := PParabolic.Equation.Internal.integrable_pFlux_inner p pair.vGradient_memLp hGtestLp
    have hpair : Integrable
        (fun y => inner ℝ (PParabolic.Equation.pFlux p (pair.uGradient y)-PParabolic.Equation.pFlux p (pair.vGradient y))
          (Gtest y)) ν :=
      (hpairU.sub hpairV).congr (ae_of_all ν fun y =>
        (inner_sub_left _ _ _).symm)
    have hslice : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => Gtest (x,t)) =ᵐ[μ] fun x => (clips.tests k t).gradientLp x := by
      filter_upwards [hjointSlices] with t ht
      exact ht.2
    have hfluxEq : (fun t => ∫ x, inner ℝ
        (PParabolic.Equation.pFlux p ((zU t).val.snd x)-PParabolic.Equation.pFlux p ((zV t).val.snd x))
        ((clips.tests k t).gradientLp x) ∂μ) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
        (fun t => ∫ x, inner ℝ (PParabolic.Equation.pFlux p (pair.uGradient (x,t))-
          PParabolic.Equation.pFlux p (pair.vGradient (x,t)))
          (Gtest (x,t)) ∂μ) := by
      filter_upwards [pair.slices,hslice] with t hs ht
      apply integral_congr_ae
      filter_upwards [hs.2.2.1,hs.2.2.2,ht] with x hu hv hg
      simp only [hu,hv,hg]
    exact hpair.integral_prod_right.congr hfluxEq.symm
  exact ⟨jointValue, hjointSm, hjointSlice, hflux⟩

/-- Assemble the source test admissibility fields from the proven clipped and
joint data. -/
noncomputable def _root_.PParabolic.Boundary.Internal.Necessity.sourceSignTestAdmissibility_of_profiles
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hpositive : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∃ P : PParabolic.Sobolev p ho,
        P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zU t - zV t) ∧
        P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho)
    (clips : PParabolic.Boundary.Internal.Necessity.SourceSignClipData (hn := hn) (hb := hb) U zU zV hp)
    (joint : PParabolic.Boundary.Internal.Necessity.SourceSignJointData U zU zV hp clips) :
    PParabolic.Boundary.Internal.Necessity.SourceSignTestAdmissibility (hn := hn) (hb := hb) U zU zV hp hpositive := by
  exact ⟨clips.tests, clips.tests_memLp, clips.test_value, clips.test_gradient,
    joint.jointValue, joint.jointValue_stronglyMeasurable, joint.jointValue_slice,
    joint.flux_integrable⟩

/-- Assuming the distributional equation `hweak`, time-derivative integrability
`hd`, initial order `hinitial`, source integrability and nonnegativity `hf`
and `hf0`, positive-part data `hpositive` and `hdifferenceEq`, and test
admissibility `htests`, this definition packages the endpoint primitive
inequality and tested endpoint data. -/
noncomputable def _root_.PParabolic.Boundary.Internal.Necessity.sourceSignProfileEndpoint_of_test_admissibility
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (U : PParabolic.FunctionSpaces.Evolution.HPath D b T) (zU zV : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hinitial : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ 0)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hf0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y)
    (hpositive : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∃ P : PParabolic.Sobolev p ho,
        P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zU t - zV t) ∧
        P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho)
    (hdifferenceEq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ φ : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      d t φ + ∫ x, inner ℝ
        (PParabolic.Equation.pFlux p ((zU t).val.snd x) - PParabolic.Equation.pFlux p ((zV t).val.snd x))
        (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D =
      ∫ x, f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp φ) x ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (htests : PParabolic.Boundary.Internal.Necessity.SourceSignTestAdmissibility (hn := hn) (hb := hb) U zU zV hp hpositive) :
    PParabolic.Boundary.Internal.Necessity.SourceSignProfileEndpoint (PParabolic.FunctionSpaces.spatialMeasure D)
      (fun x => U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x) (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ×
      PParabolic.Boundary.Internal.Necessity.SourceSignTestedEndpoint hp hbt U zU zV d f hpositive htests := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let M := ∫ y, f y ∂ν
  let w : PParabolic.Space n → ℝ := fun x => U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x
  let Ujoint := htests.jointValue
  have hUjoint := htests.jointValue_stronglyMeasurable
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  letI : IsFiniteMeasure ν := inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hsource_nonneg : 0 ≤ M := integral_nonneg_of_ae hf0
  let vol : ℝ := μ.real Set.univ
  have hvol : 0 ≤ vol := by dsimp [vol]; exact measureReal_nonneg
  have hconst (c : ℝ) : Integrable (fun _x : PParabolic.Space n => c) μ := integrable_const c
  have hconstInt (c : ℝ) : (∫ _x, c ∂μ) = c * vol := by
    simp [vol, mul_comm]
  have hposInt : Integrable (fun x => max (w x) 0) μ := by
    have hm : MemLp (fun x => max (w x) 0) 2 μ := by
      have hp := Lp.memLp (Lp.posPart (U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)))
      apply hp.ae_eq
      filter_upwards [Lp.coeFn_posPart (U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt))] with x hx
      simpa only [w] using hx
    exact (hm.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)).integrable le_rfl
  have hJint (k : ℕ) : Integrable (fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x)) μ := by
    obtain ⟨A,hA⟩ := PParabolic.Boundary.Internal.Necessity.sourceSignProfile_lipschitz k
    exact PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.integrable_primitive (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_hasDerivAt k) hA
      (U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt))
  have hε (k : ℕ) : 0 < PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_pos k
  have hεlim : Tendsto PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon atTop (𝓝 0) := PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon_tendsto_zero
  have hSmono (k : ℕ) : Monotone (PParabolic.Boundary.Internal.Necessity.sourceSignProfile k) := Wiener.Necessity.sourceSignProfile_monotone k
  have hSbounds (k : ℕ) (s : ℝ) :
      0 ≤ PParabolic.Boundary.Internal.Necessity.sourceSignProfile k s ∧ PParabolic.Boundary.Internal.Necessity.sourceSignProfile k s ≤ 1 :=
    PParabolic.Boundary.Internal.Necessity.sourceSignProfile_bounds k s
  have hSzero (k : ℕ) (s : ℝ) (hs : s ≤ 0) :
      PParabolic.Boundary.Internal.Necessity.sourceSignProfile k s = 0 := PParabolic.Boundary.Internal.Necessity.sourceSignProfile_zero k hs
  have hSone (k : ℕ) (s : ℝ) (hs : PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k ≤ s) :
      PParabolic.Boundary.Internal.Necessity.sourceSignProfile k s = 1 := Wiener.Necessity.sourceSignProfile_one k hs
  have hSlip (k : ℕ) : ∃ L : ℝ≥0, LipschitzWith L (PParabolic.Boundary.Internal.Necessity.sourceSignProfile k) :=
    PParabolic.Boundary.Internal.Necessity.sourceSignProfile_lipschitz k
  have hJder (k : ℕ) (s : ℝ) : HasDerivAt (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k)
      (PParabolic.Boundary.Internal.Necessity.sourceSignProfile k s) s := PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_hasDerivAt k s
  have hJnonneg (k : ℕ) (s : ℝ) : 0 ≤ PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k s :=
    PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_nonneg k s
  have hJbelow (k : ℕ) (s : ℝ) : PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k s ≤ max s 0 :=
    PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_le_positivePart k s
  have hJapprox (k : ℕ) (s : ℝ) :
      max s 0 ≤ PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k s + PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon k :=
    PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_approx k s
  have hendpoint (k : ℕ) :
      ((∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x) ∂μ) ≤ M) ∧
      ((∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x) ∂μ) =
        ∫ t, d t (htests.tests k t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (0 ≤ ∫ t, ∫ x, inner ℝ
        (PParabolic.Equation.pFlux p ((zU t).val.snd x) - PParabolic.Equation.pFlux p ((zV t).val.snd x))
        ((htests.tests k t).gradientLp x) ∂μ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ((∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x) ∂μ) +
        ∫ t, ∫ x, inner ℝ
          (PParabolic.Equation.pFlux p ((zU t).val.snd x) - PParabolic.Equation.pFlux p ((zV t).val.snd x))
          ((htests.tests k t).gradientLp x) ∂μ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ≤
        ∫ t, ∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
          ∂μ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    obtain ⟨A,hA⟩ := PParabolic.Boundary.Internal.Necessity.sourceSignProfile_lipschitz k
    have hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (htests.tests k t) : PParabolic.Space n → ℝ) =ᵐ[μ]
          fun x => (fun _ : PParabolic.Space n => 1) x *
            PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x) := by
      filter_upwards [htests.test_value k] with t ht
      simpa using ht
    have hchain := PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy_time_identity hp hbt U
      (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive_hasDerivAt k) hA (Wiener.Necessity.sourceSignProfile_monotone k)
      (fun _ : PParabolic.Space n => 1) measurable_const (fun _ => by norm_num)
      (fun _ => by norm_num) (d := d) (w := htests.tests k)
      hd (htests.tests_memLp k) hweak hshared
    have htime : PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) =
        PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      have hset : PParabolic.FunctionSpaces.Internal.Evolution.timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) = Set.univ := by
        ext t
        constructor
        · intro _
          simp
        · intro _
          exact ⟨t.property.1, t.property.2.le⟩
      rw [PParabolic.FunctionSpaces.Evolution.timeSliceMeasure, hset, Measure.restrict_univ]
    have hprim := hchain.2 (PParabolic.FunctionSpaces.Evolution.initialTime hbt) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) hbt.le
    have hinitJ : (∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) ∂μ) = 0 := by
      have hzero : (fun x => PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x)) =ᵐ[μ]
          (fun _ => (0 : ℝ)) := by
        filter_upwards [hinitial] with x hx
        exact Wiener.Necessity.sourceSignPrimitive_eq_zero_of_nonpos k hx
      calc
        _ = ∫ x, (0 : ℝ) ∂μ := integral_congr_ae hzero
        _ = 0 := by simp
    have hterm : (∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x) ∂μ) =
        ∫ t, d t (htests.tests k t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      change PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (fun _ : PParabolic.Space n => 1) (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k)
          (U (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) -
        PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy (fun _ : PParabolic.Space n => 1) (PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k)
          (U (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) = _ at hprim
      simp only [PParabolic.Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy, one_mul] at hprim
      rw [hinitJ] at hprim
      rw [htime] at hprim
      simpa [w] using hprim
    have hfluxnonneg : 0 ≤ ∫ t, ∫ x, inner ℝ
        (PParabolic.Equation.pFlux p ((zU t).val.snd x) - PParabolic.Equation.pFlux p ((zV t).val.snd x))
        ((htests.tests k t).gradientLp x) ∂μ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      have hae : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, 0 ≤ ∫ x, inner ℝ
          (PParabolic.Equation.pFlux p ((zU t).val.snd x) - PParabolic.Equation.pFlux p ((zV t).val.snd x))
          ((htests.tests k t).gradientLp x) ∂μ := by
        filter_upwards [htests.test_gradient k] with t ht
        apply integral_nonneg_of_ae
        filter_upwards [ht, Lp.coeFn_sub (zU t).val.snd (zV t).val.snd] with x hx hsub
        rw [hx, real_inner_smul_right]
        have hsub' : ((zU t).val.snd - (zV t).val.snd) x =
            (zU t).val.snd x - (zV t).val.snd x := by
          exact hsub
        rw [hsub']
        exact mul_nonneg (Wiener.Necessity.sourceSignProfile_slope_nonneg k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x))
          (PParabolic.Equation.Internal.pFlux_monotone p ((zU t).val.snd x) ((zV t).val.snd x))
      exact integral_nonneg_of_ae hae
    have hsourceInt : Integrable
        (fun y => f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint y)) ν := by
      have hsm : AEStronglyMeasurable
          (fun y => f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint y)) ν :=
        hf.aestronglyMeasurable.mul
          ((PParabolic.Boundary.Internal.Necessity.sourceSignProfile_lipschitz k).choose_spec.continuous.comp_stronglyMeasurable
            hUjoint).aestronglyMeasurable
      apply hf.mono' hsm
      filter_upwards [hf0] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (PParabolic.Boundary.Internal.Necessity.sourceSignProfile_bounds k _).1]
      calc
        |f y| * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint y) ≤ |f y| :=
          mul_le_of_le_one_right (abs_nonneg (f y)) (PParabolic.Boundary.Internal.Necessity.sourceSignProfile_bounds k _).2
        _ = f y := abs_of_nonneg hy
    have hsourcele : ∫ y, f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint y) ∂ν ≤ M := by
      apply integral_mono_ae hsourceInt hf
      filter_upwards [hf0] with y hy
      calc
        f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint y) ≤ f y * 1 :=
          mul_le_mul_of_nonneg_left (PParabolic.Boundary.Internal.Necessity.sourceSignProfile_bounds k _).2 hy
        _ = f y := by ring
    have hsectionEq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x) ∂μ) =
        ∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint (x,t)) ∂μ := by
      filter_upwards [htests.jointValue_slice] with t ht
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      exact congrArg (fun s => f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k s) hx
    have hsourceTimeEq :
        (∫ t, ∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
          ∂μ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ y, f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint y) ∂ν := by
      calc
        _ = ∫ t, ∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint (x,t))
              ∂μ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := integral_congr_ae hsectionEq
        _ = ∫ y, f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint y) ∂ν := by
          change _ = ∫ y, f y * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (Ujoint y)
            ∂(μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
          rw [← integral_prod_symm _ hsourceInt]
    have hpointwiseTest : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        d t (htests.tests k t) +
          ∫ x, inner ℝ
            (PParabolic.Equation.pFlux p ((zU t).val.snd x) - (PParabolic.Equation.pFlux p ((zV t).val.snd x)))
            ((htests.tests k t).gradientLp x) ∂μ =
          ∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x) ∂μ := by
      filter_upwards [hdifferenceEq, htests.test_value k] with t heq hvalue
      calc
        _ = ∫ x, f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (htests.tests k t)) x ∂μ :=
          heq (htests.tests k t)
        _ = ∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x) ∂μ := by
          apply integral_congr_ae
          filter_upwards [hvalue] with x hx
          rw [hx]
    have htestedIntegral :
        (∫ t, d t (htests.tests k t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
          ∫ t, ∫ x, inner ℝ
            (PParabolic.Equation.pFlux p ((zU t).val.snd x) - (PParabolic.Equation.pFlux p ((zV t).val.snd x)))
            ((htests.tests k t).gradientLp x) ∂μ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T =
          ∫ t, ∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
            ∂μ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      have h := integral_congr_ae hpointwiseTest
      rw [integral_add hchain.1 (htests.flux_integrable k)] at h
      exact h
    have htestle : (∫ t, d t (htests.tests k t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ M := by
      rw [hsourceTimeEq] at htestedIntegral
      linarith [htestedIntegral, hfluxnonneg, hsourcele]
    have hprimitivele : (∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x) ∂μ) ≤ M := by
      rw [hterm]
      exact htestle
    have hdisplay : (∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x) ∂μ) +
        ∫ t, ∫ x, inner ℝ
          (PParabolic.Equation.pFlux p ((zU t).val.snd x) - PParabolic.Equation.pFlux p ((zV t).val.snd x))
          ((htests.tests k t).gradientLp x) ∂μ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T ≤
        ∫ t, ∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
          ∂μ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
      have heq : (∫ x, PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive k (w x) ∂μ) +
          ∫ t, ∫ x, inner ℝ
            (PParabolic.Equation.pFlux p ((zU t).val.snd x) - (PParabolic.Equation.pFlux p ((zV t).val.snd x)))
            ((htests.tests k t).gradientLp x) ∂μ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T =
          ∫ t, ∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
            ∂μ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        calc
          _ = (∫ t, d t (htests.tests k t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
                ∫ t, ∫ x, inner ℝ
                  (PParabolic.Equation.pFlux p ((zU t).val.snd x) - (PParabolic.Equation.pFlux p ((zV t).val.snd x)))
                  ((htests.tests k t).gradientLp x) ∂μ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
            rw [hterm]
          _ = ∫ t, ∫ x, f (x,t) * PParabolic.Boundary.Internal.Necessity.sourceSignProfile k (PParabolic.FunctionSpaces.Evolution.HPath.interior U t x)
                ∂μ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := htestedIntegral
      exact heq.le
    exact ⟨hprimitivele, hterm, hfluxnonneg, hdisplay⟩
  have hprofiles : PParabolic.Boundary.Internal.Necessity.SourceSignProfileEndpoint μ w M := by
    refine ⟨PParabolic.Boundary.Internal.Necessity.sourceSignEpsilon, hε, hεlim, PParabolic.Boundary.Internal.Necessity.sourceSignProfile,
    PParabolic.Boundary.Internal.Necessity.sourceSignPrimitive, hSmono, hSbounds, hSzero, hSone, hSlip, hJder,
      hJnonneg, hJbelow, hJapprox, vol, hvol, hconst, hconstInt,
      hposInt, hJint, fun k => (hendpoint k).1⟩
  refine ⟨hprofiles, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact (hendpoint k).2.1
  · intro k
    exact (hendpoint k).2.2.1
  · intro k
    simpa [w, μ] using (hendpoint k).2.2.2

/-- Assuming the distributional difference equation `hweak`, time-derivative
integrability `hd`, initial order `hinitial`, positive-part data `hpositive`,
the tested equation `hdifferenceEq`, source integrability and nonnegativity
`hf` and `hf0`, and test admissibility `htests`, the difference satisfies the
coefficient-one terminal contraction. -/
private theorem original_difference_terminal_contraction
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (u v : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (zu zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (du dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (u - v) (du - dv))
    (hd : MemLp (du - dv) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hinitial : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hpositive : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∃ P : PParabolic.Sobolev p ho,
        P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zu t - zv t) ∧
        P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p ho)
    (hdifferenceEq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ φ : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (du t - dv t) φ + ∫ x, inner ℝ
        (PParabolic.Equation.pFlux p ((zu t).val.snd x) - PParabolic.Equation.pFlux p ((zv t).val.snd x))
        (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D =
      ∫ x, f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp φ) x
        ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hf0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y)
    (htests : PParabolic.Boundary.Internal.Necessity.SourceSignTestAdmissibility (hn := hn) (hb := hb) (u - v) zu zv hp hpositive) :
    (∫ x, max ((u - v) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x) 0 ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
      ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  have hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      (u - v) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ 0 := by
    filter_upwards [hinitial,
      Lp.coeFn_sub (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (v (PParabolic.FunctionSpaces.Evolution.initialTime hbt))] with x hx hsub
    change ((u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) - v (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) : PParabolic.FunctionSpaces.ValueLp D) x ≤ 0
    rw [hsub]
    exact sub_nonpos.mpr hx
  let hprofiles := PParabolic.Boundary.Internal.Necessity.sourceSignProfileEndpoint_of_test_admissibility hp hbt
    (u-v) zu zv (du-dv) hweak hd hinit f hf hf0 hpositive hdifferenceEq htests
  exact sharp_l1_from_source_sign_profiles (PParabolic.FunctionSpaces.spatialMeasure D)
    (fun x => (u-v) (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x)
    (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) hprofiles.1


/-- Assuming the full-energy witness `henergy`, forced equation `hequ`, initial
trace `hinitial`, solution bound `hbound`, and source integrability and
nonnegativity `hf` and `hf0`, this theorem constructs a homogeneous comparison
and derives the sign tests, endpoint primitive and physical-flux identities,
and coefficient-one contraction. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.excess_difference_source_contraction_from_original_data
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (R : ℝ) (hR : 0 < R) (b T : ℝ) (hbt : b < T)
    (c H : ℝ) (hc : 0 ≤ c) (hcH : c < H)
    (u0 : PParabolic.Space n → ℝ) (hu0 : MemLp u0 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)))
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T)
    (zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R))
    (du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R))
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (henergy : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
      (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hp) u zu du)
    (hequ : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
      (show 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val from by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
            2 * (n : ℝ) / ((n : ℝ) + 1) :=
          (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
        exact hcmp.trans hp) f zu du)
    (hinitial : (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)] u0)
    (hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      0 ≤ u.interior t x ∧ u.interior t x ≤ H)
    (hf : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b T))
    (hf0 : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b T, 0 ≤ f y) :
    let hpH : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
          2 * (n : ℝ) / ((n : ℝ) + 1) :=
        (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
      exact hcmp.trans hp
    ∃ (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T)
      (zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R))
      (dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpH v zv dv ∧
      (∃ k : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T,
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpH v k ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          k t x = H) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ ξ ∂PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure (PParabolic.euclideanBall (n := n) R),
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
            (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
            (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
            (zv t) ξ = H) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          c ≤ v t x ∧ v t x ≤ H) ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
          v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x = max (u0 x) c)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
        0 ≤ u t x ∧ u t x ≤ H) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
        u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) ∧
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
        max (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x - v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) 0 = 0) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∃ P : PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
          P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zu t - zv t) ∧
          P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) ∧
          PParabolic.FunctionSpaces.Internal.BoundaryTrace.spatialTrace hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
            (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
            (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR) P = 0) ∧
      PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpH (u-v) (fun t => du t-dv t) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ φ : PParabolic.FunctionSpaces.DirichletSpace hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) (PParabolic.Analysis.isBounded_euclideanBall (n := n) R),
        (du t-dv t) φ + ∫ x, inner ℝ
          (PParabolic.Equation.pFlux p ((zu t).val.snd x) - PParabolic.Equation.pFlux p ((zv t).val.snd x)) (φ.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R) =
        ∫ x, f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpH φ) x
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
        (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpH
        (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => 0) zv dv ∧
      ∃ (hpositive : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ∃ P : PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
          P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zu t-zv t) ∧
          P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)),
        Nonempty (Σ htests : PParabolic.Boundary.Internal.Necessity.SourceSignTestAdmissibility
            (hn := hn) (hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
            (u-v) zu zv hpH hpositive,
          PParabolic.Boundary.Internal.Necessity.SourceSignProfileEndpoint (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R))
            (fun x => ((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T)
              (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) x)
            (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b T) ×
          PParabolic.Boundary.Internal.Necessity.SourceSignTestedEndpoint hpH hbt (u-v) zu zv (fun t => du t-dv t) f
            hpositive htests) ∧
        (∫ x, max (((u-v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) b T)
            (PParabolic.FunctionSpaces.Evolution.terminalTime hbt)) x) 0 ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) ≤
          ∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b T := by
  have hpH : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hcmp : 2 * (n : ℝ) / ((n : ℝ) + 2) <
        2 * (n : ℝ) / ((n : ℝ) + 1) :=
      (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
    exact hcmp.trans hp
  obtain ⟨v, zv, dv, hvEnergy, hcomparison, hUrange, horder, hinitPos,
      hpositiveFull, hweak, hdifferenceEq⟩ :=
    PParabolic.Boundary.Internal.Necessity.excess_difference_from_original_data n hn p hp hp2 R hR b T hbt c H hc hcH
      u0 hu0 u zu du f henergy hequ hinitial hbound
  have hpositive : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∃ P : PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
        P = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (zu t - zv t) ∧
        P ∈ PParabolic.FunctionSpaces.Internal.zeroTraceSubspace p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) := by
    filter_upwards [hpositiveFull] with t ht
    obtain ⟨P, hP, hzero, _htrace⟩ := ht
    exact ⟨P, hP, hzero⟩
  have hdu : MemLp du p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa using henergy.2.1
  have hdv : MemLp dv p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa using hvEnergy.2.1
  have hd : MemLp (du - dv) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hdu.sub hdv
  have hvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Evolution.HPath.interior (u-v) t : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)]
        fun x => (zu t).val.fst x - (zv t).val.fst x := by
    filter_upwards [henergy.2.2.1, hvEnergy.2.2.1] with t hu hv
    filter_upwards [Lp.coeFn_sub (PParabolic.FunctionSpaces.Evolution.HPath.interior u t) (PParabolic.FunctionSpaces.Evolution.HPath.interior v t), hu, hv]
      with x hpath huX hvX
    change (PParabolic.FunctionSpaces.Evolution.HPath.interior u t - PParabolic.FunctionSpaces.Evolution.HPath.interior v t : PParabolic.FunctionSpaces.ValueLp
      (PParabolic.euclideanBall (n := n) R)) x = _
    rw [hpath, Pi.sub_apply, huX, hvX]
  let pData := Wiener.Necessity.sourceSignPositivePartData_of_zeroTrace hn p
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
    zu zv henergy.1 hvEnergy.1 hpositive
  let clips := PParabolic.Boundary.Internal.Necessity.sourceSignClipData_of_profiles hn p
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
    (u-v) zu zv hpH hvalue pData
  let pair := PParabolic.Boundary.Internal.Necessity.sourceSignDifferenceJointData_of_profiles hn p
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
    hbt zu zv henergy.1 hvEnergy.1 pData
  let joint := PParabolic.Boundary.Internal.Necessity.sourceSignJointData_of_profiles hn p
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
    (u-v) zu zv hpH hvalue pair clips
  let htests := PParabolic.Boundary.Internal.Necessity.sourceSignTestAdmissibility_of_profiles hn p
    (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R)
    (u-v) zu zv hpH hpositive clips joint
  have hvEquation : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p
      (PParabolic.Analysis.isOpen_euclideanBall (n := n) R)
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) R) hpH
      (fun _ : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => 0) zv dv := by
    filter_upwards [hequ, hdifferenceEq] with t hU hDiff
    intro φ
    have hu := hU φ
    have hdiff := hDiff φ
    have hiu := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zu t).val.snd)
      (Lp.memLp φ.gradientLp)
    have hiv := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zv t).val.snd)
      (Lp.memLp φ.gradientLp)
    have hflux :
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x) - PParabolic.Equation.pFlux p ((zv t).val.snd x))
          (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) =
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x)) (φ.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) -
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zv t).val.snd x)) (φ.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) := by
      rw [← integral_sub hiu hiv]
      apply integral_congr_ae
      filter_upwards with x
      rw [inner_sub_left]
    change du t φ + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x))
        (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) =
      ∫ x, f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpH φ) x
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R) at hu
    rw [hflux] at hdiff
    change du t φ - dv t φ + _ = _ at hdiff
    simp only [zero_mul, integral_zero]
    change dv t φ + _ = 0
    linarith
  have hinit : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R),
      (u-v) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ 0 := by
    filter_upwards [horder,
      Lp.coeFn_sub (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (v (PParabolic.FunctionSpaces.Evolution.initialTime hbt))] with x hx hsub
    change ((u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) - v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) : PParabolic.FunctionSpaces.ValueLp
      (PParabolic.euclideanBall (n := n) R)) x) ≤ 0
    rw [hsub]
    exact sub_nonpos.mpr hx
  let hendpoint := PParabolic.Boundary.Internal.Necessity.sourceSignProfileEndpoint_of_test_admissibility hpH hbt
    (u-v) zu zv (du-dv) hweak hd hinit f hf hf0 hpositive hdifferenceEq htests
  refine ⟨v, zv, dv, hvEnergy, hcomparison, hUrange, horder, hinitPos,
    hpositiveFull, hweak, hdifferenceEq, hvEquation, hpositive, ?_, ?_⟩
  · exact ⟨⟨htests, (hendpoint.1, hendpoint.2)⟩⟩
  · exact Wiener.Necessity.original_difference_terminal_contraction hpH hbt u v zu zv du dv
      hweak hd horder f hpositive hdifferenceEq hf hf0 htests


end Wiener.Necessity
end
