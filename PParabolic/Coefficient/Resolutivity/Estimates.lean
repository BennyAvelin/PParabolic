/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Foundations.ShiftedField
public import PParabolic.Coefficient.Resolutivity.Corrections
public import PParabolic.Perron.Coefficient.Vocabulary
import PParabolic.Coefficient.Resolutivity.Solve
import PParabolic.Coefficient.Equation.Evolution
import PParabolic.Coefficient.Equation.ZeroExtension
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates.Graph
import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.OriginalLiftWeak
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyCore
import PParabolic.Coefficient.Resolutivity.Envelope
import PParabolic.Existence.Rothe.EulerOperator

/-! Structural estimates and the two-background flux error for coefficient resolutivity. -/

public section

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory
open scoped Topology
open PParabolic.Existence.Internal.Existence.Rothe (evolution_rpow_sum_estimate)

namespace PParabolic.Coefficient.Internal

/-- Absorb the mixed powers arising from translating the coercivity pairing. -/
private theorem shifted_mixed_powers (p : Exponent) (ε x y : ℝ)
    (hε : 0 < ε) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x ^ (p.val - 1) * y + x * y ^ (p.val - 1) ≤ 2 * ε * x ^ p.val +
      (((p.conjugate * ε) ^ (-p.val / p.conjugate) / p.val) +
        ((p.val * ε) ^ (-p.conjugate / p.val) / p.conjugate)) * y ^ p.val := by
  have h₁ := Analysis.Internal.young_epsilon_reciprocal_power
    p.conjugate p.val ε (x ^ (p.val - 1)) y p.real_holder_conjugate.symm hε
    (Real.rpow_nonneg hx _) hy
  have h₂ := Analysis.Internal.young_epsilon_reciprocal_power
    p.val p.conjugate ε x (y ^ (p.val - 1)) p.real_holder_conjugate hε
    hx (Real.rpow_nonneg hy _)
  rw [← Real.rpow_mul hx, p.sub_one_mul_conjugate] at h₁
  rw [← Real.rpow_mul hy, p.sub_one_mul_conjugate] at h₂
  linarith only [h₁, h₂]

-- The pointwise estimates also hold in dimension zero.
set_option linter.unusedVariables false in
/-- In dimension at least one, shifting a structural resolutivity field by an L^p background gives
almost-everywhere strict monotonicity and uniform growth and coercivity estimates, with errors
of order `‖a z‖ ^ (p.val - 1)` and `‖a z‖ ^ p.val`, respectively. -/
theorem exists_shifted_field_structural_bounds {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
        (Q : Set (Space n × ℝ)) (a : Space n × ℝ → HilbertVec n),
        MemLp a p.q (volume.restrict Q) →
        ∀ᵐ z ∂volume.restrict Q,
          (∀ ξ, ‖shiftedField A a z ξ‖ ≤
              C * (‖ξ‖ ^ (p.val - 1) + ‖a z‖ ^ (p.val - 1)) ∧
            c * ‖ξ‖ ^ p.val - C * ‖a z‖ ^ p.val ≤ inner ℝ (shiftedField A a z ξ) ξ) ∧
          ∀ ξ η, ξ ≠ η → 0 < inner ℝ
            (shiftedField A a z ξ - shiftedField A a z η) (ξ - η) := by
  let r := p.val - 1
  have hr : 0 < r := sub_pos.mpr p.one_lt
  let G := Λ * ((2 : ℝ) ^ r + 1)
  have hG : 0 < G := by
    dsimp [G]
    positivity
  let ε := ν / (4 * Λ)
  have hε : 0 < ε := div_pos hν (mul_pos (by norm_num) hΛ)
  let M := (p.conjugate * ε) ^ (-p.val / p.conjugate) / p.val +
    (p.val * ε) ^ (-p.conjugate / p.val) / p.conjugate
  have hM : 0 ≤ M := by
    dsimp [M]
    have hp' : 0 < p.conjugate := p.real_holder_conjugate.symm.pos
    positivity [p.pos]
  let K := (2 : ℝ) ^ p.val
  have hK : 0 < K := by
    dsimp [K]
    positivity
  let c := (ν / 2) / K
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hcK : c * K = ν / 2 := div_mul_cancel₀ _ hK.ne'
  have hΛε : Λ * (2 * ε) = ν / 2 := by
    dsimp [ε]
    field_simp [hΛ.ne']
    ring
  let D := ν / 2 + Λ * (M + 1)
  let C := max G D
  refine ⟨c, C, hc, hG.trans_le (le_max_left G D), ?_⟩
  intro A hA Q a _
  have hP : IsPStructure p ν Λ A := hA.toIsPStructure
  have hμ : volume.restrict Q ≤ volume := Measure.restrict_le_self
  filter_upwards [ae_mono hμ hP.coercive, ae_mono hμ hP.growth,
    ae_mono hμ hP.strictMono] with z hco hg hm
  constructor
  · intro ξ
    let b := a z
    constructor
    · change ‖A z (b + ξ) - A z b‖ ≤ C * (‖ξ‖ ^ r + ‖b‖ ^ r)
      have hpow : ‖b + ξ‖ ^ r ≤ (2 : ℝ) ^ r * (‖ξ‖ ^ r + ‖b‖ ^ r) := by
        refine (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le b ξ) hr.le).trans ?_
        rw [add_comm ‖b‖ ‖ξ‖]
        exact evolution_rpow_sum_estimate r ‖ξ‖ ‖b‖ hr (norm_nonneg _) (norm_nonneg _)
      calc
        ‖A z (b + ξ) - A z b‖ ≤ ‖A z (b + ξ)‖ + ‖A z b‖ := norm_sub_le _ _
        _ ≤ Λ * ‖b + ξ‖ ^ r + Λ * ‖b‖ ^ r := add_le_add (hg _) (hg _)
        _ ≤ G * (‖ξ‖ ^ r + ‖b‖ ^ r) := by
          calc
            _ ≤ Λ * ((2 : ℝ) ^ r * (‖ξ‖ ^ r + ‖b‖ ^ r)) +
                Λ * (‖ξ‖ ^ r + ‖b‖ ^ r) :=
              add_le_add (mul_le_mul_of_nonneg_left hpow hΛ.le)
                (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hΛ.le)
            _ = _ := by
              dsimp [G]
              ring
        _ ≤ C * (‖ξ‖ ^ r + ‖b‖ ^ r) :=
          mul_le_mul_of_nonneg_right (le_max_left G D) (by positivity)
    · change c * ‖ξ‖ ^ p.val - C * ‖b‖ ^ p.val ≤ inner ℝ (A z (b + ξ) - A z b) ξ
      let v := b + ξ
      have hξ : v - b = ξ := add_sub_cancel_left b ξ
      have hnorm : ‖ξ‖ ≤ ‖v‖ + ‖b‖ := hξ ▸ norm_sub_le v b
      have hξp : ‖ξ‖ ^ p.val ≤ K * (‖v‖ ^ p.val + ‖b‖ ^ p.val) :=
        (Real.rpow_le_rpow (norm_nonneg _) hnorm p.pos.le).trans
          (evolution_rpow_sum_estimate p.val ‖v‖ ‖b‖ p.pos (norm_nonneg _) (norm_nonneg _))
      have herror₁ : inner ℝ (A z v) b ≤ Λ * ‖v‖ ^ r * ‖b‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hg v) (norm_nonneg _))
      have herror₂ : inner ℝ (A z b) ξ ≤ Λ * ‖b‖ ^ r * (‖v‖ + ‖b‖) :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul (hg b) hnorm (norm_nonneg _) (by positivity))
      have hrpow : ‖b‖ ^ r * ‖b‖ = ‖b‖ ^ p.val := by
        rw [← Real.rpow_add_one' (norm_nonneg b) (add_pos hr zero_lt_one).ne',
          show r + 1 = p.val from sub_add_cancel p.val 1]
      have herrors : inner ℝ (A z v) b + inner ℝ (A z b) ξ ≤
          (ν / 2) * ‖v‖ ^ p.val + Λ * (M + 1) * ‖b‖ ^ p.val := by
        have hmix : ‖v‖ ^ r * ‖b‖ + ‖v‖ * ‖b‖ ^ r ≤
            2 * ε * ‖v‖ ^ p.val + M * ‖b‖ ^ p.val :=
          shifted_mixed_powers p ε ‖v‖ ‖b‖ hε (norm_nonneg _) (norm_nonneg _)
        have hscaled := mul_le_mul_of_nonneg_left hmix hΛ.le
        conv at hscaled =>
          rhs
          rw [mul_add, ← mul_assoc, hΛε]
        calc
          _ ≤ Λ * ‖v‖ ^ r * ‖b‖ + Λ * ‖b‖ ^ r * (‖v‖ + ‖b‖) := add_le_add herror₁ herror₂
          _ = Λ * (‖v‖ ^ r * ‖b‖ + ‖v‖ * ‖b‖ ^ r) + Λ * ‖b‖ ^ p.val := by
            rw [mul_add, mul_assoc Λ (‖b‖ ^ r) ‖b‖, hrpow]
            ring
          _ ≤ _ := by linarith only [hscaled]
      have hmain : inner ℝ (A z v - A z b) ξ =
          inner ℝ (A z v) v - (inner ℝ (A z v) b + inner ℝ (A z b) ξ) := by
        rw [inner_sub_left, ← hξ, inner_sub_right, hξ]
        ring
      have hdiff := mul_le_mul_of_nonneg_left hξp hc.le
      rw [← mul_assoc, hcK, mul_add] at hdiff
      calc
        _ ≤ c * ‖ξ‖ ^ p.val - D * ‖b‖ ^ p.val :=
          sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_right G D) (by positivity)) _
        _ ≤ inner ℝ (A z v - A z b) ξ := by
          dsimp only [D]
          rw [hmain]
          linarith only [hdiff, herrors, hco v]
  · intro ξ η h
    have hshift := hm (a z + ξ) (a z + η) (by simpa only [ne_eq, add_right_inj] using h)
    simpa only [shiftedField, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] using hshift

/-- Expand the two-background flux error. -/
theorem shifted_flux_error_spec {n : ℕ} (A : StructureOperator n)
    (a c : Space n × ℝ → HilbertVec n) (z : Space n × ℝ) (ξ : HilbertVec n) :
    shiftedFluxError A a c z ξ = A z (a z + ξ) - A z (a z) - A z (c z + ξ) + A z (c z) := by
  rw [shiftedFluxError, shiftedField, shiftedField]
  abel

/-- The coefficient of the three input powers in the two groupings of the flux error. -/
private def shiftedFluxPowerConstant (p : Exponent) : ℝ :=
  ((2 : ℝ) ^ p.dual.val) ^ (2 : ℕ) * ((2 : ℝ) ^ p.val) ^ (3 : ℕ)

/-- Apply (10.3) to two flux differences with a common bound for their input sizes
and a common bound for their gradient differences. -/
private theorem flux_difference_pair_power_le {n : ℕ} (p : Exponent)
    (F : HilbertVec n → HilbertVec n) (ε M : ℝ) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hF : ∀ x y, ‖F x - F y‖ ≤
      ε * (‖x‖ + ‖y‖) ^ (p.val - 1) + M * ‖x - y‖ ^ (p.val - 1))
    (u v w x₁ y₁ x₂ y₂ : HilbertVec n) (d : ℝ)
    (hs₁ : ‖x₁‖ + ‖y₁‖ ≤ 2 * (‖u‖ + ‖v‖ + ‖w‖))
    (hs₂ : ‖x₂‖ + ‖y₂‖ ≤ 2 * (‖u‖ + ‖v‖ + ‖w‖))
    (hd₁ : ‖x₁ - y₁‖ ≤ d) (hd₂ : ‖x₂ - y₂‖ ≤ d) :
    ‖(F x₁ - F y₁) - (F x₂ - F y₂)‖ ^ p.dual.val ≤
      shiftedFluxPowerConstant p * ε ^ p.dual.val * (‖u‖ ^ p.val + ‖v‖ ^ p.val + ‖w‖ ^ p.val) +
        ((2 : ℝ) ^ p.dual.val) ^ (2 : ℕ) * M ^ p.dual.val * d ^ p.val := by
  let X := 2 * (‖u‖ + ‖v‖ + ‖w‖)
  let r := p.val - 1
  let q := p.dual.val
  let K := (2 : ℝ) ^ q
  let L := (2 : ℝ) ^ p.val
  have hr : 0 < r := sub_pos.mpr p.one_lt
  have hq : 0 < q := p.dual.pos
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hd : 0 ≤ d := (norm_nonneg _).trans hd₁
  have hrq : r * q = p.val := p.sub_one_mul_conjugate
  have hdiff (x y : HilbertVec n) (hs : ‖x‖ + ‖y‖ ≤ X) (hd' : ‖x - y‖ ≤ d) :
      ‖F x - F y‖ ≤ ε * X ^ r + M * d ^ r :=
    (hF x y).trans
      (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hs hr.le) hε)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hd' hr.le) hM))
  have hnorm : ‖(F x₁ - F y₁) - (F x₂ - F y₂)‖ ≤ 2 * (ε * X ^ r + M * d ^ r) := by
    simpa only [two_mul] using
      (norm_sub_le (F x₁ - F y₁) (F x₂ - F y₂)).trans
        (add_le_add (hdiff x₁ y₁ hs₁ hd₁) (hdiff x₂ y₂ hs₂ hd₂))
  have hXpow : X ^ p.val ≤ L ^ (3 : ℕ) * (‖u‖ ^ p.val + ‖v‖ ^ p.val + ‖w‖ ^ p.val) := by
    have hL : 1 ≤ L := Real.one_le_rpow (by norm_num) p.pos.le
    have hab := evolution_rpow_sum_estimate p.val ‖u‖ ‖v‖ p.pos (norm_nonneg _) (norm_nonneg _)
    have habc := evolution_rpow_sum_estimate p.val (‖u‖ + ‖v‖) ‖w‖ p.pos
      (by positivity) (norm_nonneg _)
    change (2 * (‖u‖ + ‖v‖ + ‖w‖)) ^ p.val ≤ _
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    change L * (‖u‖ + ‖v‖ + ‖w‖) ^ p.val ≤ _
    calc
      _ ≤ L * (L * ((‖u‖ + ‖v‖) ^ p.val + ‖w‖ ^ p.val)) :=
        mul_le_mul_of_nonneg_left habc (by positivity)
      _ ≤ L * (L * (L * (‖u‖ ^ p.val + ‖v‖ ^ p.val) + L * ‖w‖ ^ p.val)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add hab (le_mul_of_one_le_left (by positivity) hL)) (by positivity)) (by positivity)
      _ = _ := by ring
  change ‖(F x₁ - F y₁) - (F x₂ - F y₂)‖ ^ q ≤
    K ^ (2 : ℕ) * L ^ (3 : ℕ) * ε ^ q * (‖u‖ ^ p.val + ‖v‖ ^ p.val + ‖w‖ ^ p.val) +
      K ^ (2 : ℕ) * M ^ q * d ^ p.val
  calc
    _ ≤ (2 * (ε * X ^ r + M * d ^ r)) ^ q :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm hq.le
    _ ≤ K * (K * ((ε * X ^ r) ^ q + (M * d ^ r) ^ q)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_left
        (evolution_rpow_sum_estimate q _ _ hq (by positivity) (by positivity)) (by positivity)
    _ = K ^ (2 : ℕ) * ε ^ q * X ^ p.val + K ^ (2 : ℕ) * M ^ q * d ^ p.val := by
      rw [Real.mul_rpow hε (by positivity), Real.mul_rpow hM (by positivity),
        ← Real.rpow_mul hX, ← Real.rpow_mul hd, hrq]
      ring
    _ ≤ (K ^ (2 : ℕ) * ε ^ q) * (L ^ (3 : ℕ) * (‖u‖ ^ p.val + ‖v‖ ^ p.val + ‖w‖ ^ p.val)) +
        K ^ (2 : ℕ) * M ^ q * d ^ p.val :=
      add_le_add (mul_le_mul_of_nonneg_left hXpow (by positivity)) le_rfl
    _ = _ := by ring

/-- Apply the background and increment groupings to obtain the two bounds from (10.3). -/
private theorem shifted_flux_error_power_bounds {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [hA : IsResolutivityStructure p ν Λ A]
    {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume) (ε : ℝ) (hε : 0 < ε) :
    ∃ Cε : ℝ, 0 ≤ Cε ∧ ∀ᵐ z ∂μ, ∀ (u v w : Space n × ℝ → HilbertVec n),
      let R := shiftedFluxPowerConstant p * ε ^ p.dual.val *
        (‖u z‖ ^ p.val + ‖v z‖ ^ p.val + ‖w z‖ ^ p.val)
      ‖shiftedFluxError A u v z (w z)‖ ^ p.dual.val ≤ R + Cε * ‖u z - v z‖ ^ p.val ∧
        ‖shiftedFluxError A u v z (w z)‖ ^ p.dual.val ≤ R + Cε * ‖w z‖ ^ p.val := by
  obtain ⟨M, hM⟩ := hA.uniformContinuous ε hε
  refine ⟨((2 : ℝ) ^ p.dual.val) ^ (2 : ℕ) * (max M 0) ^ p.dual.val, by positivity, ?_⟩
  filter_upwards [ae_mono hμ hM] with z hz
  intro u v w
  dsimp only
  have hF (x y : HilbertVec n) : ‖A z x - A z y‖ ≤
      ε * (‖x‖ + ‖y‖) ^ (p.val - 1) + max M 0 * ‖x - y‖ ^ (p.val - 1) :=
    (hz x y).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity)))
  have h := flux_difference_pair_power_le p (A z) ε (max M 0) hε.le (le_max_right M 0) hF
    (u z) (v z) (w z)
  constructor
  · have hgroup := Internal.background_grouping A z (v z) (u z) (w z)
    change ‖(A z (u z + w z) - A z (u z)) - (A z (v z + w z) - A z (v z))‖ ^ p.dual.val ≤ _
    rw [hgroup]
    apply h (u z + w z) (v z + w z) (u z) (v z) ‖u z - v z‖
    · have h₁ := norm_add_le (u z) (w z)
      have h₂ := norm_add_le (v z) (w z)
      linarith only [h₁, h₂, norm_nonneg (u z), norm_nonneg (v z)]
    · linarith only [norm_nonneg (u z), norm_nonneg (v z), norm_nonneg (w z)]
    · rw [add_sub_add_right_eq_sub]
    · exact le_rfl
  · rw [Internal.increment_grouping A v u w z]
    apply h (u z + w z) (u z) (v z + w z) (v z) ‖w z‖
    · linarith only [norm_add_le (u z) (w z), norm_nonneg (v z), norm_nonneg (w z)]
    · linarith only [norm_add_le (v z) (w z), norm_nonneg (u z), norm_nonneg (w z)]
    · rw [add_sub_cancel_left]
    · rw [add_sub_cancel_left]

/-- Each shifted flux error has dual-exponent integrability by the structural flux bound. -/
private theorem memLp_shifted_flux_error {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume)
    {u v w : Space n × ℝ → HilbertVec n}
    (hu : MemLp u p.q μ) (hv : MemLp v p.q μ) (hw : MemLp w p.q μ) :
    MemLp (fun z => shiftedFluxError A u v z (w z)) p.dual.q μ := by
  have hflux {x : Space n × ℝ → HilbertVec n} (hx : MemLp x p.q μ) :
      MemLp (fun z => A z (x z)) p.dual.q μ := memLp_flux p (ν := ν) (Λ := Λ) A hμ hx
  simp only [shifted_flux_error_spec]
  exact (((hflux (hu.add hw)).sub (hflux hu)).sub (hflux (hv.add hw))).add (hflux hv)

/-- The power of the flux error is integrable by the dual-exponent flux bound. -/
private theorem integrable_shifted_flux_error_power {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume)
    {u v w : Space n × ℝ → HilbertVec n}
    (hu : MemLp u p.q μ) (hv : MemLp v p.q μ) (hw : MemLp w p.q μ) :
    Integrable (fun z => ‖shiftedFluxError A u v z (w z)‖ ^ p.dual.val) μ := by
  have hE := memLp_shifted_flux_error p (ν := ν) (Λ := Λ) A hμ hu hv hw
  simpa only [Exponent.q_toReal] using
    hE.integrable_norm_rpow p.dual.q_ne_zero p.dual.q_lt_top.ne

/-- On a restricted measure the integral of a gradient power is controlled by its full norm. -/
private theorem integral_norm_power_restrict_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (p : Exponent) {μ : Measure α} {x : α → E}
    (hx : MemLp x p.q μ) (S : Set α) :
    (∫ z in S, ‖x z‖ ^ p.val ∂μ) ≤ lpNorm x p.q μ ^ p.val := by
  have hxint : Integrable (fun z => ‖x z‖ ^ p.val) μ := by
    simpa only [Exponent.q_toReal] using hx.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  calc
    _ ≤ ∫ z, ‖x z‖ ^ p.val ∂μ :=
      integral_mono_measure Measure.restrict_le_self
        (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _) hxint
    _ = _ := by
      rw [lpNorm_eq_integral_norm_rpow_toReal p.q_ne_zero p.q_lt_top.ne hx.aestronglyMeasurable, p.q_toReal,
        ← Real.rpow_mul (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
        inv_mul_cancel₀ p.pos.ne', Real.rpow_one]

/-- At exponent one the extended norm of a nonnegative integrable function is its integral. -/
private theorem eLpNorm_one_eq_ofReal_integral_of_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : Integrable f μ) (hf₀ : ∀ z, 0 ≤ f z) :
    eLpNorm f 1 μ = ENNReal.ofReal (∫ z, f z ∂μ) := by
  rw [← ofReal_lpNorm (memLp_one_iff_integrable.mpr hf), lpNorm_one_eq_integral_norm hf.1]
  simp only [Real.norm_eq_abs, abs_of_nonneg (hf₀ _)]

/-- Choose the power error tolerance first, then use absolute continuity for the fixed term. -/
private theorem unifIntegrable_of_integral_power_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : ℕ → α → ℝ} {g : α → ℝ} {K q : ℝ}
    (hf : ∀ i, Integrable (f i) μ) (hf₀ : ∀ i z, 0 ≤ f i z)
    (hg : Integrable g μ) (hg₀ : ∀ z, 0 ≤ g z) (hK : 0 ≤ K) (hq : 0 < q)
    (hbound : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧ ∀ S : Set α, ∀ i,
      (∫ z in S, f i z ∂μ) ≤ K * ε ^ q + D * ∫ z in S, g z ∂μ) :
    UnifIntegrable f 1 μ := by
  apply unifIntegrable_iff'.2
  intro ε₀ hε₀
  by_cases hεtop : ε₀ = ⊤
  · exact ⟨1, zero_lt_one, fun _ _ _ _ => hεtop ▸ le_top⟩
  let η := ε₀.toReal
  have hη : 0 < η := ENNReal.toReal_pos hε₀.ne' hεtop
  have hbase : 0 < η / (2 * (K + 1)) := by positivity
  let ε := (η / (2 * (K + 1))) ^ q⁻¹
  have hε : 0 < ε := Real.rpow_pos_of_pos hbase _
  have hsmall : K * ε ^ q ≤ η / 2 := by
    dsimp only [ε]
    rw [← Real.rpow_mul hbase.le, inv_mul_cancel₀ hq.ne', Real.rpow_one]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 2 * (K + 1))]
    nlinarith only [hη]
  obtain ⟨D, hD, hDint⟩ := hbound ε hε
  have hDg : Integrable (fun z => D * g z) μ := hg.const_mul _
  obtain ⟨δ, hδ, hrest⟩ := (memLp_one_iff_integrable.mpr hDg).eLpNorm_indicator_le
    (le_refl 1) (by simp) (ENNReal.ofReal_pos.mpr (half_pos hη))
  refine ⟨δ, hδ, fun i S hS hμS => ?_⟩
  have hfixed := hrest S hS.nullMeasurableSet hμS
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet,
    eLpNorm_one_eq_ofReal_integral_of_nonneg hDg.restrict (fun z => mul_nonneg hD (hg₀ z)),
    integral_const_mul] at hfixed
  have hfixed' : D * (∫ z in S, g z ∂μ) ≤ η / 2 :=
    (ENNReal.ofReal_le_ofReal_iff ((half_pos hη).le)).mp hfixed
  rw [eLpNorm_one_eq_ofReal_integral_of_nonneg (hf i).restrict (hf₀ i),
    ← ENNReal.ofReal_toReal hεtop]
  apply ENNReal.ofReal_le_ofReal
  exact (hDint S i).trans (by linarith only [hsmall, hfixed'])

/-- Integrate the pointwise power bound and obtain uniform integrability on the same measure. -/
private theorem shifted_flux_power_estimates {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (p : Exponent) {μ : Measure α} (f : ℕ → α → ℝ) (g : α → ℝ)
    (u v w : ℕ → α → E) (B₀ : ℝ)
    (hf : ∀ i, Integrable (f i) μ) (hf₀ : ∀ i z, 0 ≤ f i z)
    (hg : Integrable g μ) (hg₀ : ∀ z, 0 ≤ g z)
    (hu : ∀ i, MemLp (u i) p.q μ ∧ lpNorm (u i) p.q μ ^ p.val ≤ B₀)
    (hv : ∀ i, MemLp (v i) p.q μ ∧ lpNorm (v i) p.q μ ^ p.val ≤ B₀)
    (hw : ∀ i, MemLp (w i) p.q μ ∧ lpNorm (w i) p.q μ ^ p.val ≤ B₀)
    (hpoint : ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧ ∀ i, ∀ᵐ z ∂μ,
      f i z ≤ shiftedFluxPowerConstant p * ε ^ p.dual.val *
        (‖u i z‖ ^ p.val + ‖v i z‖ ^ p.val + ‖w i z‖ ^ p.val) + D * g z) :
    (∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧ ∀ (S : Set α) i,
      (∫ z in S, f i z ∂μ) ≤
        (3 * shiftedFluxPowerConstant p) * B₀ * ε ^ p.dual.val + D * ∫ z in S, g z ∂μ) ∧
      UnifIntegrable f 1 μ := by
  have hbound (ε : ℝ) (hε : 0 < ε) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (S : Set α) i,
      (∫ z in S, f i z ∂μ) ≤
        (3 * shiftedFluxPowerConstant p) * B₀ * ε ^ p.dual.val + D * ∫ z in S, g z ∂μ := by
    obtain ⟨D, hD, hDpt⟩ := hpoint ε hε
    refine ⟨D, hD, fun S i => ?_⟩
    let K := shiftedFluxPowerConstant p * ε ^ p.dual.val
    have hK : 0 ≤ K := by dsimp [K, shiftedFluxPowerConstant]; positivity
    have hpint {x : α → E} (hx : MemLp x p.q μ) :
        Integrable (fun z => ‖x z‖ ^ p.val) (μ.restrict S) := by
      simpa only [Exponent.q_toReal] using
        (hx.restrict S).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    have hui := hpint (hu i).1
    have hvi := hpint (hv i).1
    have hwi := hpint (hw i).1
    have huv : Integrable (fun z => ‖u i z‖ ^ p.val + ‖v i z‖ ^ p.val) (μ.restrict S) :=
      hui.add hvi
    have huvw : Integrable (fun z => ‖u i z‖ ^ p.val + ‖v i z‖ ^ p.val + ‖w i z‖ ^ p.val)
        (μ.restrict S) := huv.add hwi
    have hgi := hg.restrict (s := S)
    calc
      _ ≤ ∫ z in S, (K * (‖u i z‖ ^ p.val + ‖v i z‖ ^ p.val + ‖w i z‖ ^ p.val) + D * g z) ∂μ :=
        integral_mono_ae (hf i).restrict ((((hui.add hvi).add hwi).const_mul K).add
          (hgi.const_mul D)) (ae_mono Measure.restrict_le_self (hDpt i))
      _ = K * ((∫ z in S, ‖u i z‖ ^ p.val ∂μ) + (∫ z in S, ‖v i z‖ ^ p.val ∂μ) +
          (∫ z in S, ‖w i z‖ ^ p.val ∂μ)) + D * ∫ z in S, g z ∂μ := by
        rw [integral_add (huvw.const_mul K) (hgi.const_mul D),
          integral_const_mul, integral_const_mul, integral_add huv hwi, integral_add hui hvi]
      _ ≤ K * (B₀ + B₀ + B₀) + D * ∫ z in S, g z ∂μ := by
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          ((integral_norm_power_restrict_le p (hu i).1 S).trans (hu i).2)
          ((integral_norm_power_restrict_le p (hv i).1 S).trans (hv i).2))
          ((integral_norm_power_restrict_le p (hw i).1 S).trans (hw i).2)) hK) le_rfl
      _ = _ := by dsimp only [K]; ring
  have hB : 0 ≤ B₀ := (Real.rpow_nonneg lpNorm_nonneg _).trans (hu 0).2
  have hC : 0 ≤ 3 * shiftedFluxPowerConstant p * B₀ := by
    dsimp [shiftedFluxPowerConstant]
    positivity
  exact ⟨hbound, unifIntegrable_of_integral_power_bound hf hf₀ hg hg₀ hC p.dual.pos hbound⟩

set_option linter.unusedVariables false in
/-- Uniform integrability in the increment index at a fixed background index. -/
theorem shifted_flux_error_first_uniform_integrability
    {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
        (D₀ : Set (Space n)) (b T : ℝ)
        (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
        (aj : ℕ → Space n × ℝ → HilbertVec n) (a : Space n × ℝ → HilbertVec n)
        (Xi : ℕ → Space n × ℝ → HilbertVec n) (ξ : Space n × ℝ → HilbertVec n) (B₀ : ℝ)
        (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
        (hξ : MemLp ξ p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
        (haj : ∀ j, MemLp (aj j) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
          lpNorm (aj j) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^ p.val ≤ B₀)
        (hXi : ∀ m, MemLp (Xi m) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
          lpNorm (Xi m) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^ p.val ≤ B₀)
        (haB : lpNorm a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^ p.val ≤ B₀)
        (hξB : lpNorm ξ p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^ p.val ≤ B₀)
        (hae : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
          Tendsto (fun j => aj j z) atTop (𝓝 (a z)))
        (hXe : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
          Tendsto (fun j => Xi j z) atTop (𝓝 (ξ z))) (j : ℕ),
        (∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 ≤ Cε ∧
          ∀ S : Set (Space n × ℝ), MeasurableSet S →
            S ⊆ (spaceTimeCylinder D₀ b (b + T)) → ∀ m,
              (∫ z in S, (fun z => ‖shiftedFluxError A (aj j) a z ((Xi m) z)‖ ^ p.dual.val) z) ≤
                C * B₀ * ε ^ p.dual.val + Cε * ∫ z in S, ‖aj j z - a z‖ ^ p.val) ∧
        UnifIntegrable (fun m => fun z => ‖shiftedFluxError A (aj j) a z ((Xi m) z)‖ ^ p.dual.val)
          1 (volume.restrict (spaceTimeCylinder D₀ b (b + T))) := by
  refine ⟨3 * shiftedFluxPowerConstant p, by dsimp [shiftedFluxPowerConstant]; positivity, ?_⟩
  intro A _ D₀ b T _ _ aj a Xi _ B₀ ha _ haj hXi haB _ _ _ j
  let Q := spaceTimeCylinder D₀ b (b + T)
  let μ : Measure (Space n × ℝ) := volume.restrict Q
  let f := fun m z => ‖shiftedFluxError A (aj j) a z (Xi m z)‖ ^ p.dual.val
  let g := fun z => ‖aj j z - a z‖ ^ p.val
  have hf (m : ℕ) : Integrable (f m) μ :=
    integrable_shifted_flux_error_power p (ν := ν) (Λ := Λ) A
      Measure.restrict_le_self (haj j).1 ha (hXi m).1
  have hg : Integrable g μ := by
    simpa only [g, Exponent.q_toReal, Pi.sub_apply] using
      ((haj j).1.sub ha).integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  obtain ⟨hbound, hui⟩ := shifted_flux_power_estimates p f g (fun _ => aj j) (fun _ => a) Xi B₀
    hf (fun _ _ => by dsimp [f]; positivity) hg (fun _ => by dsimp [g]; positivity)
    (fun _ => haj j) (fun _ => ⟨ha, haB⟩) hXi (by
      intro ε hε
      obtain ⟨D, hD, hpt⟩ := shifted_flux_error_power_bounds p (ν := ν) (Λ := Λ) A
        (show μ ≤ volume from Measure.restrict_le_self) ε hε
      exact ⟨D, hD, fun m => hpt.mono fun z hz => (hz (aj j) a (Xi m)).1⟩)
  refine ⟨?_, hui⟩
  intro ε hε
  obtain ⟨D, hD, hS⟩ := hbound ε hε
  refine ⟨D, hD, fun S _ hSQ m => ?_⟩
  have hm := hS S m
  have hμS : μ.restrict S = volume.restrict S := Measure.restrict_restrict_of_subset hSQ
  rw [hμS] at hm
  exact hm

set_option linter.unusedVariables false in
/-- Uniform integrability in the background index at a fixed increment. -/
theorem shifted_flux_error_second_uniform_integrability
    {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
        (D₀ : Set (Space n)) (b T : ℝ)
        (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
        (aj : ℕ → Space n × ℝ → HilbertVec n) (a ξ : Space n × ℝ → HilbertVec n) (B₀ : ℝ)
        (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
        (hξ : MemLp ξ p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
        (haj : ∀ j, MemLp (aj j) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
          lpNorm (aj j) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^ p.val ≤ B₀)
        (haB : lpNorm a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^ p.val ≤ B₀)
        (hξB : lpNorm ξ p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^ p.val ≤ B₀)
        (hae : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
          Tendsto (fun j => aj j z) atTop (𝓝 (a z))),
        (∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 ≤ Cε ∧
          ∀ S : Set (Space n × ℝ), MeasurableSet S →
            S ⊆ (spaceTimeCylinder D₀ b (b + T)) → ∀ j,
              (∫ z in S, (fun z => ‖shiftedFluxError A (aj j) a z (ξ z)‖ ^ p.dual.val) z) ≤
                C * B₀ * ε ^ p.dual.val + Cε * ∫ z in S, ‖ξ z‖ ^ p.val) ∧
        UnifIntegrable (fun j => fun z => ‖shiftedFluxError A (aj j) a z (ξ z)‖ ^ p.dual.val)
          1 (volume.restrict (spaceTimeCylinder D₀ b (b + T))) := by
  refine ⟨3 * shiftedFluxPowerConstant p, by dsimp [shiftedFluxPowerConstant]; positivity, ?_⟩
  intro A _ D₀ b T _ _ aj a ξ B₀ ha hξ haj haB hξB _
  let Q := spaceTimeCylinder D₀ b (b + T)
  let μ : Measure (Space n × ℝ) := volume.restrict Q
  let f := fun j z => ‖shiftedFluxError A (aj j) a z (ξ z)‖ ^ p.dual.val
  let g := fun z => ‖ξ z‖ ^ p.val
  have hf (j : ℕ) : Integrable (f j) μ :=
    integrable_shifted_flux_error_power p (ν := ν) (Λ := Λ) A
      Measure.restrict_le_self (haj j).1 ha hξ
  have hg : Integrable g μ := by
    simpa only [Exponent.q_toReal] using hξ.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  obtain ⟨hbound, hui⟩ := shifted_flux_power_estimates p f g aj (fun _ => a) (fun _ => ξ) B₀
    hf (fun _ _ => by dsimp [f]; positivity) hg (fun _ => by dsimp [g]; positivity)
    haj (fun _ => ⟨ha, haB⟩) (fun _ => ⟨hξ, hξB⟩) (by
      intro ε hε
      obtain ⟨D, hD, hpt⟩ := shifted_flux_error_power_bounds p (ν := ν) (Λ := Λ) A
        (show μ ≤ volume from Measure.restrict_le_self) ε hε
      exact ⟨D, hD, fun j => hpt.mono fun z hz => (hz (aj j) a ξ).2⟩)
  refine ⟨?_, hui⟩
  intro ε hε
  obtain ⟨D, hD, hS⟩ := hbound ε hε
  refine ⟨D, hD, fun S _ hSQ j => ?_⟩
  have hj := hS S j
  have hμS : μ.restrict S = volume.restrict S := Measure.restrict_restrict_of_subset hSQ
  rw [hμS] at hj
  exact hj

/-- Convert uniform integrability of the norm powers and a whole-domain integral bound
to the uniform integrability hypothesis of the finite-measure Vitali theorem. -/
private theorem uniform_integrable_of_norm_power {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (r : Exponent) {μ : Measure α} {f : ℕ → α → E}
    (hf : ∀ i, MemLp (f i) r.q μ)
    (hui : UnifIntegrable (fun i z => ‖f i z‖ ^ r.val) 1 μ)
    {C : ℝ} (hC : ∀ i, (∫ z, ‖f i z‖ ^ r.val ∂μ) ≤ C) :
    UniformIntegrable f r.q μ := by
  have hpower (i : ℕ) (ρ : Measure α) (hρ : ρ ≤ μ) :
      eLpNorm (fun z => ‖f i z‖ ^ r.val) 1 ρ = eLpNorm (f i) r.q ρ ^ r.val := by
    rw [eLpNorm_norm_rpow (f i) ((hf i).mono_measure hρ).aestronglyMeasurable r.pos, one_mul, Exponent.q]
  refine ⟨unifIntegrable_iff'.2 ?_, ?_⟩
  · intro ε hε
    by_cases hεtop : ε = ⊤
    · exact ⟨1, zero_lt_one, fun _ _ _ _ => hεtop ▸ le_top⟩
    obtain ⟨δ, hδ, hS⟩ := unifIntegrable_iff'.1 hui (ε ^ r.val)
      (ENNReal.rpow_pos hε hεtop)
    refine ⟨δ, hδ, fun i S hSm hμS => ?_⟩
    have h := hS i S hSm hμS
    rw [hpower i _ Measure.restrict_le_self] at h
    exact (ENNReal.rpow_le_rpow_iff r.pos).mp h
  · let K := ENNReal.ofReal C ^ r.val⁻¹
    have hK : K ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr r.pos.le) ENNReal.ofReal_ne_top
    refine (iSup_le fun i => ?_).trans_lt hK.lt_top
    apply (ENNReal.le_rpow_inv_iff r.pos).mpr
    have hi : Integrable (fun z => ‖f i z‖ ^ r.val) μ := by
      simpa only [Exponent.q_toReal] using (hf i).integrable_norm_rpow r.q_ne_zero r.q_lt_top.ne
    rw [← hpower i _ le_rfl, eLpNorm_one_eq_ofReal_integral_of_nonneg hi
      (fun z => Real.rpow_nonneg (norm_nonneg _) _)]
    exact ENNReal.ofReal_le_ofReal (hC i)

/-- Successive strong dual-exponent limits of the shifted flux error on the physical cylinder
(forthcoming revision of arXiv:2610.26466, `eq:resol-coefficient-two-limits`). -/
theorem shifted_flux_error_successive_limits {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D₀ : Set (Space n)) (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
    (aj : ℕ → Space n × ℝ → HilbertVec n) (a : Space n × ℝ → HilbertVec n)
    (Xi : ℕ → Space n × ℝ → HilbertVec n) (ξ : Space n × ℝ → HilbertVec n) (B₀ : ℝ)
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hξ : MemLp ξ p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (haj : ∀ j, MemLp (aj j) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      lpNorm (aj j) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^ p.val ≤ B₀)
    (hXi : ∀ m, MemLp (Xi m) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
      lpNorm (Xi m) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^ p.val ≤ B₀)
    (haB : lpNorm a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^ p.val ≤ B₀)
    (hξB : lpNorm ξ p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^ p.val ≤ B₀)
    (hae : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
      Tendsto (fun j => aj j z) atTop (𝓝 (a z)))
    (hXe : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
      Tendsto (fun m => Xi m z) atTop (𝓝 (ξ z))) :
    let μ := (volume.restrict (spaceTimeCylinder D₀ b (b + T)));
    let E := fun (j : ℕ) (η : Space n × ℝ → HilbertVec n) z => shiftedFluxError A (aj j) a z (η z);
    (∀ j, (∀ m, MemLp (E j (Xi m)) p.dual.q μ) ∧ MemLp (E j ξ) p.dual.q μ ∧
      Tendsto (fun m => eLpNorm (E j (Xi m) - E j ξ) p.dual.q μ) atTop (𝓝 0)) ∧
      Tendsto (fun j => eLpNorm (E j ξ) p.dual.q μ) atTop (𝓝 0) := by
  intro μ E
  let Q := spaceTimeCylinder D₀ b (b + T)
  have ⟨hQ, hQfinite⟩ : MeasurableSet Q ∧ IsFiniteMeasure (volume.restrict Q) := by
    obtain ⟨r, _, hr⟩ := hD₀
    have hopen : IsOpen D₀ := hr ▸ Analysis.isOpen_euclideanBall r
    have hbounded : Bornology.IsBounded D₀ := hr ▸ Analysis.isBounded_euclideanBall r
    exact ⟨(hopen.prod isOpen_Ioo).measurableSet,
      isFiniteMeasure_restrict.mpr (hbounded.prod (Metric.isBounded_Ioo b (b + T))).measure_lt_top.ne⟩
  have hμ : μ ≤ volume := Measure.restrict_le_self
  have hE (j : ℕ) {η : Space n × ℝ → HilbertVec n} (hη : MemLp η p.q μ) :
      MemLp (E j η) p.dual.q μ :=
    memLp_shifted_flux_error p (ν := ν) (Λ := Λ) A hμ (haj j).1 ha hη
  obtain ⟨C₁, _, hFirst⟩ := shifted_flux_error_first_uniform_integrability hn p ν Λ
  obtain ⟨C₂, _, hSecond⟩ := shifted_flux_error_second_uniform_integrability hn p ν Λ
  have huiFirst (j : ℕ) : UniformIntegrable (fun m => E j (Xi m)) p.dual.q μ := by
    obtain ⟨hbound, hui⟩ := hFirst A D₀ b T hD₀ hT aj a Xi ξ B₀ ha hξ haj hXi haB hξB hae hXe j
    obtain ⟨D, _, hD⟩ := hbound 1 zero_lt_one
    exact uniform_integrable_of_norm_power p.dual (fun m => hE j (hXi m).1) hui
      (C := C₁ * B₀ * (1 : ℝ) ^ p.dual.val + D * ∫ z in Q, ‖aj j z - a z‖ ^ p.val)
      (hD Q hQ Set.Subset.rfl)
  have huiSecond : UniformIntegrable (fun j => E j ξ) p.dual.q μ := by
    obtain ⟨hbound, hui⟩ := hSecond A D₀ b T hD₀ hT aj a ξ B₀ ha hξ haj haB hξB hae
    obtain ⟨D, _, hD⟩ := hbound 1 zero_lt_one
    exact uniform_integrable_of_norm_power p.dual (fun j => hE j hξ) hui
      (C := C₂ * B₀ * (1 : ℝ) ^ p.dual.val + D * ∫ z in Q, ‖ξ z‖ ^ p.val)
      (hD Q hQ Set.Subset.rfl)
  have hcont : ∀ᵐ z ∂μ, Continuous (A z) :=
    ae_mono hμ (IsPStructure.continuous (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))
  have haeFirst (j : ℕ) : ∀ᵐ z ∂μ,
      Tendsto (fun m => E j (Xi m) z) atTop (𝓝 (E j ξ z)) := by
    filter_upwards [hcont, hXe] with z hc hz
    have h (v : HilbertVec n) :
        Tendsto (fun m => A z (v + Xi m z) - A z v) atTop (𝓝 (A z (v + ξ z) - A z v)) := by
      have hflux : Tendsto (fun m => A z (v + Xi m z)) atTop (𝓝 (A z (v + ξ z))) :=
        (hc.tendsto _).comp (tendsto_const_nhds.add hz)
      exact hflux.sub tendsto_const_nhds
    simpa only [E, Internal.increment_grouping] using (h (aj j z)).sub (h (a z))
  have haeSecond : ∀ᵐ z ∂μ, Tendsto (fun j => E j ξ z) atTop (𝓝 0) := by
    filter_upwards [hcont, hae] with z hc hz
    have hshift : Tendsto (fun j => A z (aj j z + ξ z)) atTop (𝓝 (A z (a z + ξ z))) :=
      (hc.tendsto _).comp (hz.add tendsto_const_nhds)
    have hbase : Tendsto (fun j => A z (aj j z)) atTop (𝓝 (A z (a z))) :=
      (hc.tendsto _).comp hz
    simpa only [E, Internal.increment_grouping, sub_self] using
      (hshift.sub hbase).sub (tendsto_const_nhds (x := A z (a z + ξ z) - A z (a z)))
  obtain ⟨hlimFirst, hlimSecond⟩ :=
    Internal.successive_shifted_flux_limits p A Q a aj ξ Xi
      (fun j => ⟨huiFirst j, haeFirst j⟩) ⟨huiSecond, haeSecond⟩
  exact ⟨fun j => ⟨fun m => hE j (hXi m).1, hE j hξ, hlimFirst j⟩, hlimSecond⟩

open Set
open scoped ENNReal
open FunctionSpaces (ValueLp spatialMeasure)
open FunctionSpaces.Evolution
open FunctionSpaces.Internal (sourceMixedInclusion)
open FunctionSpaces.Internal.Evolution (closedTime_path_eq_of_ae_eq integral_timeSliceMeasure_comp)
open Existence.Internal.Resolutivity.Dirichlet (HasDD2GraphDerivative dd2_graphDerivative_sub)
open Equation.LocalEnergy.Weak (cylinderMeasure)
open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff ae_spatial_sections)
open Analysis.Internal (integrable_dual_inner)

private theorem correction_cylinder_measure {n : ℕ} (D : Set (Space n)) (b c : ℝ) :
    cylinderMeasure D b c = volume.restrict (spaceTimeCylinder D b c) := by
  rw [cylinderMeasure, Measure.prod_restrict]
  rfl

private theorem correction_path_energy {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (P : HPath D b c)
    (S : Time b c → MixedGraph p hD) (e : Time b c → StrongDual ℝ (MixedGraph p hD))
    (hS : MemLp S p.q (timeMeasure b c)) (he : MemLp e p.dual.q (timeMeasure b c))
    (hP : ∀ᵐ τ ∂timeMeasure b c, sourceMixedInclusion p hD (S τ) = P.interior τ)
    (hder : HasDD2GraphDerivative p hD P e) (t : ClosedTime b c) :
    (‖P t‖ ^ (2 : ℕ) - ‖P (initialTime hbc)‖ ^ (2 : ℕ)) / 2 =
      ∫ τ, e τ (S τ) ∂timeSliceMeasure (initialTime hbc) t := by
  have hweak (v : MixedGraph p hD) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo b c) :
      (∫ τ, e τ v * φ τ.val ∂timeMeasure b c) =
        -(∫ τ, inner ℝ (sourceMixedInclusion p hD (S τ)) (sourceMixedInclusion p hD v) *
          deriv φ τ.val ∂timeMeasure b c) := by
    have hr := hder.test v φ hφ hc hs
    have heq : (∫ τ, inner ℝ (sourceMixedInclusion p hD (S τ)) (sourceMixedInclusion p hD v) *
          deriv φ τ.val ∂timeMeasure b c) =
        ∫ τ, inner ℝ (P.interior τ) (sourceMixedInclusion p hD v) *
          deriv φ τ.val ∂timeMeasure b c := by
      exact integral_congr_ae (hP.mono fun τ hτ => by dsimp only; rw [hτ])
    calc
      _ = -(-(∫ τ, e τ v * φ τ.val ∂timeMeasure b c)) := (neg_neg _).symm
      _ = _ := congrArg Neg.neg (hr.symm.trans heq.symm)
  obtain ⟨U, hU, _⟩ :=
    FunctionSpaces.Internal.Resolutivity.Dirichlet.sourceA3_bounded_open_parent
      hn p D hD hDb hbc hS he hweak
  have heq : U = P := closedTime_path_eq_of_ae_eq hbc U P (hU.1.symm.trans hP)
  have h := hU.2.2 (initialTime hbc) t t.property.1
  rw [heq] at h
  calc
    _ = (1 / 2 : ℝ) * ‖P t‖ ^ 2 - (1 / 2 : ℝ) * ‖P (initialTime hbc)‖ ^ 2 := by ring
    _ = _ := h

private theorem correction_slice_integral {n : ℕ} {D : Set (Space n)} {b c : ℝ}
    (hbc : b < c) (t : ClosedTime b c) (f : Space n × ℝ → ℝ)
    (hf : IntegrableOn f (spaceTimeCylinder D b t.val)) :
    (∫ τ, (∫ x in D, f (x, τ.val)) ∂timeSliceMeasure (initialTime hbc) t) =
      ∫ z in spaceTimeCylinder D b t.val, f z := by
  change Integrable f (volume.restrict (spaceTimeCylinder D b t.val)) at hf
  rw [← correction_cylinder_measure] at hf
  rw [integral_timeSliceMeasure_comp (initialTime hbc) t t.property.1
      (fun r => ∫ x in D, f (x, r)),
    show (initialTime hbc).val = b from rfl, intervalIntegral.integral_of_le t.property.1,
    ← setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ))),
    ← correction_cylinder_measure, cylinderMeasure, integral_prod_symm _ hf]

private theorem memLp_correction_shifted_flux {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume)
    {a g : Space n × ℝ → HilbertVec n} (ha : MemLp a p.q μ) (hg : MemLp g p.q μ) :
    MemLp (fun z => shiftedField A a z (g z)) p.dual.q μ := by
  exact (memLp_flux p (ν := ν) (Λ := Λ) A hμ (ha.add hg)).sub
    (memLp_flux p (ν := ν) (Λ := Λ) A hμ ha)

private theorem correction_shifted_mono {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {μ : Measure (Space n × ℝ)} (hμ : μ ≤ volume) (a : Space n × ℝ → HilbertVec n) :
    ∀ᵐ z ∂μ, ∀ ξ η, 0 ≤ inner ℝ (shiftedField A a z ξ - shiftedField A a z η) (ξ - η) := by
  filter_upwards [ae_mono hμ (IsPStructure.strictMono (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))]
    with z hz
  intro ξ η
  by_cases he : ξ = η
  · simp [he]
  · have h := hz (a z + ξ) (a z + η) (fun h => he (add_left_cancel h))
    simpa only [shiftedField, sub_sub_sub_cancel_right, add_sub_add_left_eq_sub] using h.le

set_option linter.unusedVariables false in
/-- Subtract the matched slab balances and test by the mixed profile difference. -/
theorem matched_correction_slab_difference_test {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (D : Set (Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b c : ℝ) (hbc : b < c) (a d : Space n × ℝ → HilbertVec n)
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D b c)))
    (hd : MemLp d p.q (volume.restrict (spaceTimeCylinder D b c)))
    (q : Space n × ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D b c)))
    (Wa Wc : CorrectionSlab p hD b c) (haq : Wa.Solves A a q) (hcq : Wc.Solves A d q)
    (t : ClosedTime b c) :
    let I := spaceTimeCylinder D b t.val
    let diff := fun z => Wa.gradient z - Wc.gradient z
    let err := fun z => shiftedFluxError A a d z (Wc.gradient z)
    let increment := (‖Wa.path t - Wc.path t‖ ^ (2 : ℕ) -
      ‖Wa.path (initialTime hbc) - Wc.path (initialTime hbc)‖ ^ (2 : ℕ)) / 2
    let diffusion := ∫ z in I, inner ℝ
      (shiftedField A a z (Wa.gradient z) - shiftedField A a z (Wc.gradient z)) (diff z)
    0 ≤ diffusion ∧ increment + diffusion ≤ -(∫ z in I, inner ℝ (err z) (diff z)) ∧
      -(∫ z in I, inner ℝ (err z) (diff z)) ≤
        lpNorm err p.dual.q (volume.restrict I) * lpNorm diff p.q (volume.restrict I) := by
  dsimp only
  let Q := spaceTimeCylinder D b c
  let I := spaceTimeCylinder D b t.val
  have hIQ : I ⊆ Q := fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans_le t.property.2⟩
  have hμ : volume.restrict I ≤ volume.restrict Q := Measure.restrict_mono hIQ le_rfl
  have hga : MemLp Wa.gradient p.q (volume.restrict Q) :=
    correction_cylinder_measure D b c ▸ Wa.energy.gradient_memLp
  have hgc : MemLp Wc.gradient p.q (volume.restrict Q) :=
    correction_cylinder_measure D b c ▸ Wc.energy.gradient_memLp
  let S := Wa.profile - Wc.profile
  let e := Wa.derivative - Wc.derivative
  let P := Wa.path - Wc.path
  have hP : ∀ᵐ τ ∂timeMeasure b c, sourceMixedInclusion p hD (S τ) = P.interior τ := by
    filter_upwards [Wa.profile_eq, Wc.profile_eq] with τ haτ hcτ
    change sourceMixedInclusion p hD (Wa.profile τ - Wc.profile τ) =
      Wa.path.interior τ - Wc.path.interior τ
    rw [map_sub, haτ, hcτ]
  have hder := dd2_graphDerivative_sub p hD Wa.path Wc.path Wa.derivative Wc.derivative
    Wa.derivative_memLp Wc.derivative_memLp Wa.derivative_eq Wc.derivative_eq
  have henergy := correction_path_energy hn p hD hDb hbc P S e
    (Wa.profile_memLp.sub Wc.profile_memLp) (Wa.derivative_memLp.sub Wc.derivative_memLp) hP hder t
  let Fa := fun z => shiftedField A a z (Wa.gradient z)
  let Fc := fun z => shiftedField A d z (Wc.gradient z)
  let Fm := fun z => shiftedField A a z (Wc.gradient z)
  let G := fun z => Wa.gradient z - Wc.gradient z
  let F := fun z => inner ℝ (Fa z - Fc z) (G z)
  let B := fun z => inner ℝ (Fa z - Fm z) (G z)
  let E := fun z => shiftedFluxError A a d z (Wc.gradient z)
  have hFa := memLp_correction_shifted_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self ha hga
  have hFc := memLp_correction_shifted_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self hd hgc
  have hFm := memLp_correction_shifted_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self ha hgc
  have hG : MemLp G p.q (volume.restrict I) := (hga.sub hgc).mono_measure hμ
  have hE : MemLp E p.dual.q (volume.restrict I) :=
    (memLp_shifted_flux_error p (ν := ν) (Λ := Λ) A Measure.restrict_le_self ha hd hgc).mono_measure hμ
  have hF : IntegrableOn F I := integrable_dual_inner p ((hFa.sub hFc).mono_measure hμ) hG
  have hB : IntegrableOn B I := integrable_dual_inner p ((hFa.sub hFm).mono_measure hμ) hG
  have hEG := integrable_dual_inner p hE hG
  have hbal : ∀ᵐ τ ∂timeMeasure b c, e τ (S τ) = -(∫ x in D, F (x, τ.val)) := by
    filter_upwards [haq, hcq, Wa.gradient_eq, Wc.gradient_eq] with τ hA hC hgA hgC
    have hAs := hA (S τ)
    have hCs := hC (S τ)
    have hgrad : ((S τ).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D]
        fun x => G (x, τ.val) := by
      change ((Wa.profile τ).val.fst.val.snd - (Wc.profile τ).val.fst.val.snd :
        Lp (HilbertVec n) p.q (spatialMeasure D)) =ᵐ[spatialMeasure D] _
      exact (Lp.coeFn_sub _ _).trans (hgA.symm.sub hgC.symm)
    have hflux : (∫ x in D, F (x, τ.val)) =
        (∫ x in D, inner ℝ (Fa (x, τ.val)) ((S τ).val.fst.val.snd x)) -
          ∫ x in D, inner ℝ (Fc (x, τ.val)) ((S τ).val.fst.val.snd x) := by
      rw [← integral_sub hAs.1 hCs.1]
      apply integral_congr_ae
      filter_upwards [hgrad] with x hx
      simp only [F, ← hx, inner_sub_left, Fa, Fc]
    rw [hflux]
    change Wa.derivative τ (S τ) - Wc.derivative τ (S τ) = _
    linarith only [hAs.2.2, hCs.2.2]
  have hinc : (‖Wa.path t - Wc.path t‖ ^ (2 : ℕ) -
      ‖Wa.path (initialTime hbc) - Wc.path (initialTime hbc)‖ ^ (2 : ℕ)) / 2 =
      -(∫ z in I, F z) := by
    change (‖P t‖ ^ (2 : ℕ) - ‖P (initialTime hbc)‖ ^ (2 : ℕ)) / 2 = _
    rw [henergy]
    have hbal' : ∀ᵐ τ ∂timeSliceMeasure (initialTime hbc) t,
        e τ (S τ) = -(∫ x in D, F (x, τ.val)) := ae_mono Measure.restrict_le_self hbal
    exact (integral_congr_ae hbal').trans
      ((integral_neg _).trans (congrArg Neg.neg (correction_slice_integral hbc t F hF)))
  have hsplit : (∫ z in I, F z) = (∫ z in I, B z) + ∫ z in I, inner ℝ (E z) (G z) := by
    rw [← integral_add hB hEG]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by
      have h : Fa z - Fc z = (Fa z - Fm z) + E z := by
        change Fa z - Fc z = (Fa z - Fm z) + (Fm z - Fc z)
        abel
      simp only [F, h, inner_add_left, B]
  refine ⟨integral_nonneg_of_ae ?_, ?_, ?_⟩
  · exact (correction_shifted_mono p (ν := ν) (Λ := Λ) A Measure.restrict_le_self a).mono
      fun z hz => hz (Wa.gradient z) (Wc.gradient z)
  · change _ + (∫ z in I, B z) ≤ -(∫ z in I, inner ℝ (E z) (G z))
    rw [hinc, hsplit]
    linarith only
  · change -(∫ z in I, inner ℝ (E z) (G z)) ≤ lpNorm E p.dual.q (volume.restrict I) *
      lpNorm G p.q (volume.restrict I)
    have := p.holder_conjugate
    rw [← integral_neg]
    calc
      _ ≤ ∫ z in I, ‖E z‖ * ‖G z‖ :=
        integral_mono_ae hEG.neg (hE.norm.integrable_mul hG.norm) (Eventually.of_forall fun z =>
          (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (E z) (G z)))
      _ ≤ _ := by
        rw [lpNorm_eq_integral_norm_rpow_toReal p.dual.q_ne_zero p.dual.q_lt_top.ne hE.aestronglyMeasurable,
          lpNorm_eq_integral_norm_rpow_toReal p.q_ne_zero p.q_lt_top.ne hG.aestronglyMeasurable,
          p.dual.q_toReal, p.q_toReal, Exponent.dual_val]
        simpa only [one_div] using integral_mul_norm_le_Lp_mul_Lq p.real_holder_conjugate.symm hE hG

open FunctionSpaces.Internal (sourceMixedAdjoint)
open Equation.LocalEnergy.Weak (HasEnergyOn)
open Existence.Internal.Resolutivity.Dirichlet
  (orderedLift_hpath_and_timeDerivative source_orderedLift_positivePart_graph_export)

private theorem correction_time_lift_energy {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    HasEnergyOn p D b c (fun z => f z.2) 0 := by
  let : IsFiniteMeasure (spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b c)) :=
    isFiniteMeasure_restrict.mpr (Metric.isBounded_Ioo b c).measure_lt_top.ne
  have : IsFiniteMeasure (cylinderMeasure D b c) :=
    inferInstanceAs (IsFiniteMeasure ((spatialMeasure D).prod (volume.restrict (Ioo b c))))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := b) (b := c)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨MemLp.of_bound (hf.comp continuous_snd).aestronglyMeasurable M ?_, MemLp.zero, ?_⟩
  · rw [correction_cylinder_measure]
    filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz
    exact hM z.2 (Ioo_subset_Icc_self hz.2)
  · filter_upwards with τ
    have hgrad : (fun x i => fderiv ℝ (fun _ : Space n => f τ) x
          (FunctionSpaces.Internal.basisVec i)) = (fun _ _ => 0) := by
      funext x i
      rw [fderiv_const_apply, zero_apply]
    change FunctionSpaces.HasWeakGradientOn D (fun _ => f τ) (fun _ _ => 0)
    rw [← hgrad]
    exact FunctionSpaces.Internal.BoundaryTrace.hasWeakGradientOn_globalSmooth (D := D) contDiff_const

private theorem correction_zero_derivative {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (b c : ℝ) :
    HasDD2GraphDerivative p hD (0 : HPath D b c) 0 := by
  constructor
  intro v φ _ _ _
  simp [HPath.interior]

private def correctionZeroSlab {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) :
    CorrectionSlab p hD b c := by
  letI : NormedSpace ℝ (MixedGraph p hD) := FunctionSpaces.mixedGraph_timeNormedSpace p hD
  letI : NormedAddCommGroup (StrongDual ℝ (MixedGraph p hD)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  refine {
    value := 0
    gradient := 0
    path := 0
    profile := 0
    derivative := 0
    profile_memLp := MemLp.zero
    derivative_memLp := MemLp.zero
    energy := correction_time_lift_energy p hD hDb b c (fun _ => 0) continuous_const
    derivative_eq := correction_zero_derivative p hD b c
    profile_eq := Eventually.of_forall fun _ => ?_
    value_eq := Eventually.of_forall fun _ => ?_
    gradient_eq := Eventually.of_forall fun _ => ?_ }
  · change sourceMixedInclusion p hD 0 = (0 : ValueLp D)
    exact map_zero _
  · exact (Lp.coeFn_zero ℝ 2 (spatialMeasure D)).symm
  · exact (Lp.coeFn_zero (HilbertVec n) p.q (spatialMeasure D)).symm

private theorem correction_zero_solves {n : ℕ} (p : Exponent) {D : Set (Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (b c : ℝ) (A : StructureOperator n)
    (a : Space n × ℝ → HilbertVec n) : (correctionZeroSlab p hD hDb b c).Solves A a 0 := by
  filter_upwards with t
  intro ψ
  simp [correctionZeroSlab, shiftedField]

private theorem correction_closed_profile_memLp {X : Type*} [NormedAddCommGroup X]
    {b c : ℝ} {F : ClosedTime b c → X} (hF : Continuous F) (q : ℝ≥0∞) :
    MemLp (fun t : Time b c => F (Time.toClosed t)) q (timeMeasure b c) := by
  obtain ⟨C, hC⟩ := (isCompact_range hF).isBounded.exists_norm_le
  exact MemLp.of_bound
    (hF.comp (FunctionSpaces.Internal.Evolution.continuous_timeToClosed b c)).aestronglyMeasurable
    C (Eventually.of_forall fun t => hC _ ⟨Time.toClosed t, rfl⟩)

/-- A time-only lift adds its slope to the source and leaves the spatial flux pairing unchanged. -/
private theorem correction_affine_residual_nonpos {n : ℕ} (p : Exponent)
    {D : Set (Space n)} {hD : IsOpen D} (hDb : Bornology.IsBounded D) {b c : ℝ}
    (A : StructureOperator n) (a : Space n × ℝ → HilbertVec n)
    (q₁ q₂ : Space n × ℝ → ℝ) (W₁ W₂ : CorrectionSlab p hD b c)
    (h₁ : W₁.Solves A a q₁) (h₂ : W₂.Solves A a q₂)
    (m : ℝ) (l : Time b c → StrongDual ℝ (MixedGraph p hD))
    (hlpair : ∀ t (g : MixedGraph p hD), l t g = ∫ x in D, m * g.val.snd x)
    (hq : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), q₁ z + m ≤ q₂ z)
    (ψ : Time b c → MixedGraph p hD)
    (hψ : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, 0 ≤ (ψ t).val.snd x) :
    ∀ᵐ t ∂timeMeasure b c,
      (W₁.derivative t - (W₂.derivative t - l t)) (ψ t) +
        (∫ x in D, inner ℝ
          (A (x,t.val) (a (x,t.val) + W₁.gradient (x,t.val)) -
            A (x,t.val) (a (x,t.val) + W₂.gradient (x,t.val))) ((ψ t).val.fst.val.snd x)) ≤ 0 := by
  have hqtime : ∀ᵐ t ∂timeMeasure b c, ∀ᵐ x ∂spatialMeasure D, q₁ (x,t.val) + m ≤ q₂ (x,t.val) :=
    ae_timeMeasure_iff.mpr (ae_spatial_sections ((correction_cylinder_measure D b c).symm ▸ hq))
  filter_upwards [h₁, h₂, hqtime, hψ] with t hb₁ hb₂ hq' hp
  let g := ψ t
  let v := fun x => g.val.snd x
  let J₁ := fun x => shiftedField A a (x,t.val) (W₁.gradient (x,t.val))
  let J₂ := fun x => shiftedField A a (x,t.val) (W₂.gradient (x,t.val))
  let V := fun x => g.val.fst.val.snd x
  have hflux : (∫ x in D, inner ℝ
      (A (x,t.val) (a (x,t.val) + W₁.gradient (x,t.val)) -
        A (x,t.val) (a (x,t.val) + W₂.gradient (x,t.val))) (V x)) =
      (∫ x in D, inner ℝ (J₁ x) (V x)) - ∫ x in D, inner ℝ (J₂ x) (V x) := by
    rw [← integral_sub (hb₁ g).1 (hb₂ g).1]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      simp only [shiftedField, ← inner_sub_left, sub_sub_sub_cancel_right, V]
  have hv : Integrable v (spatialMeasure D) := by
    let : IsFiniteMeasure (spatialMeasure D) :=
      isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
    exact (Lp.memLp g.val.snd).integrable (by norm_num)
  have hm : Integrable (fun x => m * v x) (spatialMeasure D) := hv.const_mul m
  have hsle : (∫ x in D, q₁ (x,t.val) * v x + m * v x) ≤ ∫ x in D, q₂ (x,t.val) * v x := by
    refine integral_mono_ae ((hb₁ g).2.1.add hm) (hb₂ g).2.1 ?_
    filter_upwards [hq', hp] with x hx hpx
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hx hpx
  rw [integral_add (hb₁ g).2.1 hm] at hsle
  have hbal₁ : W₁.derivative t g + (∫ x in D, inner ℝ (J₁ x) (V x)) =
      ∫ x in D, q₁ (x,t.val) * v x := (hb₁ g).2.2
  have hbal₂ : W₂.derivative t g + (∫ x in D, inner ℝ (J₂ x) (V x)) =
      ∫ x in D, q₂ (x,t.val) * v x := (hb₂ g).2.2
  have hbalance : W₁.derivative t g - (W₂.derivative t g - l t g) +
      ((∫ x in D, inner ℝ (J₁ x) (V x)) - ∫ x in D, inner ℝ (J₂ x) (V x)) ≤ 0 := by
    rw [hlpair]
    linarith only [hbal₁, hbal₂, hsle]
  refine le_of_eq_of_le (congrArg (fun F : ℝ => (W₁.derivative t - (W₂.derivative t - l t)) g + F) hflux) ?_
  exact hbalance

private theorem correction_affine_order {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (a : Space n × ℝ → HilbertVec n)
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D b c)))
    (q₁ q₂ : Space n × ℝ → ℝ) (W₁ W₂ : CorrectionSlab p hD b c)
    (h₁ : W₁.Solves A a q₁) (h₂ : W₂.Solves A a q₂)
    (m B : ℝ) (hlat : ∀ t ∈ Icc b c, m * (t - B) ≤ 0)
    (hq : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), q₁ z + m ≤ q₂ z)
    (hinit : ∀ᵐ x ∂spatialMeasure D,
      W₁.path (initialTime hbc) x + m * (b - B) ≤ W₂.path (initialTime hbc) x) :
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), W₁.value z + m * (z.2 - B) ≤ W₂.value z) ∧
      ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D,
        W₁.path t x + m * (t.val - B) ≤ W₂.path t x := by
  let f (z : Space n × ℝ) := m * (z.2 - B)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := by dsimp only [f]; fun_prop
  let F : Existence.Replacement.SmoothLifting D b c :=
    ⟨f, univ, isOpen_univ, subset_univ _, hf.contDiffOn⟩
  obtain ⟨L, Ld, _, hL, hLd, _⟩ := orderedLift_hpath_and_timeDerivative hD hDb F
  let : NormedSpace ℝ (MixedGraph p hD) := FunctionSpaces.mixedGraph_timeNormedSpace p hD
  let hDual : NormedAddCommGroup (StrongDual ℝ (MixedGraph p hD)) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let J (t : ClosedTime b c) := sourceMixedAdjoint p hD (Ld t)
  let l := fun t : Time b c => J (Time.toClosed t)
  have hJ : Continuous J := (sourceMixedAdjoint p hD).continuous.comp Ld.continuous
  have hl : MemLp l p.dual.q (timeMeasure b c) :=
    @correction_closed_profile_memLp _ hDual b c J hJ p.dual.q
  have hLder : HasDD2GraphDerivative p hD L l := by
    constructor
    intro v θ hθ hcθ hsθ
    exact neg_eq_iff_eq_neg.mp
      (Dirichlet.Internal.Resolutivity.Dirichlet.original_lift_graph_weak_time_derivative
        p hD hDb F L Ld hL hLd v θ hθ hcθ hsθ).symm
  let P := W₁.path - (W₂.path - L)
  let e := W₁.derivative - (W₂.derivative - l)
  have he : MemLp e p.dual.q (timeMeasure b c) :=
    W₁.derivative_memLp.sub (W₂.derivative_memLp.sub hl)
  have hP : HasDD2GraphDerivative p hD P e :=
    dd2_graphDerivative_sub p hD W₁.path (W₂.path - L) W₁.derivative (W₂.derivative - l)
      W₁.derivative_memLp (W₂.derivative_memLp.sub hl) W₁.derivative_eq
      (dd2_graphDerivative_sub p hD W₂.path L W₂.derivative l W₂.derivative_memLp hl
        W₂.derivative_eq hLder)
  have hPval (t : ClosedTime b c) : ∀ᵐ x ∂spatialMeasure D,
      P t x = W₁.path t x + m * (t.val - B) - W₂.path t x := by
    filter_upwards [hL t, Lp.coeFn_sub (W₁.path t) (W₂.path t - L t),
      Lp.coeFn_sub (W₂.path t) (L t)] with x hx hsub hsub'
    change L t x = m * (t.val - B) at hx
    change (W₁.path t - (W₂.path t - L t)) x = _
    rw [hsub, Pi.sub_apply, hsub', Pi.sub_apply, hx]
    ring
  obtain ⟨s, _, hs, _, hsp, _, _, _⟩ :=
    source_orderedLift_positivePart_graph_export hn hD hDb hbc p F
      (W₁.profile - W₂.profile) (W₁.profile_memLp.sub W₂.profile_memLp)
      (fun t _ _ => hlat t.val t.property) L hL
  have hspos : ∀ᵐ t ∂timeMeasure b c,
      (sourceMixedInclusion p hD (s t) : Space n → ℝ) =ᵐ[spatialMeasure D]
        fun x => positivePart (P.interior t x) := by
    filter_upwards [W₁.profile_eq, W₂.profile_eq] with t hx hy
    have heq : sourceMixedInclusion p hD ((W₁.profile - W₂.profile) t) + L.interior t =
        P.interior t := by
      change sourceMixedInclusion p hD (W₁.profile t - W₂.profile t) + L.interior t =
        W₁.path.interior t - (W₂.path.interior t - L.interior t)
      rw [map_sub, hx, hy, sub_sub_eq_add_sub, add_sub_right_comm]
    change ((s t).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D] _
    rw [hsp t, heq]
    exact Lp.coeFn_posPart _
  have hini : ∀ᵐ x ∂spatialMeasure D, P (initialTime hbc) x ≤ 0 := by
    filter_upwards [hPval (initialTime hbc), hinit] with x hx hi
    rw [hx]
    exact sub_nonpos.mpr hi
  have hvals : ∀ᵐ t ∂timeMeasure b c, (fun x => W₁.value (x,t.val) + f (x,t.val) - W₂.value (x,t.val))
      =ᵐ[spatialMeasure D] (P.interior t : Space n → ℝ) := by
    filter_upwards [W₁.value_eq, W₂.value_eq] with t h₁t h₂t
    filter_upwards [h₁t, h₂t, hPval (Time.toClosed t)] with x hx hy hz
    change W₁.value (x,t.val) + m * (t.val - B) - W₂.value (x,t.val) = _
    rw [hx, hy]
    exact hz.symm
  have hfenergy : HasEnergyOn p D b c f 0 :=
    correction_time_lift_energy p hD hDb b c _ (continuous_const.mul (continuous_id.sub continuous_const))
  have henergy : HasEnergyOn p D b c (fun z => W₁.value z + f z) W₁.gradient := by
    simpa only [Pi.zero_apply, add_zero] using HasEnergyOn.Internal.add_raw hD hDb W₁.energy hfenergy
  have hLdval (t : ClosedTime b c) : (Ld t : Space n → ℝ) =ᵐ[spatialMeasure D] fun _ => m := by
    refine (hLd t).mono fun x hx => hx.trans ?_
    change fderiv ℝ (fun z : Space n × ℝ => m * (z.2 - B)) (x,t.val) (0,1) = m
    rw [fderiv_const_mul (differentiableAt_snd.sub_const B),
      fderiv_sub_const, fderiv_snd]
    simp
  have hlpair (t : Time b c) (ψ : MixedGraph p hD) :
      l t ψ = ∫ x in D, m * ψ.val.snd x := by
    change inner ℝ (Ld.interior t) (sourceMixedInclusion p hD ψ) = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hLdval (Time.toClosed t)] with x hx
    change ψ.val.snd x * Ld.interior t x = _
    rw [show Ld.interior t x = m from hx, mul_comm]
  obtain ⟨hraw, hclosed⟩ := mixed_weak_cylinder_order hn p ν Λ A D hD hDb b c hbc
    0 le_rfl a ha (fun z => W₁.value z + f z) W₂.value W₁.gradient W₂.gradient henergy W₂.energy
    P e he hP s hs hspos hini hvals (by
      intro φ ψ hφ _ hψ
      simp only [zero_mul, add_zero]
      apply integral_nonpos_of_ae
      apply correction_affine_residual_nonpos p hDb A a q₁ q₂ W₁ W₂ h₁ h₂ m l hlpair hq ψ
      filter_upwards [hψ] with t h
      filter_upwards [h] with x hx
      change (ψ t).val.snd x = φ.val (x,t.val) at hx
      rw [hx]
      exact hφ (x,t.val))
  refine ⟨hraw, fun t => ?_⟩
  filter_upwards [hclosed t, hPval t] with x hx hv
  exact sub_nonpos.mp (hv ▸ hx)

/-- Test the slab equation with its mixed profile and retain both squared endpoint norms. -/
private theorem correction_slab_budget {n : ℕ} (hn : 1 ≤ n) (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b c : ℝ} (hbc : b < c)
    (a : Space n × ℝ → HilbertVec n) (q : Space n × ℝ → ℝ)
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D b c)))
    (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D b c)))
    (W : CorrectionSlab p hD b c) (hW : W.Solves A a q) (κ K M : ℝ)
    (hco : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c),
      κ * ‖W.gradient z‖ ^ p.val - K * ‖a z‖ ^ p.val ≤
        inner ℝ (shiftedField A a z (W.gradient z)) (W.gradient z))
    (hwork : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), q z * W.value z ≤ M) :
    (‖W.path (terminalTime hbc)‖ ^ (2 : ℕ) - ‖W.path (initialTime hbc)‖ ^ (2 : ℕ)) / 2 +
      κ * (∫ z in spaceTimeCylinder D b c, ‖W.gradient z‖ ^ p.val) ≤
        K * (∫ z in spaceTimeCylinder D b c, ‖a z‖ ^ p.val) +
          M * (volume (spaceTimeCylinder D b c)).toReal := by
  let Q := spaceTimeCylinder D b c
  let μ := volume.restrict Q
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((hDb.prod (Metric.isBounded_Ioo b c)).measure_lt_top.ne)
  let F := fun z => inner ℝ (shiftedField A a z (W.gradient z)) (W.gradient z)
  let R := fun z => q z * W.value z
  have hG : MemLp W.gradient p.q μ := by
    change MemLp W.gradient p.q (volume.restrict (spaceTimeCylinder D b c))
    rw [← correction_cylinder_measure]
    exact W.energy.gradient_memLp
  have hV : MemLp W.value p.q μ := by
    change MemLp W.value p.q (volume.restrict (spaceTimeCylinder D b c))
    rw [← correction_cylinder_measure]
    exact W.energy.value_memLp
  have hF : IntegrableOn F Q := integrable_dual_inner p
    (memLp_correction_shifted_flux p (ν := ν) (Λ := Λ) A Measure.restrict_le_self ha hG) hG
  have hR : IntegrableOn R Q := (hV.integrable p.q_one_lt.le).mul_of_top_right hq
  have hbal : ∀ᵐ τ ∂timeMeasure b c,
      W.derivative τ (W.profile τ) =
        (∫ x in D, R (x, τ.val)) - ∫ x in D, F (x, τ.val) := by
    filter_upwards [hW, W.profile_eq, W.value_eq, W.gradient_eq] with τ ht hp hv hg
    have h := (ht (W.profile τ)).2.2
    have hval : (fun x => W.value (x, τ.val)) =ᵐ[spatialMeasure D] (W.profile τ).val.snd :=
      hv.trans (Eventually.of_forall fun x => congrArg (fun v : ValueLp D => v x) hp.symm)
    have hRf : (∫ x in D, R (x, τ.val)) = ∫ x in D, q (x, τ.val) * (W.profile τ).val.snd x :=
      integral_congr_ae (hval.mono fun x hx => congrArg (q (x, τ.val) * ·) hx)
    have hFf : (∫ x in D, F (x, τ.val)) =
        ∫ x in D, inner ℝ (shiftedField A a (x, τ.val) (W.gradient (x, τ.val)))
          ((W.profile τ).val.fst.val.snd x) :=
      integral_congr_ae (hg.mono fun x hx =>
        congrArg (inner ℝ (shiftedField A a (x, τ.val) (W.gradient (x, τ.val)))) hx)
    rw [hRf, hFf]
    exact eq_sub_of_add_eq h
  have henergy := correction_path_energy hn p hD hDb hbc W.path W.profile W.derivative
    W.profile_memLp W.derivative_memLp W.profile_eq W.derivative_eq (terminalTime hbc)
  have heq : (‖W.path (terminalTime hbc)‖ ^ (2 : ℕ) - ‖W.path (initialTime hbc)‖ ^ (2 : ℕ)) / 2 =
      (∫ z in Q, R z) - ∫ z in Q, F z := by
    rw [henergy]
    have hbal' : ∀ᵐ τ ∂timeSliceMeasure (initialTime hbc) (terminalTime hbc),
        W.derivative τ (W.profile τ) =
          ∫ x in D, (R (x, τ.val) - F (x, τ.val)) := by
      have hsec : ∀ᵐ τ ∂timeMeasure b c,
          Integrable (fun x => R (x, τ.val)) (spatialMeasure D) ∧
          Integrable (fun x => F (x, τ.val)) (spatialMeasure D) := by
        have hR' : Integrable R (cylinderMeasure D b c) :=
          (correction_cylinder_measure D b c).symm ▸ hR
        have hF' : Integrable F (cylinderMeasure D b c) :=
          (correction_cylinder_measure D b c).symm ▸ hF
        exact ae_timeMeasure_iff.mpr (hR'.prod_left_ae.and hF'.prod_left_ae)
      apply ae_mono Measure.restrict_le_self
      filter_upwards [hbal, hsec] with τ hτ hi
      rw [hτ, integral_sub hi.1 hi.2]
    refine (integral_congr_ae hbal').trans ?_
    exact (correction_slice_integral hbc (terminalTime hbc) (fun z => R z - F z)
      (hR.sub hF)).trans (integral_sub hR hF)
  have hGi : Integrable (fun z => ‖W.gradient z‖ ^ p.val) μ := by
    simpa only [Exponent.q_toReal] using hG.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hAi : Integrable (fun z => ‖a z‖ ^ p.val) μ := by
    simpa only [Exponent.q_toReal] using ha.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  have hFI := integral_mono_ae ((hGi.const_mul κ).sub (hAi.const_mul K)) hF hco
  simp only [Pi.sub_apply] at hFI
  rw [integral_sub (hGi.const_mul κ) (hAi.const_mul K), integral_const_mul, integral_const_mul] at hFI
  have hRI := integral_mono_ae hR (integrable_const M) hwork
  rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul, mul_comm] at hRI
  rw [heq]
  linarith only [hFI, hRI]

private theorem correction_transfer_memLp {n : ℕ} {D : Set (Space n)}
    (hD : MeasurableSet D) (E : Set (Space n)) (v : ValueLp D) :
    MemLp (D.indicator (v : Space n → ℝ)) 2 (spatialMeasure E) :=
  (((memLp_indicator_iff_restrict hD.nullMeasurableSet).2 (Lp.memLp v)).restrict E)

private def correctionTransfer {n : ℕ} {D : Set (Space n)} (hD : MeasurableSet D)
    (E : Set (Space n)) (v : ValueLp D) : ValueLp E :=
  (correction_transfer_memLp hD E v).toLp _

private theorem correction_transfer_ae {n : ℕ} {D : Set (Space n)} (hD : MeasurableSet D)
    (E : Set (Space n)) (v : ValueLp D) :
    (correctionTransfer hD E v : Space n → ℝ) =ᵐ[spatialMeasure E]
      D.indicator (v : Space n → ℝ) :=
  MemLp.coeFn_toLp _

private theorem correction_indicator_ae {α E : Type*} [MeasurableSpace α] [Zero E]
    {μ : Measure α} {D : Set α} (hD : MeasurableSet D) {f g : α → E}
    (h : f =ᵐ[μ.restrict D] g) {ν : Measure α} (hν : ν ≤ μ) :
    D.indicator f =ᵐ[ν] D.indicator g :=
  ae_mono hν ((ae_eq_restrict_iff_indicator_ae_eq hD).1 h)

private theorem correction_transfer_norm {n : ℕ} {D : Set (Space n)} (hD : MeasurableSet D)
    (E : Set (Space n)) (v : ValueLp D) :
    ‖correctionTransfer hD E v‖ ≤ ‖v‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (correction_transfer_ae hD E v)]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top v)
  calc
    _ ≤ eLpNorm (D.indicator (v : Space n → ℝ)) 2 volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ = _ := eLpNorm_indicator_eq_eLpNorm_restrict hD.nullMeasurableSet

/-- Zero extension followed by restriction contracts differences of section values. -/
private theorem correction_transfer_continuous {n : ℕ} {D : Set (Space n)}
    (hD : MeasurableSet D) (E : Set (Space n)) : Continuous (correctionTransfer hD E) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v => ?_).continuous
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  have heq : correctionTransfer hD E u - correctionTransfer hD E v =
      correctionTransfer hD E (u - v) := by
    apply Lp.ext
    have hsub := correction_indicator_ae hD (Lp.coeFn_sub u v)
      (ν := spatialMeasure E) Measure.restrict_le_self
    filter_upwards [hsub, Lp.coeFn_sub (correctionTransfer hD E u) (correctionTransfer hD E v),
      correction_transfer_ae hD E u, correction_transfer_ae hD E v,
      correction_transfer_ae hD E (u - v)] with x hs hd hu hv huv
    rw [hd, Pi.sub_apply, hu, hv, huv, hs]
    exact (congrFun (Set.indicator_sub D (u : Space n → ℝ) (v : Space n → ℝ)) x).symm
  rw [heq]
  exact correction_transfer_norm hD E (u - v)

private abbrev correctionSlabCylinder {n : ℕ} {b c : ℝ}
    (O : CorrectionPartition b c n) (i : Fin O.slabCount) :=
  spaceTimeCylinder (O.sectionAt i) (O.time i.castSucc) (O.time i.succ)

private theorem correction_slab_interval_unique {n : ℕ} {b c t : ℝ}
    (O : CorrectionPartition b c n) {i j : Fin O.slabCount}
    (hi : t ∈ Ioo (O.time i.castSucc) (O.time i.succ))
    (hj : t ∈ Ioo (O.time j.castSucc) (O.time j.succ)) : i = j := by
  apply le_antisymm
  · exact le_of_not_gt fun h =>
      (hi.1.trans (hj.2.trans_le (O.timeStrict.monotone (Fin.succ_le_castSucc_iff.mpr h)))).false
  · exact le_of_not_gt fun h =>
      (hj.1.trans (hi.2.trans_le (O.timeStrict.monotone (Fin.succ_le_castSucc_iff.mpr h)))).false

private theorem correction_slabs_value_slice {n : ℕ} {p : Exponent} {b c t : ℝ}
    {O : CorrectionPartition b c n} (W : CorrectionSlabs p O) (i : Fin O.slabCount)
    (ht : t ∈ Ioo (O.time i.castSucc) (O.time i.succ)) :
    (fun x => W.value (x,t)) = (O.sectionAt i).indicator (fun x => (W i).value (x,t)) := by
  classical
  funext x
  rw [CorrectionSlabs.value, Finset.sum_eq_single i]
  · by_cases hx : x ∈ O.sectionAt i
    · rw [indicator_of_mem hx, indicator_of_mem (show (x,t) ∈ correctionSlabCylinder O i from ⟨hx,ht⟩)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun hz : (x,t) ∈ correctionSlabCylinder O i => hx hz.1)]
  · exact fun j _ hji => indicator_of_notMem
      (fun hz : (x,t) ∈ correctionSlabCylinder O j => hji (correction_slab_interval_unique O hz.2 ht)) _
  · simp

private theorem correction_slab_order {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b c : ℝ} (hbc : b < c) (a : Space n × ℝ → HilbertVec n)
    (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D b c)))
    (q : Space n × ℝ → ℝ) (W : CorrectionSlab p hD b c) (hW : W.Solves A a q)
    (B M : ℝ) (hB : B ≤ b) (hM : 0 ≤ M)
    (hq : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c), -M ≤ q z ∧ q z ≤ 0)
    (hi : ∀ᵐ x ∂spatialMeasure D,
      -(b - B) * M ≤ W.path (initialTime hbc) x ∧ W.path (initialTime hbc) x ≤ 0) :
    (∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b c),
      -(z.2 - B) * M ≤ W.value z ∧ W.value z ≤ 0) ∧
      ∀ t : ClosedTime b c, ∀ᵐ x ∂spatialMeasure D,
        -(t.val - B) * M ≤ W.path t x ∧ W.path t x ≤ 0 := by
  let Z := correctionZeroSlab p hD hDb b c
  have hZ : Z.Solves A a 0 := correction_zero_solves p hD hDb b c A a
  have hz (t : ClosedTime b c) : (Z.path t : Space n → ℝ) =ᵐ[spatialMeasure D] 0 :=
    Lp.coeFn_zero _ _ _
  have hlow := correction_affine_order hn p ν Λ A hD hDb hbc a ha 0 q Z W hZ hW (-M) B
    (fun t ht => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM) (sub_nonneg.mpr (hB.trans ht.1)))
    (hq.mono fun _ hz => by simpa only [Pi.zero_apply, zero_add] using hz.1) (by
      filter_upwards [hz (initialTime hbc), hi] with x hx hxi
      rw [hx, Pi.zero_apply, zero_add, neg_mul, mul_comm, ← neg_mul]
      exact hxi.1)
  have hupp := correction_affine_order hn p ν Λ A hD hDb hbc a ha q 0 W Z hW hZ 0 B
    (fun _ _ => by rw [zero_mul]) (hq.mono fun _ hz => by simpa only [Pi.zero_apply, add_zero] using hz.2)
    (by
      filter_upwards [hz (initialTime hbc), hi] with x hx hxi
      rw [hx, Pi.zero_apply, zero_mul, add_zero]
      exact hxi.2)
  refine ⟨?_, fun t => ?_⟩
  · filter_upwards [hlow.1, hupp.1] with z h₁ h₂
    change 0 + -M * (z.2 - B) ≤ W.value z at h₁
    change W.value z + 0 * (z.2 - B) ≤ 0 at h₂
    refine ⟨?_, by simpa only [zero_mul, add_zero] using h₂⟩
    rw [show -(z.2 - B) * M = 0 + -M * (z.2 - B) by ring]
    exact h₁
  · filter_upwards [hlow.2 t, hupp.2 t, hz t] with x h₁ h₂ hx
    rw [hx, Pi.zero_apply, zero_add, neg_mul, mul_comm, ← neg_mul] at h₁
    rw [hx, Pi.zero_apply, zero_mul, add_zero] at h₂
    exact ⟨h₁, h₂⟩

/-- The initial norm is zero and each restart contracts the preceding terminal norm. -/
private theorem correction_sum_initial_le_terminal {N : ℕ} (L R : Fin N → ℝ)
    (hL : ∀ i, i.val = 0 → L i = 0) (hR : ∀ i, 0 ≤ R i)
    (hstep : ∀ i j, i.val + 1 = j.val → L j ≤ R i) :
    ∑ i, L i ≤ ∑ i, R i := by
  cases N with
  | zero => simp
  | succ N =>
    rw [Fin.sum_univ_succ L, Fin.sum_univ_castSucc R, hL 0 rfl, zero_add]
    exact (Finset.sum_le_sum fun i _ => hstep i.castSucc i.succ rfl).trans
      (le_add_of_nonneg_right (hR _))

open Function in
private theorem correction_sum_integrals_le {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {U : ι → Set α} (hmeas : ∀ i, MeasurableSet (U i))
    (hdisj : Pairwise (Disjoint on U)) {f : α → ℝ} (hf : Integrable f μ)
    (hpos : 0 ≤ᵐ[μ] f) :
    (∑ i, ∫ z in U i, f z ∂μ) ≤ ∫ z, f z ∂μ := by
  rw [← integral_iUnion_fintype hmeas hdisj (fun _ => hf.integrableOn)]
  exact integral_mono_measure Measure.restrict_le_self hpos hf

-- These hypotheses are used in the proof of the quantified conclusion.
set_option linter.unusedVariables false in
/-- Uniform energy in the reference cylinder and both closed traces on each slab. -/
theorem interior_correction_energy {n : ℕ} (hn : 1 ≤ n) (p : Exponent) (ν Λ : ℝ)
    (hν : 0 < ν) (hΛ : 0 < Λ) (D₀ : Set (Space n)) (b T : ℝ)
    (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
      (a : Space n × ℝ → HilbertVec n)
      (ha : MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
      (q : Space n × ℝ → ℝ) (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
      (hq0 : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), q z ≤ 0)
      (O : CorrectionPartition b (b + T) n)
      (hO : closure O.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
      (W : CorrectionSlabs p O) (hW : IsInteriorCorrection p A O a q W),
      (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
        -(z.2 - b) * lpNorm q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ W.value z ∧
          W.value z ≤ 0) ∧
      (essSup (fun t : ℝ => eLpNorm (fun x : Space n => W.value (x,t)) 2 (spatialMeasure D₀) ^ (2 : ℕ))
        (volume.restrict (Ioo b (b + T)))) +
        eLpNorm W.gradient p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^ p.val ≤
        ENNReal.ofReal (C * (lpNorm a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^ p.val +
          T * lpNorm q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ^ (2 : ℕ) *
            (volume (spaceTimeCylinder D₀ b (b + T))).toReal)) ∧
      ∀ i : Fin O.slabCount, ∃ U : HPath D₀ (O.time i.castSucc) (O.time i.succ),
        (∀ t : ClosedTime (O.time i.castSucc) (O.time i.succ),
          (U t : Space n → ℝ) =ᵐ[spatialMeasure D₀] (O.sectionAt i).indicator
            ((W i).path t : Space n → ℝ)) ∧
        ∀ᵐ t ∂timeMeasure (O.time i.castSucc) (O.time i.succ),
          (U.interior t : Space n → ℝ) =ᵐ[spatialMeasure D₀] (fun x => W.value (x, t.val)) := by
  classical
  obtain ⟨κ, K, hκ, hK, hstructure⟩ := exists_shifted_field_structural_bounds (n := n) hn p ν Λ hν hΛ
  refine ⟨1 + (K + 1) / κ, by positivity, ?_⟩
  intro A hA a ha q hq hq0 O hO W hW
  let Q := spaceTimeCylinder D₀ b (b + T)
  let μ := volume.restrict Q
  let M := lpNorm q ∞ μ
  have hM : 0 ≤ M := lpNorm_nonneg
  have hqabs : ∀ᵐ z ∂μ, ‖q z‖ ≤ M := ae_le_lpNorm_exponent_top hq
  have hqbounds : ∀ᵐ z ∂μ, -M ≤ q z ∧ q z ≤ 0 := by
    filter_upwards [hqabs, hq0] with z hab hz
    exact ⟨by linarith only [(neg_le_abs (q z)).trans hab], hz⟩
  obtain ⟨r, _, hr⟩ := hD₀
  have hD₀o : IsOpen D₀ := hr.symm ▸ Analysis.isOpen_euclideanBall r
  have hD₀b : Bornology.IsBounded D₀ := hr.symm ▸ Analysis.isBounded_euclideanBall r
  let I := correctionSlabCylinder O
  let hlt (i : Fin O.slabCount) := O.timeStrict (Fin.castSucc_lt_succ (i := i))
  have hsI (i : Fin O.slabCount) : I i ⊆ Q :=
    (O.slabCylinder_subset_carrier i).trans (subset_closure.trans hO)
  have hμI (i : Fin O.slabCount) : volume.restrict (I i) ≤ μ :=
    Measure.restrict_mono (hsI i) le_rfl
  have hsD (i : Fin O.slabCount) : O.sectionAt i ⊆ D₀ := by
    intro x hx
    have hh := hlt i
    exact (hsI i (show (x,(O.time i.castSucc + O.time i.succ) / 2) ∈ I i from
      ⟨hx, by constructor <;> linarith only [hh]⟩)).1
  have hbD (i : Fin O.slabCount) := hD₀b.subset (hsD i)
  have hmI (i : Fin O.slabCount) : MeasurableSet (I i) :=
    (O.isOpen_sectionAt i).measurableSet.prod measurableSet_Ioo
  have hpair : Pairwise (fun i j => Disjoint (I i) (I j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (correction_slab_interval_unique O hi.2 hj.2)
  have hb (i : Fin O.slabCount) : b ≤ O.time i.castSucc := by
    exact O.bottom_eq.symm.le.trans (O.timeStrict.monotone (Fin.zero_le i.castSucc))
  obtain ⟨hsol, hinitial, hswitch⟩ := (interior_correction_spec p A O a q W).1 hW
  let Bound (i : Fin O.slabCount) :=
    (∀ᵐ z ∂volume.restrict (I i), -(z.2 - b) * M ≤ (W i).value z ∧ (W i).value z ≤ 0) ∧
      ∀ t : ClosedTime (O.time i.castSucc) (O.time i.succ), ∀ᵐ x ∂spatialMeasure (O.sectionAt i),
        -(t.val - b) * M ≤ (W i).path t x ∧ (W i).path t x ≤ 0
  have hBounds : ∀ i, Bound i := by
    suffices h : ∀ k (hk : k < O.slabCount), Bound ⟨k, hk⟩ by
      exact fun i => h i.val i.isLt
    intro k
    induction k with
    | zero =>
      intro hk
      let i : Fin O.slabCount := ⟨0, hk⟩
      apply correction_slab_order hn p ν Λ A (O.isOpen_sectionAt i) (hbD i) (hlt i) a
        (ha.mono_measure (hμI i)) q (W i) (hsol i) b M (hb i) hM (ae_mono (hμI i) hqbounds)
      rw [hinitial i rfl]
      have hbi : O.time i.castSucc = b := O.bottom_eq
      rw [hbi]
      filter_upwards [Lp.coeFn_zero ℝ 2 (spatialMeasure (O.sectionAt i))] with x hx
      simp only [hx, Pi.zero_apply, sub_self, neg_zero, zero_mul, le_refl, and_self]
    | succ k ih =>
      intro hk
      let i : Fin O.slabCount := ⟨k, by omega⟩
      let j : Fin O.slabCount := ⟨k + 1, hk⟩
      apply correction_slab_order hn p ν Λ A (O.isOpen_sectionAt j) (hbD j) (hlt j) a
        (ha.mono_measure (hμI j)) q (W j) (hsol j) b M (hb j) hM (ae_mono (hμI j) hqbounds)
      have hprev := (ih i.isLt).2 (terminalTime (hlt i))
      have htime : O.time i.succ = O.time j.castSucc := congrArg O.time (Fin.ext rfl)
      have hin : ∀ᵐ x ∂spatialMeasure (O.sectionAt j), x ∈ O.sectionAt i →
          -(O.time j.castSucc - b) * M ≤ (W i).path (terminalTime (hlt i)) x ∧
            (W i).path (terminalTime (hlt i)) x ≤ 0 := by
        have hprev' := (ae_restrict_iff' (O.isOpen_sectionAt i).measurableSet).1 hprev
        filter_upwards [ae_mono (show spatialMeasure (O.sectionAt j) ≤ volume from Measure.restrict_le_self) hprev']
          with x hx
        intro hxD
        have hx' := hx hxD
        change -(O.time i.succ - b) * M ≤ (W i).path (terminalTime (hlt i)) x ∧
          (W i).path (terminalTime (hlt i)) x ≤ 0 at hx'
        exact ⟨(congrArg (fun t => -(t - b) * M) htime) ▸ hx'.1, hx'.2⟩
      filter_upwards [hswitch i j rfl, hin] with x hx hxi
      rw [hx]
      by_cases hxi' : x ∈ O.sectionAt i
      · rw [indicator_of_mem hxi']
        exact hxi hxi'
      · rw [indicator_of_notMem hxi']
        exact ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr (hb j))) hM, le_rfl⟩
  have hvalue : ∀ᵐ z ∂μ, -(z.2 - b) * M ≤ W.value z ∧ W.value z ≤ 0 := by
    have hbnd : ∀ᵐ z ∂μ, ∀ i, z ∈ I i →
        -(z.2 - b) * M ≤ (W i).value z ∧ (W i).value z ≤ 0 :=
      ae_all_iff.2 fun i => ae_mono Measure.restrict_le_self
        ((ae_restrict_iff' (hmI i)).1 (hBounds i).1)
    filter_upwards [hbnd, ae_restrict_mem (hD₀o.measurableSet.prod measurableSet_Ioo)] with z hz hzQ
    by_cases hzi : ∃ i, z ∈ I i
    · obtain ⟨i, hi⟩ := hzi
      rw [show W.value z = (W i).value z from
        congrFun (correction_slabs_value_slice W i hi.2) z.1 |>.trans (indicator_of_mem hi.1 _)]
      exact hz i hi
    · have hzero : W.value z = 0 := Finset.sum_eq_zero fun i _ =>
        indicator_of_notMem (fun hi : z ∈ I i => hzi ⟨i, hi⟩) _
      rw [hzero]
      exact ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hzQ.2.1.le)) hM, le_rfl⟩
  refine ⟨hvalue, ?_, ?_⟩
  ·
    have hQfinite : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
      (hD₀b.prod (Metric.isBounded_Ioo b (b + T))).measure_lt_top.ne
    have hnorm : ∀ᵐ z ∂μ, ‖W.value z‖ ≤ T * M := by
      filter_upwards [hvalue, ae_restrict_mem (hD₀o.measurableSet.prod measurableSet_Ioo)] with z hz hzQ
      rw [Real.norm_eq_abs, abs_of_nonpos hz.2]
      have ht : z.2 - b ≤ T := by linarith only [hzQ.2.2]
      exact (by linarith only [hz.1] : -W.value z ≤ (z.2 - b) * M).trans
        (mul_le_mul_of_nonneg_right ht hM)
    have hQvol : (volume Q).toReal = (volume D₀).toReal * T := by
      change ((volume : Measure (Space n)).prod (volume : Measure ℝ)).real
        (D₀ ×ˢ Ioo b (b + T)) = _
      rw [measureReal_prod_prod, measureReal_def, measureReal_def, Real.volume_Ioo,
        add_sub_cancel_left, ENNReal.toReal_ofReal hT.le]
    let B := T * M ^ (2 : ℕ) * (volume Q).toReal
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hsup : essSup (fun t : ℝ => eLpNorm (fun x : Space n => W.value (x,t)) 2
        (spatialMeasure D₀) ^ (2 : ℕ)) (volume.restrict (Ioo b (b + T))) ≤ ENNReal.ofReal B := by
      have hnorm' : ∀ᵐ t ∂volume.restrict (Ioo b (b + T)), ∀ᵐ x ∂spatialMeasure D₀,
          ‖W.value (x,t)‖ ≤ T * M := by
        apply ae_spatial_sections (P := fun z => ‖W.value z‖ ≤ T * M)
        change ∀ᵐ z ∂cylinderMeasure D₀ b (b + T), ‖W.value z‖ ≤ T * M
        rw [correction_cylinder_measure]
        exact hnorm
      have hV : MemLp W.value p.q μ := by
        apply memLp_finsetSum Finset.univ
        intro i _
        refine MemLp.mono_measure Measure.restrict_le_self ?_
        apply (memLp_indicator_iff_restrict (hmI i).nullMeasurableSet).2
        exact correction_cylinder_measure (O.sectionAt i) (O.time i.castSucc) (O.time i.succ) ▸
          (W i).energy.value_memLp
      have hV' : MemLp W.value p.q (cylinderMeasure D₀ b (b + T)) := by
        rw [correction_cylinder_measure]
        exact hV
      apply essSup_le_of_ae_le _
      filter_upwards [hnorm', hV'.aestronglyMeasurable.prodMk_right] with t ht hmeas
      calc
        _ ≤ ((spatialMeasure D₀) univ ^ ((2 : ℝ≥0∞).toReal)⁻¹ *
            ENNReal.ofReal (T * M)) ^ (2 : ℕ) := pow_le_pow_left' (eLpNorm_le_of_ae_bound hmeas ht) 2
        _ = _ := by
          have hpow : (((spatialMeasure D₀) univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹) ^ (2 : ℕ) =
              (spatialMeasure D₀) univ := by
            rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            norm_num
          rw [mul_pow, hpow, ← ENNReal.ofReal_pow (mul_nonneg hT.le hM)]
          change volume.restrict D₀ univ * ENNReal.ofReal ((T * M) ^ (2 : ℕ)) = _
          rw [Measure.restrict_apply_univ, ← ENNReal.ofReal_toReal hD₀b.measure_lt_top.ne,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
          congr 1
          dsimp only [B]
          rw [hQvol]
          ring
    let L (i : Fin O.slabCount) := ‖(W i).path (initialTime (hlt i))‖ ^ (2 : ℕ)
    let R (i : Fin O.slabCount) := ‖(W i).path (terminalTime (hlt i))‖ ^ (2 : ℕ)
    have hrestart : ∑ i, L i ≤ ∑ i, R i := by
      apply correction_sum_initial_le_terminal
      · intro i hi
        simp only [L, hinitial i hi, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      · exact fun i => sq_nonneg _
      · intro i j hij
        have hpath : (W j).path (initialTime (hlt j)) =
            correctionTransfer (O.isOpen_sectionAt i).measurableSet (O.sectionAt j)
              ((W i).path (terminalTime (hlt i))) :=
          Lp.ext ((hswitch i j hij).trans (correction_transfer_ae _ _ _).symm)
        change ‖(W j).path (initialTime (hlt j))‖ ^ (2 : ℕ) ≤ _
        rw [hpath]
        exact pow_le_pow_left₀ (norm_nonneg _) (correction_transfer_norm _ _ _) _
    have hstruct := hstructure A Q a ha
    have hlocal (i : Fin O.slabCount) :
        (R i - L i) / 2 + κ * (∫ z in I i, ‖(W i).gradient z‖ ^ p.val) ≤
          K * (∫ z in I i, ‖a z‖ ^ p.val) + (T * M ^ (2 : ℕ)) * (volume (I i)).toReal := by
      apply correction_slab_budget hn p (ν := ν) (Λ := Λ) A (O.isOpen_sectionAt i) (hbD i) (hlt i) a q
        (ha.mono_measure (hμI i)) (hq.mono_measure (hμI i)) (W i) (hsol i) κ K (T * M ^ (2 : ℕ))
      · filter_upwards [ae_mono (hμI i) hstruct] with z hz
        exact (hz.1 ((W i).gradient z)).2
      · filter_upwards [ae_mono (hμI i) hqabs, ae_mono (hμI i) hq0,
          (hBounds i).1, ae_restrict_mem (hmI i)] with z hqz hqz0 hwz hz
        have htz : z.2 - b ≤ T := by have := (hsI i hz).2.2; linarith only [this]
        have hv : -(W i).value z ≤ T * M :=
          (by linarith only [hwz.1] : -(W i).value z ≤ (z.2 - b) * M).trans
            (mul_le_mul_of_nonneg_right htz hM)
        have hqz' : -q z ≤ M := by simpa only [Real.norm_eq_abs, abs_of_nonpos hqz0] using hqz
        calc
          _ = (-q z) * (-(W i).value z) := by ring
          _ ≤ M * (T * M) := mul_le_mul hqz' hv (neg_nonneg.mpr hwz.2) hM
          _ = _ := by ring
    have hG (i : Fin O.slabCount) : MemLp (W i).gradient p.q (volume.restrict (I i)) :=
      correction_cylinder_measure (O.sectionAt i) (O.time i.castSucc) (O.time i.succ) ▸
        (W i).energy.gradient_memLp
    have hGmem : MemLp W.gradient p.q μ := by
      apply memLp_finsetSum Finset.univ
      exact fun i _ => (((memLp_indicator_iff_restrict (hmI i).nullMeasurableSet).2 (hG i))).mono_measure
        Measure.restrict_le_self
    have hGon (i : Fin O.slabCount) {z : Space n × ℝ} (hz : z ∈ I i) :
        W.gradient z = (W i).gradient z := by
      rw [CorrectionSlabs.gradient, Finset.sum_eq_single i, indicator_of_mem hz]
      · intro j _ hji
        exact indicator_of_notMem (fun hj : z ∈ I j =>
          hji (correction_slab_interval_unique O hj.2 hz.2)) _
      · simp
    have hgint : Integrable (fun z => ‖W.gradient z‖ ^ p.val) μ := by
      simpa only [Exponent.q_toReal] using hGmem.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    have heqG : (∫ z, ‖W.gradient z‖ ^ p.val ∂μ) =
        ∑ i, ∫ z in I i, ‖(W i).gradient z‖ ^ p.val := by
      have hsupp : Function.support (fun z => ‖W.gradient z‖ ^ p.val) ⊆ ⋃ i, I i := by
        intro z hz
        by_contra h
        have hz0 : W.gradient z = 0 := Finset.sum_eq_zero fun i _ =>
          indicator_of_notMem (fun hzi : z ∈ I i => h (mem_iUnion.2 ⟨i, hzi⟩)) _
        exact hz (by simp only [hz0, norm_zero, Real.zero_rpow p.pos.ne'])
      have hset : (∫ z in ⋃ i, I i, ‖W.gradient z‖ ^ p.val ∂μ) =
          ∫ z, ‖W.gradient z‖ ^ p.val ∂μ := by
        refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
          (subset_univ _) (fun z hz => ?_)).symm.trans setIntegral_univ
        by_contra hnz
        exact hz.2 (hsupp hnz)
      rw [← hset, integral_iUnion_fintype hmI hpair (fun _ => hgint.integrableOn)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Measure.restrict_restrict_of_subset (hsI i)]
      exact integral_congr_ae ((ae_restrict_mem (hmI i)).mono fun z hz => by dsimp only; rw [hGon i hz])
    have haint : Integrable (fun z => ‖a z‖ ^ p.val) μ := by
      simpa only [Exponent.q_toReal] using ha.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
    have hre (i : Fin O.slabCount) : μ.restrict (I i) = volume.restrict (I i) :=
      Measure.restrict_restrict_of_subset (hsI i)
    have haSum : (∑ i, ∫ z in I i, ‖a z‖ ^ p.val) ≤ lpNorm a p.q μ ^ p.val := by
      have h := correction_sum_integrals_le hmI hpair haint
        (Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg (a z)) p.val)
      simp_rw [hre] at h
      exact h.trans (by
        rw [← setIntegral_univ]
        exact integral_norm_power_restrict_le p ha univ)
    have hvolSum : (∑ i, (volume (I i)).toReal) ≤ (volume Q).toReal := by
      have h := correction_sum_integrals_le hmI hpair
        (integrable_const (1 : ℝ) : Integrable (fun _ => (1 : ℝ)) μ)
        (Eventually.of_forall fun _ => zero_le_one)
      simp_rw [hre, integral_const, measureReal_def, Measure.restrict_apply_univ,
        smul_eq_mul, mul_one] at h
      change _ ≤ ((volume.restrict Q) univ).toReal at h
      rw [Measure.restrict_apply_univ] at h
      exact h
    let D := lpNorm a p.q μ ^ p.val
    have hD : 0 ≤ D := Real.rpow_nonneg lpNorm_nonneg _
    have hgradBudget : κ * (∫ z, ‖W.gradient z‖ ^ p.val ∂μ) ≤ K * D + B := by
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hlocal i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, div_eq_mul_inv, ← Finset.sum_mul,
        Finset.sum_sub_distrib] at hsum
      rw [heqG]
      have hA := mul_le_mul_of_nonneg_left haSum hK.le
      have hV := mul_le_mul_of_nonneg_left hvolSum (show 0 ≤ T * M ^ (2 : ℕ) by positivity)
      dsimp only [B, D]
      linarith only [hsum, hA, hV, hrestart]
    have hgrad : eLpNorm W.gradient p.q μ ^ p.val ≤ ENNReal.ofReal (((K + 1) / κ) * (D + B)) := by
      have hp : lpNorm W.gradient p.q μ ^ p.val = ∫ z, ‖W.gradient z‖ ^ p.val ∂μ := by
        rw [lpNorm_eq_integral_norm_rpow_toReal p.q_ne_zero p.q_lt_top.ne hGmem.aestronglyMeasurable, p.q_toReal,
          ← Real.rpow_mul (integral_nonneg fun _ => by positivity),
          inv_mul_cancel₀ p.pos.ne', Real.rpow_one]
      rw [← ofReal_lpNorm hGmem, ENNReal.ofReal_rpow_of_nonneg lpNorm_nonneg p.pos.le, hp]
      apply ENNReal.ofReal_le_ofReal
      have hgradBudget' := (le_div_iff₀ hκ).2 (by simpa only [mul_comm] using hgradBudget)
      calc
        _ ≤ (K * D + B) / κ := hgradBudget'
        _ ≤ _ := by
          rw [div_mul_eq_mul_div]
          apply div_le_div_of_nonneg_right _ hκ.le
          nlinarith only [mul_nonneg hK.le hB, hD]
    change _ + eLpNorm W.gradient p.q μ ^ p.val ≤ ENNReal.ofReal ((1 + (K + 1) / κ) * (D + B))
    refine (add_le_add hsup hgrad).trans ?_
    rw [← ENNReal.ofReal_add hB (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [add_mul]
    linarith only [hD]
  · intro i
    let hD := (O.isOpen_sectionAt i).measurableSet
    let U : HPath D₀ (O.time i.castSucc) (O.time i.succ) :=
      ⟨fun t => correctionTransfer hD D₀ ((W i).path t),
        (correction_transfer_continuous hD D₀).comp (W i).path.continuous⟩
    refine ⟨U, fun t => correction_transfer_ae hD D₀ ((W i).path t), ?_⟩
    filter_upwards [(W i).value_eq] with t ht
    rw [correction_slabs_value_slice W i t.property]
    exact (correction_transfer_ae hD D₀ ((W i).path.interior t)).trans
      (correction_indicator_ae hD ht.symm Measure.restrict_le_self)

private theorem correction_difference_norm_sq {n : ℕ} {D : Set (Space n)}
    (u v : ValueLp D) :
    ‖u - v‖ ^ (2 : ℕ) = ∫ x in D, (u x - v x) ^ (2 : ℕ) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with x hx
  rw [Real.inner_apply, hx, Pi.sub_apply, pow_two]

private theorem correction_restarted_difference {n : ℕ} {D E : Set (Space n)}
    (hD : MeasurableSet D) (hE : MeasurableSet E) (u v : ValueLp D) (u' v' : ValueLp E)
    (hu : (u' : Space n → ℝ) =ᵐ[spatialMeasure E] D.indicator (u : Space n → ℝ))
    (hv : (v' : Space n → ℝ) =ᵐ[spatialMeasure E] D.indicator (v : Space n → ℝ)) :
    ‖u' - v'‖ ^ (2 : ℕ) ≤ ‖u - v‖ ^ (2 : ℕ) := by
  let f (x : Space n) := (u x - v x) ^ (2 : ℕ)
  have hind (S : Set (Space n)) (x : Space n) :
      (S.indicator (u : Space n → ℝ) x - S.indicator (v : Space n → ℝ) x) ^ (2 : ℕ) =
        S.indicator f x := by
    by_cases hx : x ∈ S <;> simp [hx, f]
  rw [correction_difference_norm_sq, correction_difference_norm_sq]
  calc
    _ = ∫ x in E, D.indicator f x := by
      apply integral_congr_ae
      filter_upwards [hu, hv] with x hx hy
      rw [hx, hy, hind]
    _ = ∫ x in D, E.indicator f x := by
      rw [integral_indicator hD, integral_indicator hE]
      change (∫ x, f x ∂(volume.restrict E).restrict D) =
        ∫ x, f x ∂(volume.restrict D).restrict E
      rw [Measure.restrict_restrict hD, Measure.restrict_restrict hE, inter_comm D E]
    _ ≤ _ := by
      simpa only [hind] using correction_switch_squared_contraction D E hE u v

private theorem correction_restart_budget {N : ℕ} (L R K : Fin N → ℝ)
    (hL : ∀ i, i.val = 0 → L i = 0) (hK : ∀ i, 0 ≤ K i)
    (hR : ∀ i, R i ≤ L i + K i)
    (hstep : ∀ i j, i.val + 1 = j.val → L j ≤ R i) (i : Fin N) :
    L i + K i ≤ ∑ j, K j := by
  classical
  let prefixSet (k : ℕ) := Finset.univ.filter (fun j : Fin N => j.val < k)
  have hinsert (j : Fin N) : prefixSet (j.val + 1) = insert j (prefixSet j.val) := by
    ext k
    simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  have hsum (j : Fin N) :
      ∑ k ∈ prefixSet (j.val + 1), K k = K j + ∑ k ∈ prefixSet j.val, K k := by
    rw [hinsert, Finset.sum_insert]
    simp [prefixSet]
  have hprefix (k : ℕ) (hk : k < N) : L ⟨k, hk⟩ ≤ ∑ j ∈ prefixSet k, K j := by
    induction k with
    | zero => simp [hL ⟨0, hk⟩ rfl, prefixSet]
    | succ k ih =>
      let j : Fin N := ⟨k, by omega⟩
      have hh := (hstep j ⟨k + 1, hk⟩ rfl).trans (hR j)
      rw [hsum j]
      linarith only [hh, ih j.isLt]
  calc
    L i + K i ≤ ∑ j ∈ prefixSet (i.val + 1), K j := by
      rw [hsum]
      simpa only [add_comm (L i) (K i)] using add_le_add_right (hprefix i.val i.isLt) (K i)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hK j

theorem correction_gradient_norm_bound {n : ℕ} (p : Exponent)
    {μ : Measure (Space n × ℝ)} {g : Space n × ℝ → HilbertVec n}
    (hg : MemLp g p.q μ) {B : ℝ} (hB : 0 ≤ B)
    (h : eLpNorm g p.q μ ^ p.val ≤ ENNReal.ofReal B) :
    lpNorm g p.q μ ≤ B ^ p.val⁻¹ := by
  rw [← ofReal_lpNorm hg, ENNReal.ofReal_rpow_of_nonneg lpNorm_nonneg p.pos.le] at h
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg lpNorm_nonneg _)
    ((ENNReal.ofReal_le_ofReal_iff hB).1 h) (inv_nonneg.mpr p.pos.le)
  rwa [← Real.rpow_mul lpNorm_nonneg, mul_inv_cancel₀ p.pos.ne', Real.rpow_one] at hpow

theorem correction_extended_gradient_memLp {n : ℕ} {p : Exponent} {b c : ℝ}
    {O : CorrectionPartition b c n} (W : CorrectionSlabs p O) :
    MemLp W.gradient p.q volume := by
  apply memLp_finsetSum Finset.univ
  intro i _
  apply (memLp_indicator_iff_restrict
    ((O.isOpen_sectionAt i).measurableSet.prod measurableSet_Ioo).nullMeasurableSet).2
  exact correction_cylinder_measure (O.sectionAt i) (O.time i.castSucc) (O.time i.succ) ▸
    (W i).energy.gradient_memLp

private theorem correction_extended_gradient_on {n : ℕ} {p : Exponent} {b c : ℝ}
    {O : CorrectionPartition b c n} (W : CorrectionSlabs p O) (i : Fin O.slabCount)
    {z : Space n × ℝ} (hz : z ∈ correctionSlabCylinder O i) :
    W.gradient z = (W i).gradient z := by
  classical
  rw [CorrectionSlabs.gradient, Finset.sum_eq_single i, indicator_of_mem hz]
  · intro j _ hji
    exact indicator_of_notMem (fun hj : z ∈ correctionSlabCylinder O j =>
      hji (correction_slab_interval_unique O hj.2 hz.2)) _
  · simp

-- The closure hypothesis is used in the proof of the quantified conclusion.
set_option linter.unusedVariables false in
/-- Uniform squared energy-time stability on a common correction partition. -/
theorem interior_correction_matched_support_stability {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (hν : 0 < ν) (hΛ : 0 < Λ) (D₀ : Set (Space n)) (b T : ℝ)
    (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
    (q : Space n × ℝ → ℝ)
    (hq : MemLp q ∞ (volume.restrict (spaceTimeCylinder D₀ b (b + T))))
    (hq0 : ∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))), q z ≤ 0) (B₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
      (O : CorrectionPartition b (b + T) n)
      (hO : closure O.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
      (a c : Space n × ℝ → HilbertVec n),
      MemLp a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) →
      MemLp c p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) →
      lpNorm a p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) +
        lpNorm c p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ B₀ →
      ∀ (Wₐ Wc : CorrectionSlabs p O),
        IsInteriorCorrection p A O a q Wₐ → IsInteriorCorrection p A O c q Wc →
        (essSup (fun t : ℝ => eLpNorm (fun x : Space n => (Wₐ.value - Wc.value) (x,t))
          2 (spatialMeasure D₀) ^ (2 : ℕ)) (volume.restrict (Ioo b (b + T)))) ≤
        ENNReal.ofReal (C * lpNorm (fun z => shiftedFluxError A a c z (Wc.gradient z))
          p.dual.q (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) := by
  classical
  obtain ⟨C₀, hC₀, henergy⟩ := interior_correction_energy hn p ν Λ hν hΛ D₀ b T hD₀ hT
  let Q := spaceTimeCylinder D₀ b (b + T)
  let μ := volume.restrict Q
  let Bq := T * lpNorm q ∞ μ ^ (2 : ℕ) * (volume Q).toReal
  let B := C₀ * ((max B₀ 0) ^ p.val + Bq)
  have hB : 0 ≤ B := by dsimp [B, Bq]; positivity
  let M := B ^ p.val⁻¹
  have hM : 0 ≤ M := Real.rpow_nonneg hB _
  refine ⟨1 + 4 * M, by positivity, ?_⟩
  intro A hA O hO a c ha hc hab Wₐ Wc hWa hWc
  have hgrad (v : Space n × ℝ → HilbertVec n) (hv : MemLp v p.q μ)
      (hvb : lpNorm v p.q μ ≤ B₀) (W : CorrectionSlabs p O)
      (hW : IsInteriorCorrection p A O v q W) : lpNorm W.gradient p.q μ ≤ M := by
    have h := (henergy A v hv q hq hq0 O hO W hW).2.1
    apply correction_gradient_norm_bound p
      ((correction_extended_gradient_memLp W).mono_measure Measure.restrict_le_self) hB
    refine (le_add_self (a := eLpNorm W.gradient p.q μ ^ p.val)).trans (h.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (add_le_add_left
      (Real.rpow_le_rpow lpNorm_nonneg (hvb.trans (le_max_left B₀ 0)) p.pos.le) Bq) hC₀.le
  let E := fun z => shiftedFluxError A a c z (Wc.gradient z)
  let G := Wₐ.gradient - Wc.gradient
  let F := fun z => ‖E z‖ * ‖G z‖
  have hga : MemLp Wₐ.gradient p.q μ :=
    (correction_extended_gradient_memLp Wₐ).mono_measure Measure.restrict_le_self
  have hgc : MemLp Wc.gradient p.q μ :=
    (correction_extended_gradient_memLp Wc).mono_measure Measure.restrict_le_self
  have hG : MemLp G p.q μ := hga.sub hgc
  have hE : MemLp E p.dual.q μ := memLp_shifted_flux_error p (ν := ν) (Λ := Λ) A
    Measure.restrict_le_self ha hc hgc
  have hGbound : lpNorm G p.q μ ≤ 2 * M := by
    have haB : lpNorm a p.q μ ≤ B₀ := le_trans (le_add_of_nonneg_right lpNorm_nonneg) hab
    have hcB : lpNorm c p.q μ ≤ B₀ := le_trans (le_add_of_nonneg_left lpNorm_nonneg) hab
    calc
      _ ≤ lpNorm Wₐ.gradient p.q μ + lpNorm Wc.gradient p.q μ := lpNorm_sub_le hga p.q_one_lt.le
      _ ≤ _ := by rw [two_mul]; exact add_le_add (hgrad a ha haB Wₐ hWa) (hgrad c hc hcB Wc hWc)
  have := p.holder_conjugate
  have hF : Integrable F μ := hE.norm.integrable_mul hG.norm
  have hF₀ (z : Space n × ℝ) : 0 ≤ F z := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hHolder : (∫ z, F z ∂μ) ≤ lpNorm E p.dual.q μ * lpNorm G p.q μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal p.dual.q_ne_zero p.dual.q_lt_top.ne hE.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal p.q_ne_zero p.q_lt_top.ne hG.aestronglyMeasurable,
      p.dual.q_toReal, p.q_toReal, Exponent.dual_val]
    simpa only [one_div] using integral_mul_norm_le_Lp_mul_Lq p.real_holder_conjugate.symm hE hG
  let I := correctionSlabCylinder O
  let hlt (i : Fin O.slabCount) := O.timeStrict (Fin.castSucc_lt_succ (i := i))
  have hsI (i : Fin O.slabCount) : I i ⊆ Q :=
    (O.slabCylinder_subset_carrier i).trans (subset_closure.trans hO)
  have hμI (i : Fin O.slabCount) : volume.restrict (I i) ≤ μ :=
    Measure.restrict_mono (hsI i) le_rfl
  have hmI (i : Fin O.slabCount) : MeasurableSet (I i) :=
    (O.isOpen_sectionAt i).measurableSet.prod measurableSet_Ioo
  have hpair : Pairwise (fun i j => Disjoint (I i) (I j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (correction_slab_interval_unique O hi.2 hj.2)
  obtain ⟨r, _, hr⟩ := hD₀
  have hDb (i : Fin O.slabCount) : Bornology.IsBounded (O.sectionAt i) := by
    apply (hr.symm ▸ Analysis.isBounded_euclideanBall r : Bornology.IsBounded D₀).subset
    intro x hx
    have hh := hlt i
    exact (hsI i (show (x,(O.time i.castSucc + O.time i.succ) / 2) ∈ I i from
      ⟨hx, by constructor <;> linarith only [hh]⟩)).1
  obtain ⟨hsola, hinita, hswitcha⟩ := (interior_correction_spec p A O a q Wₐ).1 hWa
  obtain ⟨hsolc, hinitc, hswitchc⟩ := (interior_correction_spec p A O c q Wc).1 hWc
  let P (i : Fin O.slabCount) (t : ClosedTime (O.time i.castSucc) (O.time i.succ)) :=
    (Wₐ i).path t - (Wc i).path t
  let L (i : Fin O.slabCount) := ‖P i (initialTime (hlt i))‖ ^ (2 : ℕ)
  let R (i : Fin O.slabCount) := ‖P i (terminalTime (hlt i))‖ ^ (2 : ℕ)
  let K (i : Fin O.slabCount) := 2 * ∫ z in I i, F z
  have hK (i : Fin O.slabCount) : 0 ≤ K i :=
    mul_nonneg zero_le_two (integral_nonneg hF₀)
  have hlocal (i : Fin O.slabCount) (t : ClosedTime (O.time i.castSucc) (O.time i.succ)) :
      ‖P i t‖ ^ (2 : ℕ) ≤ L i + K i := by
    let J := spaceTimeCylinder (O.sectionAt i) (O.time i.castSucc) t.val
    have hJI : J ⊆ I i := fun _ hz => ⟨hz.1, hz.2.1, hz.2.2.trans_le t.property.2⟩
    have hμJ : volume.restrict J ≤ μ := Measure.restrict_mono (hJI.trans (hsI i)) le_rfl
    let f := fun z => inner ℝ (E z) (G z)
    have hf : Integrable f (volume.restrict J) :=
      (integrable_dual_inner p hE hG).mono_measure hμJ
    have hle : -(∫ z in J, f z) ≤ ∫ z in I i, F z := by
      rw [← integral_neg]
      calc
        _ ≤ ∫ z in J, F z :=
          integral_mono hf.neg (hF.mono_measure hμJ) fun z =>
            (neg_le_abs _).trans (by
              simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) (E z) (G z))
        _ ≤ _ := integral_mono_measure (Measure.restrict_mono hJI le_rfl)
          (Eventually.of_forall hF₀) (hF.mono_measure (hμI i))
    have htest := matched_correction_slab_difference_test hn p ν Λ A (O.sectionAt i)
      (O.isOpen_sectionAt i) (hDb i) _ _ (hlt i) a c
      (ha.mono_measure (hμI i)) (hc.mono_measure (hμI i)) q (hq.mono_measure (hμI i))
      (Wₐ i) (Wc i) (hsola i) (hsolc i) t
    have heq : (∫ z in J, inner ℝ (shiftedFluxError A a c z ((Wc i).gradient z))
        ((Wₐ i).gradient z - (Wc i).gradient z)) = ∫ z in J, f z := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem ((O.isOpen_sectionAt i).measurableSet.prod
        measurableSet_Ioo : MeasurableSet J)] with z hz
      simp only [f, E, G, Pi.sub_apply, correction_extended_gradient_on Wₐ i (hJI hz),
        correction_extended_gradient_on Wc i (hJI hz)]
    have htest' : (‖P i t‖ ^ (2 : ℕ) - L i) / 2 ≤ -(∫ z in J, f z) := by
      dsimp only at htest
      rw [← heq]
      linarith only [htest.1, htest.2.1]
    dsimp only [K]
    linarith only [htest', hle]
  have hstart (i : Fin O.slabCount) (hi : i.val = 0) : L i = 0 := by
    simp [L, P, hinita i hi, hinitc i hi]
  have hstep (i j : Fin O.slabCount) (hij : i.val + 1 = j.val) : L j ≤ R i :=
    correction_restarted_difference (O.isOpen_sectionAt i).measurableSet
      (O.isOpen_sectionAt j).measurableSet _ _ _ _ (hswitcha i j hij) (hswitchc i j hij)
  have htotal : (∑ i, K i) ≤ (1 + 4 * M) * lpNorm E p.dual.q μ := by
    have hsum := correction_sum_integrals_le hmI hpair hF (Eventually.of_forall hF₀)
    have hre (i : Fin O.slabCount) : μ.restrict (I i) = volume.restrict (I i) :=
      Measure.restrict_restrict_of_subset (hsI i)
    simp_rw [hre] at hsum
    have hmul := mul_le_mul_of_nonneg_left hGbound (lpNorm_nonneg (f := E) (μ := μ) (p := p.dual.q))
    have hE₀ : 0 ≤ lpNorm E p.dual.q μ := lpNorm_nonneg
    simp only [K, ← Finset.mul_sum]
    nlinarith only [hsum, hHolder, hmul, hE₀]
  let S (t : ℝ) := eLpNorm (fun x : Space n => (Wₐ.value - Wc.value) (x,t))
    2 (spatialMeasure D₀) ^ (2 : ℕ)
  let bound := ENNReal.ofReal ((1 + 4 * M) * lpNorm E p.dual.q μ)
  have hslice (i : Fin O.slabCount) :
      ∀ᵐ t ∂timeMeasure (O.time i.castSucc) (O.time i.succ), S t.val ≤ bound := by
    filter_upwards [(Wₐ i).value_eq, (Wc i).value_eq] with t haₜ hcₜ
    let u : ValueLp (O.sectionAt i) := (Wₐ i).path.interior t
    let v : ValueLp (O.sectionAt i) := (Wc i).path.interior t
    have hcoe : (fun x : Space n => (Wₐ.value - Wc.value) (x,t.val)) =ᵐ[spatialMeasure D₀]
        (O.sectionAt i).indicator ((u - v : ValueLp (O.sectionAt i)) : Space n → ℝ) := by
      change (fun x => Wₐ.value (x,t.val)) - (fun x => Wc.value (x,t.val)) =ᵐ[spatialMeasure D₀] _
      have h := (haₜ.sub hcₜ).trans (Lp.coeFn_sub u v).symm
      have hind := correction_indicator_ae (O.isOpen_sectionAt i).measurableSet h
        (ν := spatialMeasure D₀) Measure.restrict_le_self
      rw [correction_slabs_value_slice Wₐ i t.property, correction_slabs_value_slice Wc i t.property]
      filter_upwards [hind] with x hx
      simp only [Pi.sub_apply]
      exact (congrFun (Set.indicator_sub (O.sectionAt i) (fun y => (Wₐ i).value (y,t.val))
        (fun y => (Wc i).value (y,t.val))) x).symm.trans hx
    have hnorm : eLpNorm (fun x : Space n => (Wₐ.value - Wc.value) (x,t.val)) 2 (spatialMeasure D₀) ≤
        ENNReal.ofReal ‖u - v‖ := by
      rw [eLpNorm_congr_ae hcoe, ofReal_norm, Lp.enorm_def]
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq
        (eLpNorm_indicator_eq_eLpNorm_restrict (O.isOpen_sectionAt i).measurableSet.nullMeasurableSet)
    calc
      S t.val ≤ (ENNReal.ofReal ‖u - v‖) ^ (2 : ℕ) := pow_le_pow_left' hnorm _
      _ ≤ bound := by
        rw [← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((hlocal i ⟨t.val, ⟨t.property.1.le, t.property.2.le⟩⟩).trans
          ((correction_restart_budget L R K hstart hK
            (fun j => hlocal j (terminalTime (hlt j))) hstep i).trans htotal))
  have hgood : ∀ᵐ t ∂(volume : Measure ℝ), ∀ i : Fin O.slabCount,
      t ∈ Ioo (O.time i.castSucc) (O.time i.succ) → S t ≤ bound :=
    ae_all_iff.2 fun i => (ae_restrict_iff' measurableSet_Ioo).1 (ae_timeMeasure_iff.1 (hslice i))
  apply essSup_le_of_ae_le _
  filter_upwards [ae_mono (μ := volume.restrict (Ioo b (b + T))) Measure.restrict_le_self hgood] with t ht
  change S t ≤ bound
  by_cases h : ∃ i : Fin O.slabCount, t ∈ Ioo (O.time i.castSucc) (O.time i.succ)
  · obtain ⟨i, hi⟩ := h
    exact ht i hi
  · have hzero (W : CorrectionSlabs p O) (x : Space n) : W.value (x,t) = 0 :=
      Finset.sum_eq_zero fun i _ => indicator_of_notMem
        (fun hi : (x,t) ∈ I i => h ⟨i, hi.2⟩) _
    simp [S, Pi.sub_apply, hzero]

/-- Oddness reflects the weak inequality and equation for opposite shifted backgrounds. -/
private theorem correction_reflect_weak {n : ℕ} (p : Exponent) (ν Λ : ℝ)
    (A : StructureOperator n) [IsResolutivityStructure p ν Λ A]
    (a : Space n × ℝ → HilbertVec n) (h : ℝ) (U : Set (Space n × ℝ))
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) :
    (PParabolic.Coefficient.IsWeakSupersolutionWith p (shiftedField A (-a)) U u G
        (fun _ => -h) →
      PParabolic.Coefficient.IsWeakSubsolutionWith p (shiftedField A a) U (-u) (-G)
        (fun _ => h)) ∧
    (PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A (-a)) U u G
        (fun _ => -h) →
      PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A a) U (-u) (-G)
        (fun _ => h)) := by
  have hpair (φ : Space n × ℝ → ℝ) :
      weakIntegrand (shiftedField A a) (-u) (-G) φ =ᵐ[volume.restrict U]
        -(weakIntegrand (shiftedField A (-a)) u G φ) := by
    filter_upwards [ae_restrict_of_ae (s := U)
      (IsPStructure.odd (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hz
    have hflux : shiftedField A a z (-G z) = -shiftedField A (-a) z (G z) := by
      change A z (a z + -G z) - A z (a z) = -(A z (-a z + G z) - A z (-a z))
      rw [show a z + -G z = -(-a z + G z) by abel, hz, hz]
      abel
    simp only [weakIntegrand, hflux, Pi.neg_apply, neg_neg, inner_neg_left]
    ring
  have hdata (hd : WeakData p (shiftedField A (-a)) U u G (fun _ => -h)) :
      WeakData p (shiftedField A a) U (-u) (-G) (fun _ => h) :=
    ⟨hd.isOpen, Equation.Internal.Comparison.localBochnerSobolev_neg hd.localBochnerSobolev,
      Equation.Internal.Comparison.coherentSpatialGradient_neg hd.coherent,
      fun φ => (hd.integrableTests φ).neg.congr (hpair φ.val).symm,
      by simpa only [Pi.neg_def, neg_neg] using hd.source_memLp.neg⟩
  constructor
  · intro hs
    refine ⟨hdata hs.1, ?_⟩
    intro φ hφ
    rw [integral_congr_ae (hpair φ.val)]
    simpa only [Pi.neg_apply, neg_mul, integral_neg, neg_neg] using neg_le_neg (hs.2 φ hφ)
  · intro hs
    refine ⟨hdata hs.1, ?_⟩
    intro φ
    rw [integral_congr_ae (hpair φ.val)]
    simpa only [Pi.neg_apply, neg_mul, integral_neg, neg_neg] using congrArg Neg.neg (hs.2 φ)

set_option linter.unusedVariables false in
/-- The positive corrections
are obtained by reflecting one family of successive slab corrections. -/
theorem exists_positive_interior_corrections {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (A : StructureOperator n) [IsResolutivityStructure p ν Λ A] (D₀ : Set (Space n))
    (b T : ℝ) (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T)
    (aF : Space n × ℝ → HilbertVec n)
    (haF : MemLp aF p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T)))) (h : ℝ)
    (hh : 0 < h) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Θ : PerronDomain n)
    (hΘ : closure Θ.carrier ⊆ (spaceTimeCylinder D₀ b (b + T)))
    (O : ℕ → CorrectionPartition b (b + T) n) (hO : ∀ j, closure (O j).carrier ⊆ Θ.carrier)
    (hmono : Monotone (fun j => (O j).carrier)) (hex : (⋃ j, (O j).carrier) = Θ.carrier),
    ∃ W : (j : ℕ) → CorrectionSlabs p (O j),
      (∀ j, IsInteriorCorrection p A (O j) (-aF) (fun _ => -h) (W j)) ∧
      let Hj := fun j => -(W j).value; let Gj := fun j => -(W j).gradient;
      (∀ j, PParabolic.Coefficient.IsWeakSubsolutionWith p (shiftedField A aF)
        (spaceTimeCylinder D₀ b (b + T)) (Hj j) (Gj j) (fun _ => h) ∧
        PParabolic.Coefficient.IsWeakSolutionWith p (shiftedField A aF) (O j).carrier
          (Hj j) (Gj j) (fun _ => h) ∧
        ((Hj j) =ᵐ[volume.restrict ((spaceTimeCylinder D₀ b (b + T)) \ (O j).carrier)] 0) ∧
        (∀ᵐ z ∂(volume.restrict (spaceTimeCylinder D₀ b (b + T))),
          0 ≤ Hj j z ∧ Hj j z ≤ h * (z.2 - b)) ∧
        Hj j ≤ᵐ[(volume.restrict (spaceTimeCylinder D₀ b (b + T)))] Hj (j + 1)) ∧
      ∀ i, MemLp (Gj i) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ∧
        lpNorm (Gj i) p.q (volume.restrict (spaceTimeCylinder D₀ b (b + T))) ≤ C := by
  classical
  let Q := spaceTimeCylinder D₀ b (b + T)
  let μ := volume.restrict Q
  let q : Space n × ℝ → ℝ := fun _ => -h
  have hq : MemLp q ∞ μ := memLp_top_const _
  have hq0 : ∀ᵐ z ∂μ, q z ≤ 0 := Eventually.of_forall fun _ => neg_nonpos.mpr hh.le
  have hM : lpNorm q ∞ μ ≤ h := by
    by_cases hμ : μ = 0
    · simpa only [hμ, lpNorm_measure_zero] using hh.le
    · rw [show q = (fun _ => -h) from rfl, lpNorm_const (by simp) hμ]
      simp only [ENNReal.toReal_top, inv_zero, Real.rpow_zero, mul_one, norm_neg,
        Real.norm_eq_abs, abs_of_nonneg hh.le, le_refl]
  have hA := (inferInstance : IsResolutivityStructure p ν Λ A)
  obtain ⟨C₀, hC₀, henergy⟩ := interior_correction_energy hn p ν Λ hA.ν_pos hA.Λ_pos D₀ b T hD₀ hT
  let B := C₀ * (lpNorm (-aF) p.q μ ^ p.val + T * lpNorm q ∞ μ ^ (2 : ℕ) * (volume Q).toReal)
  have hB : 0 ≤ B := mul_nonneg hC₀.le (add_nonneg (Real.rpow_nonneg lpNorm_nonneg _)
    (mul_nonneg (mul_nonneg hT.le (sq_nonneg _)) ENNReal.toReal_nonneg))
  refine ⟨B ^ p.val⁻¹, Real.rpow_nonneg hB _, ?_⟩
  intro Θ hΘ O hO hmono hex
  have hOQ (j : ℕ) : closure (O j).carrier ⊆ Q :=
    (hO j).trans (subset_closure.trans hΘ)
  choose W hW hzero using fun j =>
    exists_interior_correction hn p ν Λ A D₀ b T hD₀ hT (O j) (hOQ j)
      (-aF) haF.neg q hq hq0
  obtain ⟨hext, horder⟩ := interior_correction_zero_extension hn p ν Λ A D₀ b T hD₀ hT
    (-aF) haF.neg q hq hq0
  have hE (j : ℕ) := henergy A (-aF) haF.neg q hq hq0 (O j) (hOQ j) (W j) (hW j)
  refine ⟨W, hW, ?_, ?_⟩
  · intro j
    obtain ⟨hsuper, hsol⟩ := hext (O j) (hOQ j) (W j) (hW j)
    have hmonoW := horder (O j) (O (j + 1)) (hmono (Nat.le_succ j))
      (hOQ j) (hOQ (j + 1)) (W j) (W (j + 1)) (hW j) (hW (j + 1))
    refine ⟨(correction_reflect_weak p ν Λ A aF h Q (W j).value (W j).gradient).1 hsuper,
      (correction_reflect_weak p ν Λ A aF h (O j).carrier (W j).value (W j).gradient).2 hsol,
      ?_, ?_, ?_⟩
    · filter_upwards [hzero j] with z hz
      simp only [Pi.neg_apply, hz, Pi.zero_apply, neg_zero]
    · have htime : ∀ᵐ z ∂μ, z ∈ Q :=
        ae_restrict_mem ((show IsOpen D₀ from by
          obtain ⟨r, _, rfl⟩ := hD₀
          exact Analysis.isOpen_euclideanBall r).measurableSet.prod measurableSet_Ioo)
      filter_upwards [(hE j).1, htime] with z hz hzQ
      refine ⟨neg_nonneg.mpr hz.2, ?_⟩
      calc
        -(W j).value z ≤ (z.2 - b) * lpNorm q ∞ μ := by
          simpa only [neg_mul, neg_neg] using neg_le_neg hz.1
        _ ≤ h * (z.2 - b) := by
          rw [mul_comm h]
          exact mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr hzQ.2.1.le)
    · filter_upwards [hmonoW] with z hz using neg_le_neg hz
  · intro i
    have hg : MemLp (W i).gradient p.q μ :=
      (correction_extended_gradient_memLp (W i)).mono_measure Measure.restrict_le_self
    refine ⟨hg.neg, ?_⟩
    rw [lpNorm_neg]
    apply correction_gradient_norm_bound p hg hB
    exact (le_add_self (a := eLpNorm (W i).gradient p.q μ ^ p.val)).trans (hE i).2.1

end PParabolic.Coefficient.Internal
