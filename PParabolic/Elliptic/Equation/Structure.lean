/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Operator.Euler.FluxPairing
public import PParabolic.Existence.Rothe.Variational.EulerEnergy
public import PParabolic.Equation.Operator.Euler.FluxCalculus
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Comparison.DifferenceEnergy.PowerCalculus
public import PParabolic.Equation.Operator.Flux.HolderHelper
public import PParabolic.Existence.Resolutivity.Flux.HolderAndDegenerate
public import PParabolic.Equation.Evolution.TruncationDissipativity
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener


/-!
# Structure classes for `u_t - div 𝒜(x, t, ∇u) = 0`

A field `𝒜 : Space n × ℝ → ℝⁿ → ℝⁿ` depends on the space-time point and the gradient, not on the
solution value. The classes record the structural assumptions of the manuscript.

* `IsPStructure p ν Λ 𝒜`: Carathéodory (measurable in `z`, continuous in `ξ`), and for almost
  every `z` and all `ξ, η`:
  `𝒜(z,ξ)·ξ ≥ ν|ξ|^p`, `|𝒜(z,ξ)| ≤ Λ|ξ|^{p-1}`, strict monotonicity and oddness
  (eqs. coefficient-growth and coefficient-symmetry).
* `IsWienerStructure p ν Λ ν₁ 𝒜`: in addition, for `p > 2`,
  `(𝒜(z,ξ) - 𝒜(z,η))·(ξ - η) ≥ ν₁|ξ - η|^p` (eq. coefficient-monotonicity). These are the
  assumptions of the Wiener criteria with measurable coefficients, used with `n ≥ 2`,
  `p > 2n/(n+1)` and `p ≠ 2`.
* `IsResolutivityStructure p ν Λ 𝒜`: in addition, uniform continuity in the gradient,
  `|𝒜(z,ξ) - 𝒜(z,η)| ≤ ε(|ξ| + |η|)^{p-1} + C_ε|ξ - η|^{p-1}`
  (eq. resol-coefficient-continuity). These are the assumptions of resolutivity with
  measurable coefficients, used with `n ≥ 1` and `1 < p < ∞`.

Instances: the `p`-Laplacian `pLaplace p`, with `ν = Λ = 1` and `ν₁ = 2^{2-p}`, and
`weightedPLaplace p b = b(z)|ξ|^{p-2}ξ` for measurable `ν ≤ b ≤ Λ`.

The theorems of the library are still stated for the `p`-Laplacian; these classes fix the
interface for the coefficient versions.
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Wiener

variable {n : ℕ}

/-- A field `𝒜(z, ξ)` of a divergence-form parabolic equation, independent of the solution
value. -/
abbrev _root_.PParabolic.StructureOperator (n : ℕ) := PParabolic.Space n × ℝ → PParabolic.HilbertVec n → PParabolic.HilbertVec n

/-- The basic `p`-growth structure shared by the Wiener and resolutivity theories. -/
class _root_.PParabolic.IsPStructure (p : PParabolic.Exponent) (ν Λ : ℝ) (𝒜 : PParabolic.StructureOperator n) : Prop where
  ν_pos : 0 < ν
  Λ_pos : 0 < Λ
  measurable : ∀ ξ, Measurable fun z => 𝒜 z ξ
  continuous : ∀ᵐ z, Continuous (𝒜 z)
  coercive : ∀ᵐ z, ∀ ξ, ν * ‖ξ‖ ^ p.val ≤ inner ℝ (𝒜 z ξ) ξ
  growth : ∀ᵐ z, ∀ ξ, ‖𝒜 z ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1)
  strictMono : ∀ᵐ z, ∀ ξ η, ξ ≠ η → 0 < inner ℝ (𝒜 z ξ - 𝒜 z η) (ξ - η)
  odd : ∀ᵐ z, ∀ ξ, 𝒜 z (-ξ) = -𝒜 z ξ

/-- The structure of the Wiener criteria with measurable coefficients: uniform monotonicity
with constant `ν₁` in the degenerate range `p > 2`. -/
class _root_.PParabolic.IsWienerStructure (p : PParabolic.Exponent) (ν Λ ν₁ : ℝ) (𝒜 : PParabolic.StructureOperator n) : Prop
    extends PParabolic.IsPStructure p ν Λ 𝒜 where
  ν₁_pos : 0 < ν₁
  uniformMono : 2 < p.val →
    ∀ᵐ z, ∀ ξ η, ν₁ * ‖ξ - η‖ ^ p.val ≤ inner ℝ (𝒜 z ξ - 𝒜 z η) (ξ - η)

/-- The structure of resolutivity with measurable coefficients: uniform continuity in the
gradient variable. -/
class _root_.PParabolic.IsResolutivityStructure (p : PParabolic.Exponent) (ν Λ : ℝ) (𝒜 : PParabolic.StructureOperator n) : Prop
    extends PParabolic.IsPStructure p ν Λ 𝒜 where
  uniformContinuous : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ᵐ z, ∀ ξ η,
    ‖𝒜 z ξ - 𝒜 z η‖ ≤ ε * (‖ξ‖ + ‖η‖) ^ (p.val - 1) + C * ‖ξ - η‖ ^ (p.val - 1)

/-! ### The `p`-Laplacian -/

/-- The `p`-Laplacian field `|ξ|^{p-2}ξ`. -/
def _root_.PParabolic.pLaplace (p : PParabolic.Exponent) : PParabolic.StructureOperator n := fun _ ξ => PParabolic.Equation.pFlux p ξ

theorem _root_.PParabolic.Elliptic.Internal.pFlux_strictMono (p : PParabolic.Exponent) (ξ η : PParabolic.HilbertVec n) (h : ξ ≠ η) :
    0 < inner ℝ (PParabolic.Equation.pFlux p ξ - PParabolic.Equation.pFlux p η) (ξ - η) :=
  lt_of_le_of_ne (PParabolic.Equation.Internal.pFlux_monotone p ξ η)
    (fun h0 => h (PParabolic.Elliptic.Internal.Comparison.eq_of_pFlux_pairing_zero p ξ η h0.symm))

/-- For `x, s ≥ 0` and `q ≥ 0`, the product `K x s^q` is split into an `ε s^{q+1}` part and a
`x^{q+1}` part. -/
theorem _root_.PParabolic.Elliptic.Internal.mul_rpow_le_eps_add {K ε x s q : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) (hx : 0 ≤ x)
    (hs : 0 ≤ s) (hq : 0 ≤ q) :
    K * x * s ^ q ≤ ε * s ^ (q + 1) + K * (K / ε) ^ q * x ^ (q + 1) := by
  rcases le_or_gt (K * x) (ε * s) with h | h
  · have hsq : 0 ≤ s ^ q := Real.rpow_nonneg hs q
    have h1 : K * x * s ^ q ≤ ε * s * s ^ q := mul_le_mul_of_nonneg_right h hsq
    have h2 : ε * s * s ^ q = ε * s ^ (q + 1) := by
      rcases hs.eq_or_lt with h0 | h0
      · subst h0
        rw [show (0 : ℝ) ^ (q + 1) = 0 from Real.zero_rpow (by linarith)]; ring
      · rw [Real.rpow_add h0, Real.rpow_one]; ring
    have h3 : 0 ≤ K * (K / ε) ^ q * x ^ (q + 1) :=
      mul_nonneg (mul_nonneg hK (Real.rpow_nonneg (div_nonneg hK hε.le) q))
        (Real.rpow_nonneg hx _)
    linarith
  · have hsx : s ≤ K / ε * x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
    have hxpos : 0 < x := by
      by_contra hx0
      have : x = 0 := le_antisymm (not_lt.mp hx0) hx
      subst this
      rw [mul_zero] at h
      linarith [mul_nonneg hε.le hs]
    have h1 : s ^ q ≤ (K / ε * x) ^ q := Real.rpow_le_rpow hs hsx hq
    have h2 : (K / ε * x) ^ q = (K / ε) ^ q * x ^ q :=
      Real.mul_rpow (div_nonneg hK hε.le) hx
    have h3 : x * x ^ q = x ^ (q + 1) := by
      rw [Real.rpow_add hxpos, Real.rpow_one]; ring
    have h4 : K * x * s ^ q ≤ K * (K / ε) ^ q * x ^ (q + 1) := by
      calc K * x * s ^ q ≤ K * x * ((K / ε) ^ q * x ^ q) := by
            rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hK hx)
        _ = K * (K / ε) ^ q * (x * x ^ q) := by ring
        _ = K * (K / ε) ^ q * x ^ (q + 1) := by rw [h3]
    have h5 : 0 ≤ ε * s ^ (q + 1) := mul_nonneg hε.le (Real.rpow_nonneg hs _)
    linarith

/-- Uniform continuity of the `p`-Laplacian flux in the form of
eq. resol-coefficient-continuity. -/
theorem _root_.PParabolic.Elliptic.Internal.pFlux_uniform_continuity (p : PParabolic.Exponent) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ ξ η : PParabolic.HilbertVec n,
      ‖PParabolic.Equation.pFlux p ξ - PParabolic.Equation.pFlux p η‖ ≤ ε * (‖ξ‖ + ‖η‖) ^ (p.val - 1) + C * ‖ξ - η‖ ^ (p.val - 1) := by
  rcases le_or_gt p.val 2 with hp | hp
  · refine ⟨2 ^ (2 - p.val), fun ξ η => ?_⟩
    have h := PParabolic.Equation.Internal.pFlux_holder p hp ξ η
    have : 0 ≤ ε * (‖ξ‖ + ‖η‖) ^ (p.val - 1) :=
      mul_nonneg hε.le (Real.rpow_nonneg (by positivity) _)
    linarith
  · set K : ℝ := 2 * (p.val - 1) * 2 ^ (p.val - 2)
    have hK : 0 ≤ K := by
      have : 0 ≤ p.val - 1 := by linarith
      positivity
    refine ⟨1 + K * (K / ε) ^ (p.val - 2), fun ξ η => ?_⟩
    set x := ‖ξ - η‖
    set s := ‖ξ‖ + ‖η‖
    have hx : 0 ≤ x := norm_nonneg _
    have hs : 0 ≤ s := by positivity
    have hxs : x ≤ s := norm_sub_le ξ η
    have hq : 0 ≤ p.val - 2 := by linarith
    -- the increment bound with `a = 0`, `b = η` and increment `ξ - η`
    have hinc := PParabolic.Existence.Internal.Resolutivity.pFlux_increment_difference p hp.le 0 η (ξ - η)
    simp only [zero_add, add_sub_cancel, PParabolic.Equation.Internal.pFlux_zero, add_zero, norm_zero] at hinc
    have hsplit : ‖PParabolic.Equation.pFlux p ξ - PParabolic.Equation.pFlux p η‖ ≤
        ‖PParabolic.Equation.pFlux p (ξ - η)‖ + 2 * (p.val - 1) * x * (‖η‖ + x) ^ (p.val - 2) := by
      calc ‖PParabolic.Equation.pFlux p ξ - PParabolic.Equation.pFlux p η‖
          = ‖(PParabolic.Equation.pFlux p ξ - PParabolic.Equation.pFlux p η - PParabolic.Equation.pFlux p (ξ - η)) + PParabolic.Equation.pFlux p (ξ - η)‖ := by
            congr 1; abel
        _ ≤ ‖PParabolic.Equation.pFlux p ξ - PParabolic.Equation.pFlux p η - PParabolic.Equation.pFlux p (ξ - η)‖ + ‖PParabolic.Equation.pFlux p (ξ - η)‖ := norm_add_le _ _
        _ ≤ 2 * (p.val - 1) * x * (‖η‖ + x) ^ (p.val - 2) + ‖PParabolic.Equation.pFlux p (ξ - η)‖ := by
            gcongr
        _ = _ := by ring
    have hηx : ‖η‖ + x ≤ 2 * s := by
      have : ‖η‖ ≤ s := by simp only [s]; linarith [norm_nonneg ξ]
      linarith
    have hpow : (‖η‖ + x) ^ (p.val - 2) ≤ 2 ^ (p.val - 2) * s ^ (p.val - 2) := by
      calc (‖η‖ + x) ^ (p.val - 2) ≤ (2 * s) ^ (p.val - 2) :=
            Real.rpow_le_rpow (by positivity) hηx hq
        _ = 2 ^ (p.val - 2) * s ^ (p.val - 2) := Real.mul_rpow (by norm_num) hs
    have hmid : 2 * (p.val - 1) * x * (‖η‖ + x) ^ (p.val - 2) ≤ K * x * s ^ (p.val - 2) := by
      have h0 : 0 ≤ 2 * (p.val - 1) * x := by
        have : 0 ≤ p.val - 1 := by linarith
        positivity
      calc 2 * (p.val - 1) * x * (‖η‖ + x) ^ (p.val - 2)
          ≤ 2 * (p.val - 1) * x * (2 ^ (p.val - 2) * s ^ (p.val - 2)) :=
            mul_le_mul_of_nonneg_left hpow h0
        _ = K * x * s ^ (p.val - 2) := by simp only [K]; ring
    have hyoung := PParabolic.Elliptic.Internal.mul_rpow_le_eps_add (q := p.val - 2) hK hε hx hs hq
    have hexp : p.val - 2 + 1 = p.val - 1 := by ring
    rw [hexp] at hyoung
    have hnorm : ‖PParabolic.Equation.pFlux p (ξ - η)‖ = x ^ (p.val - 1) := PParabolic.Equation.Internal.norm_pFlux p (ξ - η)
    have : (1 + K * (K / ε) ^ (p.val - 2)) * x ^ (p.val - 1) =
        x ^ (p.val - 1) + K * (K / ε) ^ (p.val - 2) * x ^ (p.val - 1) := by ring
    linarith

instance _root_.PParabolic.Elliptic.Internal.isPStructure_pLaplace (p : PParabolic.Exponent) : PParabolic.IsPStructure p 1 1 (PParabolic.pLaplace (n := n) p) where
  ν_pos := one_pos
  Λ_pos := one_pos
  measurable _ := measurable_const
  continuous := Filter.Eventually.of_forall fun _ => PParabolic.Equation.Internal.continuous_pFlux p
  coercive := Filter.Eventually.of_forall fun _ ξ => by
    simp only [PParabolic.pLaplace, one_mul, PParabolic.Existence.Internal.inner_pFlux_self, le_refl]
  growth := Filter.Eventually.of_forall fun _ ξ => by
    simp only [PParabolic.pLaplace, one_mul, PParabolic.Equation.Internal.norm_pFlux, le_refl]
  strictMono := Filter.Eventually.of_forall fun _ ξ η h => PParabolic.Elliptic.Internal.pFlux_strictMono p ξ η h
  odd := Filter.Eventually.of_forall fun _ ξ => PParabolic.Equation.Internal.Evolution.pFlux_neg p ξ

instance _root_.PParabolic.Elliptic.Internal.isWienerStructure_pLaplace (p : PParabolic.Exponent) :
    PParabolic.IsWienerStructure p 1 1 ((2 : ℝ) ^ (2 - p.val)) (PParabolic.pLaplace (n := n) p) where
  ν₁_pos := by positivity
  uniformMono hp := Filter.Eventually.of_forall fun _ ξ η =>
    PParabolic.Equation.Internal.Necessity.pFlux_sharp_monotonicity p hp n ξ η

instance _root_.PParabolic.Elliptic.Internal.isResolutivityStructure_pLaplace (p : PParabolic.Exponent) :
    PParabolic.IsResolutivityStructure p 1 1 (PParabolic.pLaplace (n := n) p) where
  uniformContinuous ε hε := by
    obtain ⟨C, hC⟩ := PParabolic.Elliptic.Internal.pFlux_uniform_continuity (n := n) p ε hε
    exact ⟨C, Filter.Eventually.of_forall fun _ ξ η => hC ξ η⟩

/-! ### Measurable coefficients times the `p`-Laplacian -/

/-- The field `b(z)|ξ|^{p-2}ξ`. -/
def _root_.PParabolic.Elliptic.Internal.weightedPLaplace (p : PParabolic.Exponent) (b : PParabolic.Space n × ℝ → ℝ) : PParabolic.StructureOperator n :=
  fun z ξ => b z • PParabolic.Equation.pFlux p ξ

variable {p : PParabolic.Exponent} {b : PParabolic.Space n × ℝ → ℝ} {ν Λ : ℝ}

theorem _root_.PParabolic.Elliptic.Internal.isPStructure_weightedPLaplace (hb : Measurable b) (hν : 0 < ν)
    (hbν : ∀ z, ν ≤ b z) (hbΛ : ∀ z, b z ≤ Λ) :
    PParabolic.IsPStructure p ν Λ (PParabolic.Elliptic.Internal.weightedPLaplace p b) where
  ν_pos := hν
  Λ_pos := hν.trans_le ((hbν 0).trans (hbΛ 0))
  measurable ξ := hb.smul_const _
  continuous := Filter.Eventually.of_forall fun z => (PParabolic.Equation.Internal.continuous_pFlux p).const_smul (b z)
  coercive := Filter.Eventually.of_forall fun z ξ => by
    simp only [PParabolic.Elliptic.Internal.weightedPLaplace, real_inner_smul_left, PParabolic.Existence.Internal.inner_pFlux_self]
    exact mul_le_mul_of_nonneg_right (hbν z) (Real.rpow_nonneg (norm_nonneg _) _)
  growth := Filter.Eventually.of_forall fun z ξ => by
    simp only [PParabolic.Elliptic.Internal.weightedPLaplace, norm_smul, PParabolic.Equation.Internal.norm_pFlux, Real.norm_eq_abs,
      abs_of_pos (hν.trans_le (hbν z))]
    exact mul_le_mul_of_nonneg_right (hbΛ z) (Real.rpow_nonneg (norm_nonneg _) _)
  strictMono := Filter.Eventually.of_forall fun z ξ η h => by
    simp only [PParabolic.Elliptic.Internal.weightedPLaplace, ← smul_sub, real_inner_smul_left]
    exact mul_pos (hν.trans_le (hbν z)) (PParabolic.Elliptic.Internal.pFlux_strictMono p ξ η h)
  odd := Filter.Eventually.of_forall fun z ξ => by
    simp only [PParabolic.Elliptic.Internal.weightedPLaplace, PParabolic.Equation.Internal.Evolution.pFlux_neg, smul_neg]

theorem _root_.PParabolic.Elliptic.Internal.isWienerStructure_weightedPLaplace (hb : Measurable b) (hν : 0 < ν)
    (hbν : ∀ z, ν ≤ b z) (hbΛ : ∀ z, b z ≤ Λ) :
    PParabolic.IsWienerStructure p ν Λ (ν * (2 : ℝ) ^ (2 - p.val)) (PParabolic.Elliptic.Internal.weightedPLaplace p b) where
  toIsPStructure := PParabolic.Elliptic.Internal.isPStructure_weightedPLaplace hb hν hbν hbΛ
  ν₁_pos := by positivity
  uniformMono hp := Filter.Eventually.of_forall fun z ξ η => by
    simp only [PParabolic.Elliptic.Internal.weightedPLaplace, ← smul_sub, real_inner_smul_left]
    have h := PParabolic.Equation.Internal.Necessity.pFlux_sharp_monotonicity p hp n ξ η
    have hpos : 0 ≤ (2 : ℝ) ^ (2 - p.val) * ‖ξ - η‖ ^ p.val := by positivity
    calc ν * (2 : ℝ) ^ (2 - p.val) * ‖ξ - η‖ ^ p.val
        = ν * ((2 : ℝ) ^ (2 - p.val) * ‖ξ - η‖ ^ p.val) := by ring
      _ ≤ b z * ((2 : ℝ) ^ (2 - p.val) * ‖ξ - η‖ ^ p.val) :=
          mul_le_mul_of_nonneg_right (hbν z) hpos
      _ ≤ b z * inner ℝ (PParabolic.Equation.pFlux p ξ - PParabolic.Equation.pFlux p η) (ξ - η) :=
          mul_le_mul_of_nonneg_left h (hν.le.trans (hbν z))

theorem _root_.PParabolic.Elliptic.Internal.isResolutivityStructure_weightedPLaplace (hb : Measurable b) (hν : 0 < ν)
    (hbν : ∀ z, ν ≤ b z) (hbΛ : ∀ z, b z ≤ Λ) :
    PParabolic.IsResolutivityStructure p ν Λ (PParabolic.Elliptic.Internal.weightedPLaplace p b) where
  toIsPStructure := PParabolic.Elliptic.Internal.isPStructure_weightedPLaplace hb hν hbν hbΛ
  uniformContinuous ε hε := by
    have hΛ : 0 < Λ := hν.trans_le ((hbν 0).trans (hbΛ 0))
    obtain ⟨C, hC⟩ := PParabolic.Elliptic.Internal.pFlux_uniform_continuity (n := n) p (ε / Λ) (div_pos hε hΛ)
    refine ⟨Λ * C, Filter.Eventually.of_forall fun z ξ η => ?_⟩
    have hb0 : 0 ≤ b z := hν.le.trans (hbν z)
    have h := hC ξ η
    have hn0 : 0 ≤ ‖PParabolic.Equation.pFlux p ξ - PParabolic.Equation.pFlux p η‖ := norm_nonneg _
    simp only [PParabolic.Elliptic.Internal.weightedPLaplace, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb0]
    calc b z * ‖PParabolic.Equation.pFlux p ξ - PParabolic.Equation.pFlux p η‖ ≤ Λ * ‖PParabolic.Equation.pFlux p ξ - PParabolic.Equation.pFlux p η‖ :=
          mul_le_mul_of_nonneg_right (hbΛ z) hn0
      _ ≤ Λ * (ε / Λ * (‖ξ‖ + ‖η‖) ^ (p.val - 1) + C * ‖ξ - η‖ ^ (p.val - 1)) :=
          mul_le_mul_of_nonneg_left h hΛ.le
      _ = ε * (‖ξ‖ + ‖η‖) ^ (p.val - 1) + Λ * C * ‖ξ - η‖ ^ (p.val - 1) := by
          field_simp

end Wiener
