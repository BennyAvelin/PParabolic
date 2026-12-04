/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import PParabolic.Analysis.Euclidean
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

open Set MeasureTheory

namespace Wiener.Examples

@[expose] def _root_.PParabolic.Examples.Internal.Examples.ballBandKernel (n : ℕ) (p rho ξ : ℝ) : ℝ :=
  (min ξ rho ^ n / ξ ^ (n - 1)) ^ (1 / (p - 1))

theorem _root_.PParabolic.Examples.Internal.Examples.ballBandKernel_eq_inner {n : ℕ} {p rho ξ : ℝ}
    (hn : 2 ≤ n) (_hp : 1 < p) (hξ : 0 < ξ) (hξρ : ξ ≤ rho) :
    PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ = ξ ^ (1 / (p - 1)) := by
  have hn0 : 0 < n := by omega
  have hexp : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hpow : ξ ^ n / ξ ^ (n - 1) = ξ := by
    calc
      ξ ^ n / ξ ^ (n - 1) = ξ ^ (n - 1 + 1) / ξ ^ (n - 1) := by rw [hexp]
      _ = ξ := by rw [pow_succ]; field_simp [ne_of_gt hξ]
  rw [PParabolic.Examples.Internal.Examples.ballBandKernel, min_eq_left hξρ, hpow]

theorem _root_.PParabolic.Examples.Internal.Examples.ballBandKernel_eq_outer {n : ℕ} {p rho ξ : ℝ}
    (hn : 2 ≤ n) (_hp : 1 < p) (hρ : 0 < rho) (hρξ : rho < ξ) :
    PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ =
      rho ^ ((n : ℝ) * (1 / (p - 1))) *
        ξ ^ ((1 - (n : ℝ)) / (p - 1)) := by
  let α : ℝ := 1 / (p - 1)
  let β : ℝ := (1 - (n : ℝ)) / (p - 1)
  have hξ : 0 < ξ := hρ.trans hρξ
  have hn0 : 1 ≤ n := by omega
  have hexp : ((n - 1 : ℕ) : ℝ) * α = -β := by
    dsimp [α, β]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hbase : 0 ≤ rho := hρ.le
  have hxbase : 0 ≤ ξ := hξ.le
  calc
    PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ = (rho ^ n / ξ ^ (n - 1)) ^ (1 / (p - 1)) := by
      rw [PParabolic.Examples.Internal.Examples.ballBandKernel, min_eq_right hρξ.le]
    _ = (rho ^ n) ^ (1 / (p - 1)) / (ξ ^ (n - 1)) ^ (1 / (p - 1)) :=
      Real.div_rpow (by positivity) (by positivity) _
    _ = rho ^ ((n : ℝ) * α) / ξ ^ (((n - 1 : ℕ) : ℝ) * α) := by
      rw [← Real.rpow_natCast_mul hbase n α,
        ← Real.rpow_natCast_mul hxbase (n - 1) α]
    _ = rho ^ ((n : ℝ) * α) * ξ ^ β := by
      rw [hexp, Real.rpow_neg hxbase β, div_eq_mul_inv, inv_inv]
    _ = rho ^ ((n : ℝ) * (1 / (p - 1))) * ξ ^ ((1 - (n : ℝ)) / (p - 1)) := by rfl

theorem _root_.PParabolic.Examples.Internal.Examples.ballBandKernel_nonneg {n : ℕ} {p rho ξ : ℝ} (hρ : 0 ≤ rho) (hξ : 0 ≤ ξ) :
    0 ≤ PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ := by
  unfold PParabolic.Examples.Internal.Examples.ballBandKernel
  positivity

theorem _root_.PParabolic.Examples.Internal.Examples.ballBandKernel_integrableOn_center {n : ℕ} {p rho : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hρ : 0 < rho) :
    IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p rho) (Ioi 0) volume := by
  let α : ℝ := 1 / (p - 1)
  let β : ℝ := (1 - (n : ℝ)) / (p - 1)
  have hα : 0 < α := by dsimp [α]; positivity
  have hαm1 : -1 < α := by linarith
  have hβ : β < -1 := by
    dsimp [β]
    rw [div_lt_iff₀ (sub_pos.mpr hp)]
    linarith [hnp]
  have hleftPow : IntegrableOn (fun ξ : ℝ => ξ ^ α) (Ioc 0 rho) volume := by
    have hi : IntervalIntegrable (fun ξ : ℝ => ξ ^ α) volume 0 rho :=
      intervalIntegral.intervalIntegrable_rpow' hαm1
    have h := intervalIntegrable_iff.mp hi
    simpa [uIoc_of_le hρ.le] using h
  have hleftEq : EqOn (fun ξ : ℝ => ξ ^ α) (PParabolic.Examples.Internal.Examples.ballBandKernel n p rho) (Ioc 0 rho) := by
    intro ξ hξ
    by_cases hξ0 : ξ = 0
    · subst ξ
      have hnm : 0 < n - 1 := by omega
      have hzero : (0 : ℝ) ^ (n - 1) = 0 := zero_pow hnm.ne'
      simp [PParabolic.Examples.Internal.Examples.ballBandKernel, hzero, Real.zero_rpow (ne_of_gt hα),
        Real.zero_rpow (inv_ne_zero (ne_of_gt (sub_pos.mpr hp)))]
    · exact (PParabolic.Examples.Internal.Examples.ballBandKernel_eq_inner hn hp hξ.1 hξ.2).symm
  have hleft : IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p rho) (Ioc 0 rho) volume :=
    hleftPow.congr_fun hleftEq measurableSet_Ioc
  have houterPow : IntegrableOn
      (fun ξ : ℝ => rho ^ ((n : ℝ) * α) * ξ ^ β) (Ioi rho) volume := by
    exact (integrableOn_Ioi_rpow_of_lt hβ hρ).const_mul _
  have houterEq : EqOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p rho)
      (fun ξ : ℝ => rho ^ ((n : ℝ) * α) * ξ ^ β) (Ioi rho) := by
    intro ξ hξ
    simpa [α, β] using (PParabolic.Examples.Internal.Examples.ballBandKernel_eq_outer hn hp hρ hξ)
  have houter : IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p rho) (Ioi rho) volume :=
    houterPow.congr_fun houterEq.symm measurableSet_Ioi
  have hdisj : Disjoint (Ioc (0 : ℝ) rho) (Ioi rho) := by
    rw [Set.disjoint_left]
    intro ξ hξ hξ'
    exact (not_lt_of_ge hξ.2) hξ'
  have hunion : Ioc (0 : ℝ) rho ∪ Ioi rho = Ioi 0 := by
    ext ξ
    constructor
    · intro hξ
      rcases hξ with hξ | hξ
      · exact hξ.1
      · exact hρ.trans hξ
    · intro hξ
      by_cases hξρ : ξ ≤ rho
      · exact Or.inl ⟨hξ, hξρ⟩
      · exact Or.inr (lt_of_not_ge hξρ)
  rw [← hunion]
  exact hleft.union houter

private theorem ballBandKernel_integral_center {n : ℕ} {p rho : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hρ : 0 < rho) :
    (∫ ξ in Ioi (0 : ℝ), PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) =
      rho ^ (p / (p - 1)) * (p - 1) * (1 / p + 1 / ((n : ℝ) - p)) := by
  let α : ℝ := 1 / (p - 1)
  let β : ℝ := (1 - (n : ℝ)) / (p - 1)
  have hα : 0 < α := by dsimp [α]; positivity
  have hαm1 : -1 < α := by linarith
  have hβ : β < -1 := by
    dsimp [β]
    rw [div_lt_iff₀ (sub_pos.mpr hp)]
    linarith [hnp]
  have hkernel := PParabolic.Examples.Internal.Examples.ballBandKernel_integrableOn_center hn hp hnp hρ
  have hleft : IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p rho) (Ioc 0 rho) volume :=
    hkernel.mono_set (by intro ξ hξ; exact hξ.1)
  have houterEq : EqOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p rho)
      (fun ξ : ℝ => rho ^ ((n : ℝ) * α) * ξ ^ β) (Ioi rho) := by
    intro ξ hξ
    simpa [α, β] using (PParabolic.Examples.Internal.Examples.ballBandKernel_eq_outer hn hp hρ hξ)
  have houter : IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p rho) (Ioi rho) volume :=
    hkernel.mono_set (by intro ξ hξ; exact hρ.trans hξ)
  have hdisj : Disjoint (Ioc (0 : ℝ) rho) (Ioi rho) := by
    rw [Set.disjoint_left]
    intro ξ hξ hξ'
    exact (not_lt_of_ge hξ.2) hξ'
  have hunion : Ioc (0 : ℝ) rho ∪ Ioi rho = Ioi 0 := by
    ext ξ
    constructor
    · intro hξ
      rcases hξ with hξ | hξ
      · exact hξ.1
      · exact hρ.trans hξ
    · intro hξ
      by_cases hξρ : ξ ≤ rho
      · exact Or.inl ⟨hξ, hξρ⟩
      · exact Or.inr (lt_of_not_ge hξρ)
  have hleftInt : (∫ ξ in Ioc (0 : ℝ) rho, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) =
      rho ^ (α + 1) / (α + 1) := by
    calc
      (∫ ξ in Ioc (0 : ℝ) rho, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) =
          ∫ ξ in Ioo (0 : ℝ) rho, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume :=
        integral_Ioc_eq_integral_Ioo
      _ = ∫ ξ in Ioo (0 : ℝ) rho, ξ ^ α ∂volume :=
        setIntegral_congr_fun measurableSet_Ioo (fun ξ hξ =>
          PParabolic.Examples.Internal.Examples.ballBandKernel_eq_inner hn hp hξ.1 hξ.2.le)
      _ = ∫ ξ in Ioc (0 : ℝ) rho, ξ ^ α ∂volume :=
        (integral_Ioc_eq_integral_Ioo).symm
      _ = ∫ ξ in (0 : ℝ)..rho, ξ ^ α ∂volume := by
        rw [← intervalIntegral.integral_of_le hρ.le]
      _ = rho ^ (α + 1) / (α + 1) := by
        rw [integral_rpow (Or.inl hαm1)]
        simp [Real.zero_rpow (ne_of_gt (by linarith : 0 < α + 1))]
  have houterInt : (∫ ξ in Ioi rho, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) =
      rho ^ ((n : ℝ) * α) * (-rho ^ (β + 1) / (β + 1)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi houterEq]
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hβ hρ]
  calc
    (∫ ξ in Ioi (0 : ℝ), PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) =
        ∫ ξ in Ioc (0 : ℝ) rho ∪ Ioi rho, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume := by
          rw [hunion]
    _ = (∫ ξ in Ioc (0 : ℝ) rho, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) +
        (∫ ξ in Ioi rho, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) :=
          setIntegral_union hdisj measurableSet_Ioi hleft houter
    _ = rho ^ (α + 1) / (α + 1) +
        rho ^ ((n : ℝ) * α) * (-rho ^ (β + 1) / (β + 1)) := by rw [hleftInt, houterInt]
    _ = rho ^ (p / (p - 1)) * (p - 1) * (1 / p + 1 / ((n : ℝ) - p)) := by
      have hαexp : α + 1 = p / (p - 1) := by
        dsimp [α]
        field_simp [ne_of_gt (sub_pos.mpr hp)]
        ring
      have hβexp : (n : ℝ) * α + (β + 1) = p / (p - 1) := by
        dsimp [α, β]
        field_simp [ne_of_gt (sub_pos.mpr hp), ne_of_gt (by linarith : (n : ℝ) - p > 0)]
        ring
      have hpow : rho ^ ((n : ℝ) * α) * rho ^ (β + 1) =
          rho ^ (p / (p - 1)) := by rw [← Real.rpow_add hρ, hβexp]
      rw [hαexp, show rho ^ ((n : ℝ) * α) * (-rho ^ (β + 1) / (β + 1)) =
        -(rho ^ ((n : ℝ) * α) * rho ^ (β + 1)) / (β + 1) by ring, hpow]
      dsimp [α, β]
      field_simp [ne_of_gt hp, ne_of_gt (sub_pos.mpr hp),
        ne_of_gt (by linarith : (n : ℝ) - p > 0),
        sub_ne_zero.mpr (ne_of_lt hnp)]
      ; ring

/-- The full-space potential of the constant density on the ball of radius
`sigma * r`, written in the Euclidean coordinates used by the weak PDE API.
-/
@[expose] noncomputable def _root_.PParabolic.Examples.Internal.Examples.ballBandProfile (n : ℕ) (p r sigma : ℝ)
    (y : PParabolic.Space n) (g : ℝ) (x : PParabolic.Space n) : ℝ :=
  (g * r ^ (-p) / (n : ℝ)) ^ (1 / (p - 1)) *
    ∫ ξ in Ioi (PParabolic.spatialLength (x - y)),
      PParabolic.Examples.Internal.Examples.ballBandKernel n p (sigma * r) ξ ∂volume

private theorem ballBandProfile_center {n : ℕ} {p r sigma g : ℝ} {y : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (hg : 0 < g) :
    PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g y =
      (g / n) ^ (1 / (p - 1)) * sigma ^ (p / (p - 1)) *
        (p - 1) * (1 / p + 1 / ((n : ℝ) - p)) := by
  have hρ : 0 < sigma * r := mul_pos hsigma hr
  have hbase : 0 < g * r ^ (-p) / (n : ℝ) := by positivity
  have hcancel : (-p) * (1 / (p - 1)) + p / (p - 1) = 0 := by
    field_simp [ne_of_gt (sub_pos.mpr hp)]
    ring
  unfold PParabolic.Examples.Internal.Examples.ballBandProfile
  have hlength : PParabolic.spatialLength (y - y) = 0 := by simp [PParabolic.spatialLength]
  rw [hlength, ballBandKernel_integral_center hn hp hnp hρ]
  have hbaseEq : g * r ^ (-p) / (n : ℝ) = (g / (n : ℝ)) * r ^ (-p) := by ring
  rw [hbaseEq, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hsigma.le hr.le, ← Real.rpow_mul hr.le (-p) (1 / (p - 1)),
    ]
  have hrpow : r ^ ((-p) * (1 / (p - 1))) * r ^ (p / (p - 1)) = 1 := by
    rw [← Real.rpow_add hr, hcancel]
    simp
  calc
    (g / (n : ℝ)) ^ (1 / (p - 1)) * r ^ ((-p) * (1 / (p - 1))) *
        (sigma ^ (p / (p - 1)) * r ^ (p / (p - 1)) * (p - 1) *
          (1 / p + 1 / ((n : ℝ) - p))) =
      ((g / (n : ℝ)) ^ (1 / (p - 1)) * sigma ^ (p / (p - 1))) *
        (r ^ ((-p) * (1 / (p - 1))) * r ^ (p / (p - 1))) *
          ((p - 1) * (1 / p + 1 / ((n : ℝ) - p))) := by ring
    _ = (g / (n : ℝ)) ^ (1 / (p - 1)) * sigma ^ (p / (p - 1)) *
        (p - 1) * (1 / p + 1 / ((n : ℝ) - p)) := by rw [hrpow]; ring

theorem _root_.PParabolic.Examples.Internal.Examples.ballBandProfile_bounds {n : ℕ} {p r sigma g : ℝ} {y : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (hg : 0 < g) :
    ∀ x : PParabolic.Space n,
      0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g x ∧
        PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g x ≤
          PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g y := by
  intro x
  let rho : ℝ := sigma * r
  let scale : ℝ := (g * r ^ (-p) / (n : ℝ)) ^ (1 / (p - 1))
  have hρ : 0 < rho := by dsimp [rho]; exact mul_pos hsigma hr
  have hscale : 0 < scale := by
    dsimp [scale]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hrad : 0 ≤ PParabolic.spatialLength (x - y) := Real.sqrt_nonneg _
  have hkernel := PParabolic.Examples.Internal.Examples.ballBandKernel_integrableOn_center hn hp hnp hρ
  have hnonnegX : 0 ≤ ∫ ξ in Ioi (PParabolic.spatialLength (x-y)),
      PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ hξ
    exact PParabolic.Examples.Internal.Examples.ballBandKernel_nonneg hρ.le (le_trans hrad hξ.le)
  have hdiff := intervalIntegral.integral_Ioi_sub_Ioi (μ := volume)
    hkernel hrad
  have hinterval : 0 ≤ ∫ ξ in (0 : ℝ)..PParabolic.spatialLength (x-y),
      PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume :=
    intervalIntegral.integral_nonneg hrad (fun ξ hξ =>
      PParabolic.Examples.Internal.Examples.ballBandKernel_nonneg hρ.le hξ.1)
  have htail : (∫ ξ in Ioi (PParabolic.spatialLength (x-y)),
      PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) ≤
      ∫ ξ in Ioi (0 : ℝ), PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume := by
    have hsub : 0 ≤
        (∫ ξ in Ioi (0 : ℝ), PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) -
          (∫ ξ in Ioi (PParabolic.spatialLength (x-y)),
            PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) := by
      rw [hdiff]
      exact hinterval
    linarith
  have hnonneg : 0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g x := by
    dsimp [PParabolic.Examples.Internal.Examples.ballBandProfile, scale, rho]
    exact mul_nonneg hscale.le hnonnegX
  have hupper : PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g x ≤
      PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g y := by
    rw [PParabolic.Examples.Internal.Examples.ballBandProfile, PParabolic.Examples.Internal.Examples.ballBandProfile]
    have hlength : PParabolic.spatialLength (y - y) = 0 := by simp [PParabolic.spatialLength]
    rw [hlength]
    exact mul_le_mul_of_nonneg_left htail hscale.le
  exact ⟨hnonneg, hupper⟩

theorem _root_.PParabolic.Examples.Internal.Examples.ballBandKernel_radial_flux {n : ℕ} {p rho ξ : ℝ}
    (hp : 1 < p) (hρ : 0 < rho) (hξ : 0 < ξ) :
    ξ ^ (n - 1) * (PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ) ^ (p - 1) = min ξ rho ^ n := by
  have hbase : 0 < min ξ rho ^ n / ξ ^ (n - 1) := by positivity
  have hexp : (1 / (p - 1)) * (p - 1) = 1 := by
    field_simp [ne_of_gt (sub_pos.mpr hp)]
  unfold PParabolic.Examples.Internal.Examples.ballBandKernel
  rw [← Real.rpow_mul hbase.le (1 / (p - 1)) (p - 1), hexp, Real.rpow_one]
  field_simp [ne_of_gt (pow_pos hξ (n - 1))]

private theorem ballBandKernel_integral_tail_inner {n : ℕ} {p rho R : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hρ : 0 < rho)
    (hR0 : 0 ≤ R) (hRρ : R ≤ rho) :
    (∫ ξ in Ioi R, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) =
      rho ^ (p / (p - 1)) * (p - 1) * (1 / p + 1 / ((n : ℝ) - p)) -
        R ^ (p / (p - 1)) * ((p - 1) / p) := by
  let α : ℝ := 1 / (p - 1)
  have hα : 0 < α := by dsimp [α]; positivity
  have hαm1 : -1 < α := by linarith
  have hαexp : α + 1 = p / (p - 1) := by
    dsimp [α]
    field_simp [ne_of_gt (sub_pos.mpr hp)]
    ring
  have hkernel := PParabolic.Examples.Internal.Examples.ballBandKernel_integrableOn_center hn hp hnp hρ
  have hdiff := intervalIntegral.integral_Ioi_sub_Ioi (μ := volume) hkernel hR0
  have hfinite :
      (∫ ξ in (0 : ℝ)..R, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) =
        R ^ (p / (p - 1)) * ((p - 1) / p) := by
    have hpow :
        (∫ ξ in (0 : ℝ)..R, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) =
          ∫ ξ in (0 : ℝ)..R, ξ ^ α ∂volume := by
      calc
        _ = ∫ ξ in Ioc (0 : ℝ) R, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume :=
          intervalIntegral.integral_of_le hR0
        _ = ∫ ξ in Ioc (0 : ℝ) R, ξ ^ α ∂volume :=
          setIntegral_congr_fun measurableSet_Ioc (fun ξ hξ =>
            PParabolic.Examples.Internal.Examples.ballBandKernel_eq_inner hn hp hξ.1 (le_trans hξ.2 hRρ))
        _ = ∫ ξ in (0 : ℝ)..R, ξ ^ α ∂volume :=
          (intervalIntegral.integral_of_le hR0).symm
    rw [hpow, integral_rpow (Or.inl hαm1), hαexp]
    field_simp [ne_of_gt hp]
    simp [Real.zero_rpow (ne_of_gt (by positivity : 0 < p / (p - 1)))]
  have htail :
      (∫ ξ in Ioi R, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) =
        (∫ ξ in Ioi (0 : ℝ), PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) -
          (∫ ξ in (0 : ℝ)..R, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) := by
    linarith [hdiff]
  rw [htail, ballBandKernel_integral_center hn hp hnp hρ, hfinite]

private theorem ballBandKernel_integral_tail_outer {n : ℕ} {p rho R : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hρ : 0 < rho)
    (hρR : rho ≤ R) :
    (∫ ξ in Ioi R, PParabolic.Examples.Internal.Examples.ballBandKernel n p rho ξ ∂volume) =
      rho ^ ((n : ℝ) * (1 / (p - 1))) *
        ((p - 1) / ((n : ℝ) - p)) * R ^ ((p - (n : ℝ)) / (p - 1)) := by
  let β : ℝ := (1 - (n : ℝ)) / (p - 1)
  have hR : 0 < R := lt_of_lt_of_le hρ hρR
  have hβ : β < -1 := by
    dsimp [β]
    rw [div_lt_iff₀ (sub_pos.mpr hp)]
    linarith [hnp]
  have hβexp : β + 1 = (p - (n : ℝ)) / (p - 1) := by
    dsimp [β]
    field_simp [ne_of_gt (sub_pos.mpr hp)]
    ring
  have hp1 : p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hp)
  have hpn : p - (n : ℝ) ≠ 0 := ne_of_lt (sub_neg.mpr hnp)
  have hscalar :
      -1 / ((p - (n : ℝ)) / (p - 1)) = (p - 1) / ((n : ℝ) - p) := by
    calc
      -1 / ((p - (n : ℝ)) / (p - 1)) = -((p - 1) / (p - (n : ℝ))) := by
        field_simp [hp1, hpn]
      _ = (p - 1) / ((n : ℝ) - p) := by
        rw [show (n : ℝ) - p = -(p - (n : ℝ)) by ring]
        field_simp [hpn]
  have houterEq : EqOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p rho)
      (fun ξ : ℝ => rho ^ ((n : ℝ) * (1 / (p - 1))) * ξ ^ β) (Ioi R) := by
    intro ξ hξ
    exact PParabolic.Examples.Internal.Examples.ballBandKernel_eq_outer hn hp hρ (lt_of_le_of_lt hρR hξ)
  rw [setIntegral_congr_fun measurableSet_Ioi houterEq]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hβ hR, hβexp]
  have hcoeff :
      -R ^ ((p - (n : ℝ)) / (p - 1)) / ((p - (n : ℝ)) / (p - 1)) =
        ((p - 1) / ((n : ℝ) - p)) *
          R ^ ((p - (n : ℝ)) / (p - 1)) := by
    calc
      _ = (-1 / ((p - (n : ℝ)) / (p - 1))) *
          R ^ ((p - (n : ℝ)) / (p - 1)) := by ring
      _ = _ := by rw [hscalar]
  rw [hcoeff]
  ring

theorem _root_.PParabolic.Examples.Internal.Examples.ballBandProfile_inner {n : ℕ} {p r sigma g : ℝ} {y x : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (_hg : 0 < g)
    (hR : PParabolic.spatialLength (x - y) ≤ sigma * r) :
    PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g x =
      (g * r ^ (-p) / (n : ℝ)) ^ (1 / (p - 1)) *
        ((sigma * r) ^ (p / (p - 1)) * (p - 1) *
            (1 / p + 1 / ((n : ℝ) - p)) -
          PParabolic.spatialLength (x - y) ^ (p / (p - 1)) * ((p - 1) / p)) := by
  have hρ : 0 < sigma * r := mul_pos hsigma hr
  have hR0 : 0 ≤ PParabolic.spatialLength (x - y) := Real.sqrt_nonneg _
  unfold PParabolic.Examples.Internal.Examples.ballBandProfile
  rw [Wiener.Examples.ballBandKernel_integral_tail_inner hn hp hnp hρ hR0 hR]

private theorem ballBandProfile_outer {n : ℕ} {p r sigma g : ℝ} {y x : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (_hg : 0 < g)
    (hR : sigma * r ≤ PParabolic.spatialLength (x - y)) :
    PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g x =
      (g * r ^ (-p) / (n : ℝ)) ^ (1 / (p - 1)) *
        (sigma * r) ^ ((n : ℝ) * (1 / (p - 1))) *
          ((p - 1) / ((n : ℝ) - p)) *
            PParabolic.spatialLength (x - y) ^ ((p - (n : ℝ)) / (p - 1)) := by
  have hρ : 0 < sigma * r := mul_pos hsigma hr
  unfold PParabolic.Examples.Internal.Examples.ballBandProfile
  rw [ballBandKernel_integral_tail_outer hn hp hnp hρ hR]
  ring

private theorem g_ball_band_radial_max {n : ℕ} {p r sigma g : ℝ} {y : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) (_hσ1 : sigma < 1) (hg : 0 < g) :
    (∀ x : PParabolic.Space n,
      0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g x ∧
        PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g x ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g y) ∧
    PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g y =
      (g / n) ^ (1 / (p - 1)) * sigma ^ (p / (p - 1)) *
        (p - 1) * (1 / p + 1 / ((n : ℝ) - p)) ∧
    sSup (Set.range (PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g)) =
      PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g y := by
  have hb := PParabolic.Examples.Internal.Examples.ballBandProfile_bounds (y := y) hn hp hnp hr hsigma hg
  have hc := ballBandProfile_center (y := y) hn hp hnp hr hsigma hg
  refine ⟨hb, hc, ?_⟩
  apply le_antisymm
  · apply csSup_le
    · exact ⟨PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g y, ⟨y, rfl⟩⟩
    · intro z hz
      rcases hz with ⟨x, rfl⟩
      exact (hb x).2
  · apply le_csSup
    · exact ⟨PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g y, fun z hz => by
        rcases hz with ⟨x, rfl⟩
        exact (hb x).2⟩
    · exact ⟨y, rfl⟩

private noncomputable def ballBandCenterFactor (n : ℕ) (p sigma : ℝ) : ℝ :=
  sigma ^ (p / (p - 1)) * (p - 1) * (1 / p + 1 / ((n : ℝ) - p))

private noncomputable def ballBandGoodG (n : ℕ) (p sigma : ℝ) : ℝ :=
  (n : ℝ) * ballBandCenterFactor n p sigma ^ (-(p - 1))

private theorem ballBandGoodG_positive {n : ℕ} {p sigma : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hsigma : 0 < sigma) :
    0 < ballBandGoodG n p sigma := by
  have hfactor : 0 < ballBandCenterFactor n p sigma := by
    unfold ballBandCenterFactor
    have hnmp : 0 < (n : ℝ) - p := by linarith [hnp]
    have hterm : 0 < 1 / p + 1 / ((n : ℝ) - p) := by positivity
    positivity
  unfold ballBandGoodG
  exact mul_pos (by exact_mod_cast (by omega : 0 < n))
    (Real.rpow_pos_of_pos hfactor _)

private theorem ballBandGoodG_center_eq_one {n : ℕ} {p r sigma : ℝ} {y : PParabolic.Space n}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hr : 0 < r)
    (hsigma : 0 < sigma) :
    PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y (ballBandGoodG n p sigma) y = 1 := by
  have hg : 0 < ballBandGoodG n p sigma := ballBandGoodG_positive hn hp hnp hsigma
  rw [ballBandProfile_center hn hp hnp hr hsigma hg]
  have hfactor : 0 < ballBandCenterFactor n p sigma := by
    unfold ballBandCenterFactor
    have hnmp : 0 < (n : ℝ) - p := by linarith [hnp]
    have hterm : 0 < 1 / p + 1 / ((n : ℝ) - p) := by positivity
    positivity
  have hgn : ballBandGoodG n p sigma / (n : ℝ) =
      ballBandCenterFactor n p sigma ^ (-(p - 1)) := by
    unfold ballBandGoodG
    field_simp [ne_of_gt (by exact_mod_cast (by omega : 0 < n))]
  have hexp : (-(p - 1)) * (1 / (p - 1)) = -1 := by
    field_simp [ne_of_gt (sub_pos.mpr hp)]
  have hpow : (ballBandCenterFactor n p sigma ^ (-(p - 1))) ^ (1 / (p - 1)) *
      ballBandCenterFactor n p sigma = 1 := by
    rw [← Real.rpow_mul hfactor.le (-(p - 1)) (1 / (p - 1)),
      hexp, Real.rpow_neg hfactor.le, Real.rpow_one]
    field_simp
  have hfactorEq : ballBandCenterFactor n p sigma =
      sigma ^ (p / (p - 1)) * (p - 1) *
        (1 / p + 1 / ((n : ℝ) - p)) := rfl
  rw [hgn]
  calc
    (ballBandCenterFactor n p sigma ^ (-(p - 1))) ^ (1 / (p - 1)) *
        sigma ^ (p / (p - 1)) * (p - 1) *
          (1 / p + 1 / ((n : ℝ) - p)) =
      (ballBandCenterFactor n p sigma ^ (-(p - 1))) ^ (1 / (p - 1)) *
        (sigma ^ (p / (p - 1)) * (p - 1) *
          (1 / p + 1 / ((n : ℝ) - p))) := by ring
    _ = (ballBandCenterFactor n p sigma ^ (-(p - 1))) ^ (1 / (p - 1)) *
        ballBandCenterFactor n p sigma := by
      exact congrArg
        (fun z : ℝ =>
          (ballBandCenterFactor n p sigma ^ (-(p - 1))) ^ (1 / (p - 1)) * z)
        hfactorEq.symm
    _ = 1 := hpow

theorem _root_.PParabolic.Examples.Internal.Examples.g_ball_band_choice_of_g {n : ℕ} {p sigma : ℝ}
    (hn : 2 ≤ n) (hp : 1 < p) (hnp : p < n) (hsigma : 0 < sigma)
    (_hσ1 : sigma < 1) :
    ∃ g : ℝ, 0 < g ∧ ∀ r : ℝ, 0 < r → ∀ y : PParabolic.Space n,
      ∀ x : PParabolic.Space n,
        0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g x ∧
          PParabolic.Examples.Internal.Examples.ballBandProfile n p r sigma y g x ≤ 1 := by
  refine ⟨Wiener.Examples.ballBandGoodG n p sigma, Wiener.Examples.ballBandGoodG_positive hn hp hnp hsigma, ?_⟩
  intro r hr y x
  have hb := PParabolic.Examples.Internal.Examples.ballBandProfile_bounds (y := y) hn hp hnp hr hsigma
    (Wiener.Examples.ballBandGoodG_positive hn hp hnp hsigma) x
  have hcenter := Wiener.Examples.ballBandGoodG_center_eq_one (y := y) hn hp hnp hr hsigma
  rw [hcenter] at hb
  exact hb

end Wiener.Examples
