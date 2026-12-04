/- ----------------------------------------------------------------------------
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-----------------------------------------------------------------------------/

module

public import PParabolic.Equation.Resolutivity.Data.Periodic.Variation
public import PParabolic.FunctionSpaces.Sobolev.Periodic.ShiftedTruncation
import PParabolic.Equation.Operator.Euler.FluxCalculus

@[expose] public section

open MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.Equation.Internal.Resolutivity.Periodic

open PParabolic.FunctionSpaces.Internal.Periodic

theorem torus_euler_shifted_posPart_zero {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    {lam c : ℝ} (hlam : 0 < lam) {g h : ValueL2 n ℓ} {u v : Graph n ℓ p}
    (hu : EulerHolds lam g u) (hv : EulerHolds lam h v)
    (hdata : ∀ᵐ z ∂torusVolume n ℓ, g z - h z ≤ c) :
    (∫ z, (max (value2 u z - value2 v z - c) 0) ^ (2 : ℕ) ∂torusVolume n ℓ) = 0 := by
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  let d : FlatTorus n ℓ → ℝ := fun z => value2 u z - value2 v z
  let φ : FlatTorus n ℓ → ℝ := fun z => max (d z - c) 0
  obtain ⟨w, hwvalue, hwgrad⟩ :=
    exists_graph_shifted_posPart (u - v) c
  have hsubvalue : (value2 (u - v) : FlatTorus n ℓ → ℝ) =ᵐ[μ] d := by
    filter_upwards [Lp.coeFn_sub (value2 u) (value2 v)] with z hz
    simpa [d, value2] using hz
  have hsubgrad : (gradient (u - v) : FlatTorus n ℓ → HilbertVec n) =ᵐ[μ]
      (fun z => gradient u z - gradient v z) := by
    filter_upwards [Lp.coeFn_sub (gradient u) (gradient v)] with z hz
    simpa [gradient] using hz
  have hφ : (value2 w : FlatTorus n ℓ → ℝ) =ᵐ[μ] φ := by
    filter_upwards [hwvalue, hsubvalue] with z hwz hdz
    simpa [φ, d, hdz] using hwz
  have hgradW : (gradient w : FlatTorus n ℓ → HilbertVec n) =ᵐ[μ]
      (fun z => {z | c < d z}.indicator (fun z => gradient u z - gradient v z) z) := by
    filter_upwards [hwgrad, hsubgrad, hsubvalue] with z hwz hgz hdz
    rw [hwz]
    by_cases hz : c < (value2 (u - v)) z
    · simp [Set.indicator_apply, hz, hdz, hgz]
    · simp [Set.indicator_apply, hz, hdz, hgz]
  have hφmem : MemLp φ 2 μ := MemLp.ae_eq hφ (Lp.memLp (value2 w))
  have hφsq : Integrable (fun z => φ z * φ z) μ := hφmem.integrable_mul hφmem
  have hdataU : Integrable (fun z => (value2 u z - g z) * value2 w z) μ := by
    have h := (Lp.memLp (value2 u - g)).integrable_mul (Lp.memLp (value2 w))
    exact h.congr (by
      filter_upwards [Lp.coeFn_sub (value2 u) g] with z hz
      simpa only [Pi.mul_apply, Pi.sub_apply] using
        congrArg (fun x : ℝ => x * value2 w z) hz)
  have hdataV : Integrable (fun z => (value2 v z - h z) * value2 w z) μ := by
    have hintV := (Lp.memLp (value2 v - h)).integrable_mul (Lp.memLp (value2 w))
    exact hintV.congr (by
      filter_upwards [Lp.coeFn_sub (value2 v) h] with z hz
      simpa only [Pi.mul_apply, Pi.sub_apply] using
        congrArg (fun x : ℝ => x * value2 w z) hz)
  have hfluxU : Integrable (fun z =>
      inner ℝ (PParabolic.Equation.pFlux p (gradient u z)) (gradient w z)) μ :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (gradient u))
      (Lp.memLp (gradient w))
  have hfluxV : Integrable (fun z =>
      inner ℝ (PParabolic.Equation.pFlux p (gradient v z)) (gradient w z)) μ :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (gradient v))
      (Lp.memLp (gradient w))
  have hdataEq :
      (∫ z, (value2 u z - g z) * value2 w z ∂μ) -
        (∫ z, (value2 v z - h z) * value2 w z ∂μ) =
      ∫ z, (d z - (g z - h z)) * φ z ∂μ := by
    calc
      _ = ∫ z, (value2 u z - g z) * value2 w z -
          (value2 v z - h z) * value2 w z ∂μ :=
            (integral_sub hdataU hdataV).symm
      _ = ∫ z, (d z - (g z - h z)) * φ z ∂μ := by
        apply integral_congr_ae
        filter_upwards [hφ] with z hwz
        simp only [d, Pi.sub_apply] at hwz ⊢
        rw [hwz]
        ring
  have hfluxEq :
      (∫ z, inner ℝ (PParabolic.Equation.pFlux p (gradient u z)) (gradient w z) ∂μ) -
        (∫ z, inner ℝ (PParabolic.Equation.pFlux p (gradient v z)) (gradient w z) ∂μ) =
      ∫ z, inner ℝ
        (PParabolic.Equation.pFlux p (gradient u z) - PParabolic.Equation.pFlux p (gradient v z))
        (gradient w z) ∂μ := by
    calc
      _ = ∫ z, inner ℝ (PParabolic.Equation.pFlux p (gradient u z)) (gradient w z) -
          inner ℝ (PParabolic.Equation.pFlux p (gradient v z)) (gradient w z) ∂μ :=
            (integral_sub hfluxU hfluxV).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with z
        rw [inner_sub_left]
  have hsubEuler :
      (∫ z, (value2 u z - g z) * value2 w z ∂μ) -
        (∫ z, (value2 v z - h z) * value2 w z ∂μ) +
        lam * ((∫ z, inner ℝ (PParabolic.Equation.pFlux p (gradient u z))
            (gradient w z) ∂μ) -
          (∫ z, inner ℝ (PParabolic.Equation.pFlux p (gradient v z))
            (gradient w z) ∂μ)) = 0 := by
    have hu' := hu w
    have hv' := hv w
    linarith
  have hdataLower :
      (∫ z, φ z ^ (2 : ℕ) ∂μ) ≤
        ∫ z, (d z - (g z - h z)) * φ z ∂μ := by
    have hφsq' : Integrable (fun z => φ z ^ (2 : ℕ)) μ := by
      simpa [pow_two] using hφsq
    have hdataRight : Integrable (fun z => (d z - (g z - h z)) * φ z) μ := by
      apply (hdataU.sub hdataV).congr
      filter_upwards [hφ] with z hwz
      simp only [Pi.sub_apply]
      rw [hwz]
      dsimp [d]
      ring
    apply integral_mono_ae hφsq' hdataRight
    filter_upwards [hdata] with z hz
    have hφnonneg : 0 ≤ φ z := le_max_right _ _
    by_cases hpos : 0 < d z - c
    · have hφeq : φ z = d z - c := max_eq_left hpos.le
      rw [hφeq]
      have hgap : 0 ≤ c - (g z - h z) := sub_nonneg.mpr hz
      nlinarith [mul_nonneg hgap (le_of_lt hpos)]
    · have hφzero : φ z = 0 := max_eq_right (le_of_not_gt hpos)
      rw [hφzero]
      simp
  have hfluxNonneg :
      0 ≤ ∫ z, inner ℝ
        (PParabolic.Equation.pFlux p (gradient u z) - PParabolic.Equation.pFlux p (gradient v z))
        (gradient w z) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hgradW] with z hgw
    rw [hgw]
    by_cases hz : c < d z
    · simp [hz, Set.indicator_apply]
      exact PParabolic.Equation.Internal.pFlux_monotone p (gradient u z) (gradient v z)
    · simp [hz, Set.indicator_apply]
  have hdataNonpos :
      (∫ z, (d z - (g z - h z)) * φ z ∂μ) ≤ 0 := by
    rw [hdataEq, hfluxEq] at hsubEuler
    have hfluxNonneg' := mul_nonneg hlam.le hfluxNonneg
    linarith
  have hφsqNonneg : 0 ≤ ∫ z, φ z ^ (2 : ℕ) ∂μ := by
    apply integral_nonneg_of_ae
    exact ae_of_all μ fun z => sq_nonneg (φ z)
  have heq : ∫ z, φ z ^ (2 : ℕ) ∂μ = 0 := le_antisymm
    (hdataLower.trans hdataNonpos) hφsqNonneg
  simpa [φ, d, pow_two] using heq

theorem torus_euler_contraction {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    {lam c : ℝ} (hlam : 0 < lam) {g h : ValueL2 n ℓ} {u v : Graph n ℓ p}
    (hu : EulerHolds lam g u) (hv : EulerHolds lam h v)
    (hdata : ∀ᵐ z ∂torusVolume n ℓ, |g z - h z| ≤ c) :
    ∀ᵐ z ∂torusVolume n ℓ, |value2 u z - value2 v z| ≤ c := by
  let μ : Measure (FlatTorus n ℓ) := torusVolume n ℓ
  have hup := torus_euler_shifted_posPart_zero hlam hu hv (hdata.mono fun z hz => le_trans
    (le_abs_self _) hz)
  have hdown := torus_euler_shifted_posPart_zero hlam hv hu (hdata.mono fun z hz => by
    calc
      h z - g z ≤ |h z - g z| := le_abs_self _
      _ = |g z - h z| := by rw [abs_sub_comm]
      _ ≤ c := hz)
  obtain ⟨w, hwvalue, _⟩ := exists_graph_shifted_posPart (u - v) c
  have hsubvalue : (value2 (u - v) : FlatTorus n ℓ → ℝ) =ᵐ[μ]
      (fun z => value2 u z - value2 v z) := by
    filter_upwards [Lp.coeFn_sub (value2 u) (value2 v)] with z hz
    simpa [value2] using hz
  have hφvalue : (value2 w : FlatTorus n ℓ → ℝ) =ᵐ[μ]
      (fun z => max (value2 u z - value2 v z - c) 0) := by
    filter_upwards [hwvalue, hsubvalue] with z hwz hsz
    simpa [hsz] using hwz
  have hφmem : MemLp (fun z => max (value2 u z - value2 v z - c) 0) 2 μ :=
    MemLp.ae_eq hφvalue (Lp.memLp (value2 w))
  have hφsqInt : Integrable
        (fun z => (max (value2 u z - value2 v z - c) 0) ^ (2 : ℕ)) (torusVolume n ℓ) := by
    have hψmul := hφmem.integrable_mul hφmem
    have hψsq : Integrable
        (fun z => max (value2 u z - value2 v z - c) 0 *
          max (value2 u z - value2 v z - c) 0) μ :=
      hψmul.congr (ae_of_all μ fun z => rfl)
    simpa [μ, pow_two] using hψsq
  have hφzero : ∀ᵐ z ∂μ, max (value2 u z - value2 v z - c) 0 = 0 := by
    have hsqzero := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all μ fun z => sq_nonneg (max (value2 u z - value2 v z - c) 0))
      hφsqInt).mp hup
    filter_upwards [hsqzero] with z hz
    have hz' : (max (value2 u z - value2 v z - c) 0) ^ 2 = 0 := by simpa using hz
    exact (sq_eq_zero_iff).mp hz'
  have hupper : ∀ᵐ z ∂torusVolume n ℓ, value2 u z - value2 v z ≤ c := by
    filter_upwards [hφzero] with z hz
    have hmax : max (value2 u z - value2 v z - c) 0 = 0 := hz
    have hle : value2 u z - value2 v z - c ≤ 0 := (max_eq_right_iff).mp hmax
    linarith
  have hlower : ∀ᵐ z ∂torusVolume n ℓ, value2 v z - value2 u z ≤ c := by
    obtain ⟨w', hwvalue', _⟩ := exists_graph_shifted_posPart (v - u) c
    have hsubvalue' : (value2 (v - u) : FlatTorus n ℓ → ℝ) =ᵐ[μ]
        (fun z => value2 v z - value2 u z) := by
      filter_upwards [Lp.coeFn_sub (value2 v) (value2 u)] with z hz
      simpa [value2] using hz
    have hφvalue' : (value2 w' : FlatTorus n ℓ → ℝ) =ᵐ[μ]
        (fun z => max (value2 v z - value2 u z - c) 0) := by
      filter_upwards [hwvalue', hsubvalue'] with z hwz hsz
      simpa [hsz] using hwz
    have hφmem' : MemLp (fun z => max (value2 v z - value2 u z - c) 0) 2 μ :=
      MemLp.ae_eq hφvalue' (Lp.memLp (value2 w'))
    have hφsqInt' : Integrable
        (fun z => (max (value2 v z - value2 u z - c) 0) ^ (2 : ℕ)) (torusVolume n ℓ) := by
      have hψmul := hφmem'.integrable_mul hφmem'
      have hψsq : Integrable
          (fun z => max (value2 v z - value2 u z - c) 0 *
            max (value2 v z - value2 u z - c) 0) μ :=
        hψmul.congr (ae_of_all μ fun z => rfl)
      simpa [μ, pow_two] using hψsq
    have hφzero' : ∀ᵐ z ∂μ, max (value2 v z - value2 u z - c) 0 = 0 := by
      have hsqzero := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all μ fun z => sq_nonneg (max (value2 v z - value2 u z - c) 0))
        hφsqInt').mp hdown
      filter_upwards [hsqzero] with z hz
      have hz' : (max (value2 v z - value2 u z - c) 0) ^ 2 = 0 := by simpa using hz
      exact (sq_eq_zero_iff).mp hz'
    filter_upwards [hφzero'] with z hz
    have hmax : max (value2 v z - value2 u z - c) 0 = 0 := hz
    have hle : value2 v z - value2 u z - c ≤ 0 := (max_eq_right_iff).mp hmax
    linarith
  filter_upwards [hupper, hlower] with z hu' hv'
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end PParabolic.Equation.Internal.Resolutivity.Periodic

end
