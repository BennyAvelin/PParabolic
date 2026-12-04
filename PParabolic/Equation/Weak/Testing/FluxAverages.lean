/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Testing.Range
public import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Identification and strong dual-pairing convergence for actual averaged
flux sections. The average is applied to the original nonlinear flux; this
module never substitutes the flux of an averaged gradient. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.Testing

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}

/-- Every spatial test observes the actual mean of the original flux pairing. -/
private theorem movingTimeAverage_flux_pairing
    (p : PParabolic.Exponent) {F : ℝ → Lp (PParabolic.HilbertVec n) p.dual.q μ}
    (hF : MemLp F p.dual.q volume) (h t : ℝ)
    (w : Lp (PParabolic.HilbertVec n) p.q μ) :
    (∫ x, inner ℝ (PParabolic.Analysis.Internal.movingTimeAverage h F t x) (w x) ∂μ) =
      h⁻¹ * ∫ s in Ioc 0 h, ∫ x, inner ℝ (F (t+s) x) (w x) ∂μ := by
  have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_movingTimeAverage p.dual hF ((PParabolic.Analysis.Internal.fluxLpPairing p).flip w) h t
  simpa only [ContinuousLinearMap.flip_apply, PParabolic.Analysis.Internal.fluxLpPairing_apply,
    PParabolic.Analysis.Internal.movingTimeAverage, smul_eq_mul] using he

/-- Strong convergence of two literal Bochner profiles gives convergence of
all their integrated spatial dual pairings. Both integrals are genuine Holder
pairings, independently of finite spatial measure. -/
private theorem tendsto_integral_fluxLpPairing_of_toLp
    {ι : Type*} {l : Filter ι} (p : PParabolic.Exponent)
    {F : ι → ℝ → Lp (PParabolic.HilbertVec n) p.dual.q μ}
    {w : ι → ℝ → Lp (PParabolic.HilbertVec n) p.q μ}
    {F₀ : ℝ → Lp (PParabolic.HilbertVec n) p.dual.q μ}
    {w₀ : ℝ → Lp (PParabolic.HilbertVec n) p.q μ}
    (hF : ∀ i, MemLp (F i) p.dual.q volume) (hw : ∀ i, MemLp (w i) p.q volume)
    (hF₀ : MemLp F₀ p.dual.q volume) (hw₀ : MemLp w₀ p.q volume)
    (hFt : Tendsto (fun i => (hF i).toLp (F i)) l (𝓝 (hF₀.toLp F₀)))
    (hwt : Tendsto (fun i => (hw i).toLp (w i)) l (𝓝 (hw₀.toLp w₀))) :
    Tendsto (fun i => ∫ t, ∫ x, inner ℝ (F i t x) (w i t x) ∂μ)
      l (𝓝 (∫ t, ∫ x, inner ℝ (F₀ t x) (w₀ t x) ∂μ)) := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let P := (PParabolic.Analysis.Internal.fluxLpPairing (μ := μ) (n := n) p).lpPairing (volume : Measure ℝ) p.dual.q p.q
  have ht := (P.continuous₂.tendsto (hF₀.toLp F₀, hw₀.toLp w₀)).comp
    (hFt.prodMk_nhds hwt)
  have hseq (i : ι) : P ((hF i).toLp (F i)) ((hw i).toLp (w i)) =
      ∫ t, ∫ x, inner ℝ (F i t x) (w i t x) ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [(hF i).coeFn_toLp, (hw i).coeFn_toLp] with t hFt hwt
    rw [hFt, hwt, PParabolic.Analysis.Internal.fluxLpPairing_apply]
  have hlim : P (hF₀.toLp F₀) (hw₀.toLp w₀) =
      ∫ t, ∫ x, inner ℝ (F₀ t x) (w₀ t x) ∂μ := by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hF₀.coeFn_toLp, hw₀.coeFn_toLp] with t hFt hwt
    rw [hFt, hwt, PParabolic.Analysis.Internal.fluxLpPairing_apply]
  simpa only [Function.comp_def, Function.uncurry_apply_pair, hseq, hlim] using ht

/-- In particular the genuine averaged flux converges when tested against any
strongly converging actual spatial Lp test profiles. No flux-error limit is
assumed; it follows from strong Steklov convergence. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.tendsto_integral_movingTimeAverage_flux_pairing
    {ι : Type*} {l : Filter ι} (p : PParabolic.Exponent)
    {F : ℝ → Lp (PParabolic.HilbertVec n) p.dual.q μ} (hF : MemLp F p.dual.q volume)
    {w : ι → ℝ → Lp (PParabolic.HilbertVec n) p.q μ}
    {w₀ : ℝ → Lp (PParabolic.HilbertVec n) p.q μ}
    (hw : ∀ i, MemLp (w i) p.q volume) (hw₀ : MemLp w₀ p.q volume)
    (hwt : Tendsto (fun i => (hw i).toLp (w i)) l (𝓝 (hw₀.toLp w₀)))
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hst : Tendsto s l (𝓝 0)) :
    Tendsto (fun i => ∫ t, ∫ x,
      inner ℝ (PParabolic.Analysis.Internal.movingTimeAverage (s i) F t x) (w i t x) ∂μ)
      l (𝓝 (∫ t, ∫ x, inner ℝ (F t x) (w₀ t x) ∂μ)) :=
  Wiener.LocalEnergy.Weak.Testing.tendsto_integral_fluxLpPairing_of_toLp p
    (fun i => PParabolic.Analysis.Internal.memLp_movingTimeAverage p.dual hF (hs i)) hw hF hw₀
    (PParabolic.Analysis.Internal.tendsto_movingTimeAverage_toLp p.dual hF hs hst) hwt

end Wiener.LocalEnergy.Weak.Testing
