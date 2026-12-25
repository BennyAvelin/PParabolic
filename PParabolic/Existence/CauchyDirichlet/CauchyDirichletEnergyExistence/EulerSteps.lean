/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.OperatorData
import PParabolic.Equation.Operator.Euler.Equation
import PParabolic.Existence.CauchyDirichlet.GraphSpacePoincareAndShiftedFlux
import PParabolic.FunctionSpaces.ParabolicSobolev.GraphNormBound
import PParabolic.Analysis.Monotone.Surjectivity
import PParabolic.FunctionSpaces.TimeDependent.TimeCells
import PParabolic.Existence.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyObjects
import PParabolic.Equation.Operator.Euler.FluxCalculus
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.Nemytskii
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftEstimates
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


/-! Euler-step existence for the shifted graph operator. -/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

namespace Wiener.Resolutivity.Dirichlet

private theorem dd12_average_continuous
    {T : Type*} [MeasurableSpace T]
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure T) [IsFiniteMeasure μ]
    (B : T → V → E)
    (hBmeas : ∀ v : V, AEStronglyMeasurable (fun t => B t v) μ)
    (hBint : ∀ v : V, Integrable (fun t => B t v) μ)
    (hBcont : ∀ᵐ t ∂μ, Continuous (B t))
    (hBbounded : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ t ∂μ, ∀ v : V, ‖v‖ ≤ R → ‖B t v‖ ≤ C) :
    Continuous (fun v : V => ∫ t, B t v ∂μ) := by
  apply continuous_iff_seqContinuous.mpr
  intro us u hu
  have hnear : ∀ᶠ i : ℕ in atTop, ‖us i‖ ≤ ‖u‖ + 1 := by
    have hdist := (Metric.tendsto_nhds.1 hu) 1 (by norm_num)
    filter_upwards [hdist] with i hi
    have hi' : ‖us i - u‖ < 1 := by simpa [dist_eq_norm] using hi
    calc
      ‖us i‖ = ‖(us i - u) + u‖ := by congr 1; abel
      _ ≤ ‖us i - u‖ + ‖u‖ := norm_add_le _ _
      _ ≤ ‖u‖ + 1 := by linarith
  obtain ⟨C, hC, hbound⟩ := hBbounded (‖u‖ + 1) (by positivity)
  let f : ℕ → T → E := fun i t => B t (us i) - B t u
  have hlim : Tendsto (fun i => ∫ t, f i t ∂μ) atTop (𝓝 (∫ t, (0 : E) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun _ : T => 2 * C)
    · exact Eventually.of_forall fun i => by
        change AEStronglyMeasurable (fun t => B t (us i) - B t u) μ
        exact (hBmeas (us i)).sub (hBmeas u)
    · filter_upwards [hnear] with i hi
      filter_upwards [hbound] with t ht
      calc
        ‖f i t‖ ≤ ‖B t (us i)‖ + ‖B t u‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (ht (us i) hi)
          (ht u (by linarith [norm_nonneg u]))
        _ = 2 * C := by ring
    · exact integrable_const (2 * C)
    · filter_upwards [hBcont] with t ht
      have ht := ht.tendsto u |>.comp hu
      simpa [f] using ht.sub_const (B t u)
  have heq (i : ℕ) :
      (∫ t, f i t ∂μ) = (∫ t, B t (us i) ∂μ) - (∫ t, B t u ∂μ) :=
    integral_sub (hBint (us i)) (hBint u)
  have hlim0 : Tendsto (fun i => ∫ t, f i t ∂μ) atTop (𝓝 0) := by
    simpa using hlim
  have hEq :
      (fun i => (∫ t, B t (us i) ∂μ) - (∫ t, B t u ∂μ)) =ᶠ[atTop]
        (fun i => ∫ t, f i t ∂μ) := by
    filter_upwards with i
    exact (heq i).symm
  have hdiff : Tendsto
      (fun i => (∫ t, B t (us i) ∂μ) - (∫ t, B t u ∂μ)) atTop (𝓝 0) := by
    exact hlim0.congr' hEq.symm
  have hadd := hdiff.add_const (∫ t, B t u ∂μ)
  change Tendsto (fun i => (∫ t, B t (us i) ∂μ)) atTop
    (𝓝 (∫ t, B t u ∂μ))
  simpa only [sub_add_cancel, zero_add] using hadd

private theorem dd12_average_bounded
    {T : Type*} [MeasurableSpace T]
    {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure T) [IsFiniteMeasure μ]
    (tau : ℝ) (htau : 0 < tau)
    (hmass : μ Set.univ = ENNReal.ofReal tau)
    (B : T → V → E)
    (hBint : ∀ v : V, Integrable (fun t => B t v) μ)
    (hBbounded : ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᵐ t ∂μ, ∀ v : V, ‖v‖ ≤ R → ‖B t v‖ ≤ C) :
    ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ v : V, ‖v‖ ≤ R → ‖∫ t, B t v ∂μ‖ ≤ C := by
  intro R hR
  obtain ⟨K, hK, hbound⟩ := hBbounded R hR
  have hμreal : μ.real Set.univ = tau := by
    rw [Measure.real_def, hmass]
    simp [htau.le]
  have hconst : (∫ t : T, (K : ℝ) ∂μ) = K * tau := by
    rw [integral_const]
    simp only [smul_eq_mul, hμreal]
    ring
  refine ⟨K * tau + 1, by positivity, ?_⟩
  intro v hv
  have hnorm : Integrable (fun t => ‖B t v‖) μ := (hBint v).norm
  have hle : (∫ t, ‖B t v‖ ∂μ) ≤ ∫ t : T, (K : ℝ) ∂μ :=
    integral_mono_ae hnorm (integrable_const K) (hbound.mono fun t ht => ht v hv)
  calc
    ‖∫ t, B t v ∂μ‖ ≤ ∫ t, ‖B t v‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ K * tau := by rw [hconst] at hle; exact hle
    _ ≤ K * tau + 1 := by linarith

private theorem dd12_source_graph_norm_control {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : PParabolic.MixedGraph p hD,
      ‖v‖ ≤ K * (‖v.val.fst.val.snd‖ + ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v‖) := by
  obtain ⟨R, hR, _hbox, _hline, _hsmooth, hPoincare⟩ :=
    PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_poincare hn p hD hDb
  let K := R + 1
  refine ⟨K, by dsimp [K]; linarith, ?_⟩
  intro v
  have hLp : ‖v.val.fst.val.fst‖ ≤ R * ‖v.val.fst.val.snd‖ := by
    simpa only [Lp.norm_def] using hPoincare v
  have hcomp := PParabolic.FunctionSpaces.Internal.Resolutivity.Dirichlet.dd36_source_graph_norm_components p hD v
  have hInclusion : ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v‖ = ‖v.val.snd‖ := rfl
  rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p hD]
  rw [PParabolic.FunctionSpaces.Internal.sourceMixedGraph_norm p hD] at hcomp
  change ‖v.val.fst‖ + ‖v.val.snd‖ ≤ K * _
  calc
    ‖v.val.fst‖ + ‖v.val.snd‖ ≤
        ‖v.val.fst.val.fst‖ + ‖v.val.fst.val.snd‖ + ‖v.val.snd‖ := hcomp
    _ ≤ (R + 1) * ‖v.val.fst.val.snd‖ + ‖v.val.snd‖ := by
      nlinarith [hLp, norm_nonneg v.val.fst.val.snd]
    _ ≤ (R + 1) * (‖v.val.fst.val.snd‖ + ‖v.val.snd‖) := by
      rw [← hInclusion]
      nlinarith [mul_nonneg (le_of_lt (add_pos hR zero_lt_one))
        (norm_nonneg (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v))]

private theorem dd12_two_power_coercive
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V → StrongDual ℝ V)
    (p tau c C K : ℝ)
    (hp : 1 < p) (htau : 0 < tau) (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 < K)
    (grad : V → ℝ) (Jnorm : V → ℝ)
    (hgrad : ∀ v, 0 ≤ grad v) (hJnorm : ∀ v, 0 ≤ Jnorm v)
    (hnorm : ∀ v, ‖v‖ ≤ K * (grad v + Jnorm v))
    (hlower : ∀ v,
      tau⁻¹ * Jnorm v ^ 2 + c * grad v ^ p - C ≤ (A v) v) :
    ∀ M : ℝ, ∃ R : ℝ, 0 < R ∧
      ∀ v : V, R ≤ ‖v‖ → M ≤ (A v) v / ‖v‖ := by
  intro M
  let M0 := max M 0
  have hM0 : 0 ≤ M0 := le_max_right _ _
  have hM : M ≤ M0 := le_max_left _ _
  let D := 2 * M0 * K + C + 1
  have hD : 0 < D := by dsimp [D]; positivity
  let E := D / c
  have hE : 0 < E := div_pos hD hc
  have hp' : 0 < p - 1 := sub_pos.mpr hp
  obtain ⟨Rpow, hRpow⟩ := Filter.eventually_atTop.1
    ((Filter.tendsto_atTop.1 (tendsto_rpow_atTop hp')) E)
  let R0 := max (max Rpow 1) (tau * D)
  have hR01 : 1 ≤ R0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR0 : 0 < R0 := lt_of_lt_of_le zero_lt_one hR01
  have hR0pow : Rpow ≤ R0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR0tau : tau * D ≤ R0 := le_max_right _ _
  refine ⟨2 * K * R0,
    mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hK) hR0, ?_⟩
  intro v hv
  let x := grad v
  let y := Jnorm v
  have hx : 0 ≤ x := hgrad v
  have hy : 0 ≤ y := hJnorm v
  have hsum : 2 * R0 ≤ x + y := by
    have hn := hnorm v
    change ‖v‖ ≤ K * (x + y) at hn
    have hscale : K * (2 * R0) ≤ K * (x + y) := by
      calc
        K * (2 * R0) = 2 * K * R0 := by ring
        _ ≤ ‖v‖ := hv
        _ ≤ K * (x + y) := hn
    have hdiv := div_le_div_of_nonneg_right hscale hK.le
    have hscale' : 2 * R0 ≤ x + y := by simpa [hK.ne'] using hdiv
    exact hscale'
  rcases le_total x y with hxy | hyx
  · have hyR : R0 ≤ y := by linarith
    have hyτ : tau * D ≤ y := le_trans hR0tau hyR
    have hDle : D ≤ y / tau := (le_div_iff₀ htau).2 (by nlinarith)
    have hy1 : 1 ≤ y := le_trans hR01 hyR
    have hycore : M0 * K * (x + y) ≤ tau⁻¹ * y ^ 2 - C := by
      have hyprod : D * y ≤ tau⁻¹ * y ^ 2 := by
        calc
          D * y ≤ (y / tau) * y := mul_le_mul_of_nonneg_right hDle hy
          _ = tau⁻¹ * y ^ 2 := by field_simp [ne_of_gt htau]
      change D * y ≤ tau⁻¹ * y ^ 2 at hyprod
      have hterm : 2 * M0 * K * y ≤ tau⁻¹ * y ^ 2 - C := by
        nlinarith [hyprod, mul_nonneg hC (sub_nonneg.mpr (by linarith : 1 ≤ y))]
      have hsumTerm : M0 * K * (x + y) ≤ 2 * M0 * K * y := by
        nlinarith [mul_le_mul_of_nonneg_left hxy (mul_nonneg hM0 hK.le)]
      exact le_trans hsumTerm hterm
    have hnumerator : M0 * ‖v‖ ≤ (A v) v := by
      have hnorm' := hnorm v
      change ‖v‖ ≤ K * (x + y) at hnorm'
      have hle := hlower v
      change tau⁻¹ * y ^ 2 + c * x ^ p - C ≤ (A v) v at hle
      have hcompare := mul_le_mul_of_nonneg_left hnorm' hM0
      have hpnonneg : 0 ≤ x ^ p := Real.rpow_nonneg hx p
      nlinarith [hycore, hcompare, hpnonneg]
    have hpos : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hv
    have hratio : M0 ≤ (A v) v / ‖v‖ := (le_div_iff₀ hpos).2 hnumerator
    exact le_trans hM hratio
  · have hxR : R0 ≤ x := by linarith
    have hxpow := hRpow x (le_trans hR0pow hxR)
    have hxpos : 0 < x := lt_of_lt_of_le (by linarith) hxR
    have hpowEq : x ^ p = x * x ^ (p - 1) := by
      calc
        x ^ p = x ^ (1 + (p - 1)) := by congr 1; ring
        _ = x ^ 1 * x ^ (p - 1) := Real.rpow_add hxpos 1 (p - 1)
        _ = x * x ^ (p - 1) := by rw [Real.rpow_one]
    have hxcore : M0 * K * (x + y) ≤ c * x ^ p - C := by
      have hxmul : D * x ≤ c * x ^ p := by
        have hmul := mul_le_mul_of_nonneg_right hxpow (mul_nonneg hc.le hx)
        have hleft : E * (c * x) = D * x := by
          dsimp [E]
          field_simp [ne_of_gt hc]
        have hright : x ^ (p - 1) * (c * x) = c * x ^ p := by
          rw [hpowEq]
          ring
        rw [hleft, hright] at hmul
        exact hmul
      have hterm : 2 * M0 * K * x ≤ c * x ^ p - C := by
        nlinarith [hxmul, mul_nonneg hC (sub_nonneg.mpr (by linarith : 1 ≤ x))]
      have hsumTerm : M0 * K * (x + y) ≤ 2 * M0 * K * x := by
        nlinarith [mul_le_mul_of_nonneg_left hyx (mul_nonneg hM0 hK.le)]
      exact le_trans hsumTerm hterm
    have hnumerator : M0 * ‖v‖ ≤ (A v) v := by
      have hnorm' := hnorm v
      change ‖v‖ ≤ K * (x + y) at hnorm'
      have hle := hlower v
      change tau⁻¹ * y ^ 2 + c * x ^ p - C ≤ (A v) v at hle
      have hcompare := mul_le_mul_of_nonneg_left hnorm' hM0
      have hcompare' : M0 * ‖v‖ ≤ M0 * K * (x + y) := by
        calc
          M0 * ‖v‖ ≤ M0 * (K * (x + y)) := hcompare
          _ = M0 * K * (x + y) := by ring
      have hpnonneg : 0 ≤ x ^ p := Real.rpow_nonneg hx p
      have hmass : 0 ≤ tau⁻¹ * y ^ 2 := by positivity
      nlinarith [hxcore, hcompare', hpnonneg, hmass]
    have hpos : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hv
    have hratio : M0 ≤ (A v) v / ‖v‖ := (le_div_iff₀ hpos).2 hnumerator
    exact le_trans hM hratio

private theorem dd12_euler_step_core
    {T : Type*} [MeasurableSpace T]
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (μ : Measure T) [IsFiniteMeasure μ]
    (tau p c C K : ℝ)
    (hp : 1 < p) (htau : 0 < tau) (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 < K)
    (hmass : μ Set.univ = ENNReal.ofReal tau)
    (hVreflexive : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (J : V →L[ℝ] H)
    (pivot : H →L[ℝ] StrongDual ℝ V)
    (hpivot : ∀ h v, pivot h v = inner ℝ h (J v))
    (grad : V → ℝ) (hgrad : ∀ v, 0 ≤ grad v)
    (hnorm : ∀ v, ‖v‖ ≤ K * (grad v + ‖J v‖))
    (B : T → V → StrongDual ℝ V)
    (q : T → StrongDual ℝ V)
    (hBmeas : ∀ v, AEStronglyMeasurable (fun t => B t v) μ)
    (hBint : ∀ v, Integrable (fun t => B t v) μ)
    (hBcont : ∀ᵐ t ∂μ, Continuous (B t))
    (hBbounded : ∀ R : ℝ, 0 ≤ R → ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ᵐ t ∂μ, ∀ v, ‖v‖ ≤ R → ‖B t v‖ ≤ Cb)
    (hBmono : ∀ᵐ t ∂μ, ∀ x y, 0 ≤ (B t x - B t y) (x - y))
    (hBcoercive : ∀ᵐ t ∂μ, ∀ v, c * grad v ^ p - C ≤ (B t v) v) :
    let L : V →L[ℝ] StrongDual ℝ V := (tau⁻¹ : ℝ) • (pivot.comp J)
    let R : V → StrongDual ℝ V := fun v =>
      (tau⁻¹ : ℝ) • ∫ t, B t v ∂μ
    let A : V → StrongDual ℝ V := fun v => L v + R v
    Continuous A ∧
      (∀ x y, 0 ≤ (A x - A y) (x - y)) ∧
      (∀ Rb : ℝ, 0 ≤ Rb → ∃ Cb : ℝ, 0 ≤ Cb ∧
        ∀ v, ‖v‖ ≤ Rb → ‖A v‖ ≤ Cb) ∧
      (∀ v, tau⁻¹ * ‖J v‖ ^ 2 + c * grad v ^ p - C ≤ (A v) v) ∧
      (∀ M : ℝ, ∃ Rb : ℝ, 0 < Rb ∧
        ∀ v, Rb ≤ ‖v‖ → M ≤ (A v) v / ‖v‖) ∧
      (∀ uPrev : V, ∃ u : V,
        A u = (tau⁻¹ : ℝ) • pivot (J uPrev) +
          (tau⁻¹ : ℝ) • ∫ t, q t ∂μ) := by
  dsimp only
  let L : V →L[ℝ] StrongDual ℝ V := (tau⁻¹ : ℝ) • (pivot.comp J)
  let R : V → StrongDual ℝ V := fun v =>
    (tau⁻¹ : ℝ) • ∫ t, B t v ∂μ
  let A : V → StrongDual ℝ V := fun v => L v + R v
  have havgCont : Continuous (fun v : V => ∫ t, B t v ∂μ) :=
    dd12_average_continuous μ B hBmeas hBint hBcont hBbounded
  have hACont : Continuous A := by
    change Continuous (fun v : V => L v + (tau⁻¹ : ℝ) • ∫ t, B t v ∂μ)
    have hconst : Continuous (fun _ : V => (tau⁻¹ : ℝ)) := continuous_const
    exact L.continuous.add (hconst.smul havgCont)
  have hAvgBound := dd12_average_bounded μ tau htau hmass B hBint hBbounded
  have hABounded : ∀ Rb : ℝ, 0 ≤ Rb → ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ v : V, ‖v‖ ≤ Rb → ‖A v‖ ≤ Cb := by
    intro Rb hRb
    obtain ⟨Kb, hKb, hbound⟩ := hAvgBound Rb hRb
    let Cb := ‖L‖ * Rb + |tau⁻¹| * Kb + 1
    refine ⟨Cb, by dsimp [Cb]; positivity, ?_⟩
    intro v hv
    have hLin : ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
    have hAvg : ‖R v‖ ≤ |tau⁻¹| * Kb := by
      dsimp [R]
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hbound v hv) (abs_nonneg _)
    calc
      ‖A v‖ ≤ ‖L v‖ + ‖R v‖ := norm_add_le _ _
      _ ≤ ‖L‖ * Rb + |tau⁻¹| * Kb := by
        have hLin' := hLin.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg L))
        exact add_le_add hLin' hAvg
      _ ≤ Cb := by dsimp [Cb]; linarith
  have hAmono : ∀ x y, 0 ≤ (A x - A y) (x - y) := by
    intro x y
    let w := x - y
    have hLinear : (L x - L y) w = tau⁻¹ * ‖J w‖ ^ 2 := by
      rw [← map_sub L x y]
      change ((tau⁻¹ : ℝ) • pivot (J w)) w = tau⁻¹ * ‖J w‖ ^ 2
      rw [smul_apply, hpivot, real_inner_self_eq_norm_sq, smul_eq_mul]
    have hEvalx : Integrable (fun t => (B t x) w) μ :=
      (ContinuousLinearMap.apply ℝ ℝ w).integrable_comp (hBint x)
    have hEvaly : Integrable (fun t => (B t y) w) μ :=
      (ContinuousLinearMap.apply ℝ ℝ w).integrable_comp (hBint y)
    have hPair :
        (R x - R y) w = tau⁻¹ * ∫ t, (B t x - B t y) w ∂μ := by
      dsimp [R]
      rw [sub_apply, smul_apply, smul_apply,
        ContinuousLinearMap.integral_apply (hBint x) w,
        ContinuousLinearMap.integral_apply (hBint y) w]
      simp only [smul_eq_mul]
      rw [← mul_sub]
      rw [← integral_sub hEvalx hEvaly]
      congr 1
    have hPairAE : ∀ᵐ t ∂μ, 0 ≤ (B t x - B t y) w :=
      hBmono.mono fun t ht => ht x y
    have hPairInt : 0 ≤ ∫ t, (B t x - B t y) w ∂μ :=
      integral_nonneg_of_ae hPairAE
    have hsplit : (A x - A y) w = (L x - L y) w + (R x - R y) w := by
      change ((L x + R x) - (L y + R y)) w = _
      have hfun : (L x + R x) - (L y + R y) = (L x - L y) + (R x - R y) := by abel
      rw [hfun, add_apply]
    rw [hsplit, hLinear, hPair]
    exact add_nonneg (mul_nonneg (inv_nonneg.mpr htau.le) (sq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr htau.le) hPairInt)
  have hLower : ∀ v, tau⁻¹ * ‖J v‖ ^ 2 + c * grad v ^ p - C ≤ (A v) v := by
    intro v
    have hEval : Integrable (fun t => (B t v) v) μ :=
      (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp (hBint v)
    have hconst : Integrable (fun _ : T => c * grad v ^ p - C) μ := integrable_const _
    have hmonoInt :
        ∫ t, (c * grad v ^ p - C) ∂μ ≤ ∫ t, (B t v) v ∂μ :=
      integral_mono_ae hconst hEval (hBcoercive.mono fun t ht => ht v)
    have hEvalDual : (∫ t, B t v ∂μ) v = ∫ t, (B t v) v ∂μ :=
      ContinuousLinearMap.integral_apply (hBint v) v
    have hmassInt : (∫ t : T, (c * grad v ^ p - C) ∂μ) =
        (c * grad v ^ p - C) * tau := by
      rw [integral_const]
      simp [Measure.real_def, hmass, htau.le, smul_eq_mul]
      ring
    have hPivot : pivot (J v) v = ‖J v‖ ^ 2 := by
      rw [hpivot, real_inner_self_eq_norm_sq]
    have hAeval : (A v) v = tau⁻¹ * ‖J v‖ ^ 2 +
        tau⁻¹ * (∫ t, (B t v) v ∂μ) := by
      change (((tau⁻¹ : ℝ) • pivot (J v)) +
        ((tau⁻¹ : ℝ) • ∫ t, B t v ∂μ)) v = _
      rw [add_apply, smul_apply, smul_apply, hPivot,
        ContinuousLinearMap.integral_apply (hBint v) v]
      simp only [smul_eq_mul]
    rw [hAeval]
    rw [hmassInt] at hmonoInt
    have hscale := mul_le_mul_of_nonneg_left hmonoInt (inv_nonneg.mpr htau.le)
    have hτ : tau⁻¹ * tau = 1 := by field_simp [ne_of_gt htau]
    have hscaled : c * grad v ^ p - C ≤ tau⁻¹ * ∫ t, (B t v) v ∂μ := by
      calc
        c * grad v ^ p - C = tau⁻¹ * ((c * grad v ^ p - C) * tau) := by
          field_simp [ne_of_gt htau]
        _ ≤ tau⁻¹ * ∫ t, (B t v) v ∂μ := hscale
    linarith
  have hCoercive := dd12_two_power_coercive A p tau c C K hp htau hc hC hK
    grad (fun v => ‖J v‖) hgrad (fun _ => norm_nonneg _) hnorm hLower
  have hABoundedForMinty : ∀ Rb : ℝ, 0 ≤ Rb → ∃ Cb : ℝ,
      ∀ v : V, ‖v‖ ≤ Rb → ‖A v‖ ≤ Cb := by
    intro Rb hRb
    obtain ⟨Cb, _hCb, hbound⟩ := hABounded Rb hRb
    exact ⟨Cb, hbound⟩
  have hExists : ∀ f : StrongDual ℝ V, ∃ u : V, A u = f :=
    PParabolic.Analysis.Internal.Resolutivity.Obstacle.exists_stationary_monotone_solution
      hVreflexive A hAmono hACont hABoundedForMinty hCoercive
  refine ⟨hACont, hAmono, hABounded, hLower, hCoercive, ?_⟩
  intro uPrev
  exact hExists ((tau⁻¹ : ℝ) • pivot (J uPrev) +
    (tau⁻¹ : ℝ) • ∫ t, q t ∂μ)

private theorem dd12_uniform_Lp_bound_of_pointwise
    {T X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : Measure X) [IsFiniteMeasure μ] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (g : T → X → E) (G : T → Lp E q μ) (M : ℝ) (_hM : 0 ≤ M)
    (hrep : ∀ t, (G t : X → E) =ᵐ[μ] g t)
    (hbound : ∀ t, ∀ᵐ x ∂μ, ‖g t x‖ ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t, ‖G t‖ ≤ K := by
  let N : ℝ≥0∞ := (μ Set.univ) ^ (q.toReal)⁻¹ * ENNReal.ofReal M
  have hN : N ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg
        (inv_nonneg.mpr ENNReal.toReal_nonneg) (measure_ne_top μ Set.univ)
    · exact ENNReal.ofReal_ne_top
  refine ⟨N.toReal, ENNReal.toReal_nonneg, ?_⟩
  intro t
  rw [Lp.norm_def, eLpNorm_congr_ae (hrep t)]
  apply ENNReal.toReal_mono hN
  change eLpNorm (g t) q μ ≤ μ Set.univ ^ (q.toReal)⁻¹ * ENNReal.ofReal M
  exact eLpNorm_le_of_ae_bound ((Lp.aestronglyMeasurable (G t)).congr (hrep t)) (hbound t)

private theorem dd12_uniform_operator_bound_of_growth
    {T V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (p C G : ℝ) (hp : 1 < p) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (M : V →L[ℝ] W) (g : T → W) (B : T → V → StrongDual ℝ V)
    (hg : ∀ t, ‖g t‖ ≤ G)
    (hgrowth : ∀ t v z,
      ‖B t v z‖ ≤ C * (‖g t‖ + ‖M v‖) ^ (p - 1) * ‖M z‖) :
    ∀ R : ℝ, 0 ≤ R → ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ t v, ‖v‖ ≤ R → ‖B t v‖ ≤ Cb := by
  intro R hR
  let Cb := C * (G + ‖M‖ * R) ^ (p - 1) * ‖M‖
  have hsum : 0 ≤ G + ‖M‖ * R := add_nonneg hG (mul_nonneg (norm_nonneg M) hR)
  have hpow : 0 ≤ (G + ‖M‖ * R) ^ (p - 1) := Real.rpow_nonneg hsum _
  have hCb : 0 ≤ Cb := mul_nonneg (mul_nonneg hC hpow) (norm_nonneg M)
  refine ⟨Cb, hCb, ?_⟩
  intro t v hv
  apply ContinuousLinearMap.opNorm_le_bound _ hCb
  intro z
  have hmv : ‖M v‖ ≤ ‖M‖ * R :=
    (M.le_opNorm v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg M))
  have hsumle : ‖g t‖ + ‖M v‖ ≤ G + ‖M‖ * R := add_le_add (hg t) hmv
  have hpower := Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _))
    hsumle (by linarith : 0 ≤ p - 1)
  calc
    ‖B t v z‖ ≤ C * (‖g t‖ + ‖M v‖) ^ (p - 1) * ‖M z‖ := hgrowth t v z
    _ ≤ C * (G + ‖M‖ * R) ^ (p - 1) * ‖M z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpower hC) (norm_nonneg _)
    _ ≤ C * (G + ‖M‖ * R) ^ (p - 1) * (‖M‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left (M.le_opNorm z) (mul_nonneg hC hpow)
    _ = Cb * ‖z‖ := by dsimp [Cb]; ring

private theorem dd12_euler_time_cell
    {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (a b : ℝ) (hab : a < b) (N : ℕ) (hN : 0 < N) (k : Fin N)
    (p c C K : ℝ) (hp : 1 < p) (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 < K)
    (hVreflexive : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V))
    (J : V →L[ℝ] H) (pivot : H →L[ℝ] StrongDual ℝ V)
    (hpivot : ∀ h v, pivot h v = inner ℝ h (J v))
    (grad : V → ℝ) (hgrad : ∀ v, 0 ≤ grad v)
    (hnorm : ∀ v, ‖v‖ ≤ K * (grad v + ‖J v‖))
    (B : PParabolic.FunctionSpaces.Evolution.Time a b → V → StrongDual ℝ V)
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ V)
    (hBmeas : ∀ v, AEStronglyMeasurable (fun t => B t v)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hBcont : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, Continuous (B t))
    (hBbounded : ∀ R : ℝ, 0 ≤ R → ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v, ‖v‖ ≤ R → ‖B t v‖ ≤ Cb)
    (hBmono : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ x y,
      0 ≤ (B t x - B t y) (x - y))
    (hBcoercive : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v,
      c * grad v ^ p - C ≤ (B t v) v) :
    let tau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N
    let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc)
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ)
    let L : V →L[ℝ] StrongDual ℝ V := (tau⁻¹ : ℝ) • (pivot.comp J)
    let R : V → StrongDual ℝ V := fun v => (tau⁻¹ : ℝ) • ∫ t, B t v ∂μ
    let A : V → StrongDual ℝ V := fun v => L v + R v
    Continuous A ∧
      (∀ x y, 0 ≤ (A x - A y) (x - y)) ∧
      (∀ Rb : ℝ, 0 ≤ Rb → ∃ Cb : ℝ, 0 ≤ Cb ∧
        ∀ v, ‖v‖ ≤ Rb → ‖A v‖ ≤ Cb) ∧
      (∀ v, tau⁻¹ * ‖J v‖ ^ 2 + c * grad v ^ p - C ≤ (A v) v) ∧
      (∀ M : ℝ, ∃ Rb : ℝ, 0 < Rb ∧
        ∀ v, Rb ≤ ‖v‖ → M ≤ (A v) v / ‖v‖) ∧
      (∀ uPrev : V, ∃ u : V,
        A u = (tau⁻¹ : ℝ) • pivot (J uPrev) +
          (tau⁻¹ : ℝ) • ∫ t, q t ∂μ) := by
  let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc)
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ)
  let : IsFiniteMeasure μ := by dsimp [μ, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  have hμle : μ ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    dsimp [μ, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    exact Measure.restrict_le_self
  have htau : 0 < PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N :=
    PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hN
  have hmass : μ Set.univ = ENNReal.ofReal (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N) := by
    dsimp [μ, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]
    rw [Measure.restrict_apply_univ, PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_timeSlice,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTime_succ_sub]
  have hmeas : ∀ v, AEStronglyMeasurable (fun t => B t v) μ :=
    fun v => (hBmeas v).mono_measure hμle
  have hbound : ∀ R : ℝ, 0 ≤ R → ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ᵐ t ∂μ, ∀ v, ‖v‖ ≤ R → ‖B t v‖ ≤ Cb := by
    intro R hR
    obtain ⟨Cb, hCb, hb⟩ := hBbounded R hR
    exact ⟨Cb, hCb, hb.filter_mono (ae_mono hμle)⟩
  have hint : ∀ v, Integrable (fun t => B t v) μ := by
    intro v
    obtain ⟨Cb, _hCb, hb⟩ := hbound ‖v‖ (norm_nonneg v)
    have hv : ∀ᵐ t ∂μ, ‖B t v‖ ≤ Cb := hb.mono fun _ ht => ht v le_rfl
    exact (MemLp.of_bound (hmeas v) Cb hv : MemLp (fun t => B t v) 1 μ).integrable le_rfl
  exact dd12_euler_step_core μ (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N) p c C K
    hp htau hc hC hK hmass hVreflexive J pivot hpivot grad hgrad hnorm B q
    hmeas hint (hBcont.filter_mono (ae_mono hμle)) hbound
    (hBmono.filter_mono (ae_mono hμle)) (hBcoercive.filter_mono (ae_mono hμle))

/-- The source graph's Euclidean gradient representative. -/
private def dd12EulerGraphGradient {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} (v : PParabolic.MixedGraph p hD) (x : PParabolic.Space n) : PParabolic.HilbertVec n :=
  v.val.fst.val.snd x

private theorem dd12_monotone_of_shifted_integral {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (g : PParabolic.Space n → PParabolic.HilbertVec n) (hg : MemLp g p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (B : PParabolic.MixedGraph p hD → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hformula : ∀ v z, B v z = ∫ x, inner ℝ
      (PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient v x) - PParabolic.Equation.pFlux p (g x))
      (dd12EulerGraphGradient z x) ∂PParabolic.FunctionSpaces.spatialMeasure D) :
    ∀ v w, 0 ≤ (B v - B w) (v - w) := by
  intro v w
  let h : PParabolic.Space n → PParabolic.HilbertVec n := dd12EulerGraphGradient (v - w)
  have htest : MemLp h p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    Lp.memLp ((v - w).val.fst.val.snd)
  have hv : MemLp (fun x => g x + dd12EulerGraphGradient v x) p.q
      (PParabolic.FunctionSpaces.spatialMeasure D) := hg.add (Lp.memLp v.val.fst.val.snd)
  have hw : MemLp (fun x => g x + dd12EulerGraphGradient w x) p.q
      (PParabolic.FunctionSpaces.spatialMeasure D) := hg.add (Lp.memLp w.val.fst.val.snd)
  have h0 : Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (g x)) (h x))
      (PParabolic.FunctionSpaces.spatialMeasure D) := PParabolic.Equation.Internal.integrable_pFlux_inner p hg htest
  have hvint : Integrable (fun x => inner ℝ
      (PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient v x) - PParabolic.Equation.pFlux p (g x)) (h x))
      (PParabolic.FunctionSpaces.spatialMeasure D) := by
    convert (PParabolic.Equation.Internal.integrable_pFlux_inner p hv htest).sub h0 using 1
    ext x
    simp only [inner_sub_left, Pi.sub_apply]
  have hwint : Integrable (fun x => inner ℝ
      (PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient w x) - PParabolic.Equation.pFlux p (g x)) (h x))
      (PParabolic.FunctionSpaces.spatialMeasure D) := by
    convert (PParabolic.Equation.Internal.integrable_pFlux_inner p hw htest).sub h0 using 1
    ext x
    simp only [inner_sub_left, Pi.sub_apply]
  have hgrad : h =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => dd12EulerGraphGradient v x - dd12EulerGraphGradient w x) := by
    change ((v.val.fst.val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) -
      w.val.fst.val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[_] _
    exact Lp.coeFn_sub _ _
  rw [sub_apply, hformula v (v - w), hformula w (v - w)]
  change 0 ≤ (∫ x, inner ℝ
      (PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient v x) - PParabolic.Equation.pFlux p (g x)) (h x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) - ∫ x, inner ℝ
      (PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient w x) - PParabolic.Equation.pFlux p (g x)) (h x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D
  rw [← integral_sub hvint hwint]
  apply integral_nonneg_of_ae
  filter_upwards [hgrad] with x hx
  rw [← inner_sub_left, hx]
  have hf : PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient v x) - PParabolic.Equation.pFlux p (g x) -
      (PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient w x) - PParabolic.Equation.pFlux p (g x)) =
      PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient v x) -
        PParabolic.Equation.pFlux p (g x + dd12EulerGraphGradient w x) := by abel
  have hz : dd12EulerGraphGradient v x - dd12EulerGraphGradient w x =
      (g x + dd12EulerGraphGradient v x) - (g x + dd12EulerGraphGradient w x) := by abel
  rw [hf, hz]
  exact PParabolic.Equation.Internal.pFlux_monotone p _ _

/-- The source gradient norm in the graph-space coercivity estimate. -/
private def dd12EulerGraphGradientNorm {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} (v : PParabolic.MixedGraph p hD) : ℝ := ‖v.val.fst.val.snd‖

private theorem dd12_graph_space_facts {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) :
    TopologicalSpace.SeparableSpace (PParabolic.MixedGraph p hD) ∧
      Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (PParabolic.MixedGraph p hD)) := by
  have hspace := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_space hn p hD hDb
  exact ⟨hspace.2.1, hspace.2.2.1⟩

private theorem dd12_source_graph_pivot {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    ∀ h v, PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD h v =
      inner ℝ h (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) := by
  have hA2 := PParabolic.FunctionSpaces.Internal.source_function_space_A2 p hD hDb
  exact fun h v => hA2.2.2.2.2 h v

private noncomputable def dd12_graph_K {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) : ℝ :=
  Classical.choose (@dd12_source_graph_norm_control n hn p D hD hDb)

private theorem dd12_graph_K_spec {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) :
    0 < dd12_graph_K hn p hD hDb ∧
      ∀ v : PParabolic.MixedGraph p hD,
        ‖v‖ ≤ dd12_graph_K hn p hD hDb *
          (dd12EulerGraphGradientNorm v + ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v‖) := by
  exact Classical.choose_spec (@dd12_source_graph_norm_control n hn p D hD hDb)


private theorem dd12_source_graph_facts {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) :
    ∃ K : ℝ, 0 < K ∧
      TopologicalSpace.SeparableSpace (PParabolic.MixedGraph p hD) ∧
      Function.Surjective
        (NormedSpace.inclusionInDoubleDual ℝ (PParabolic.MixedGraph p hD)) ∧
      (∀ h v, PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD h v =
        inner ℝ h (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v)) ∧
      (∀ v : PParabolic.MixedGraph p hD,
        ‖v‖ ≤ K * (dd12EulerGraphGradientNorm v + ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v‖)) := by
  have hspace := dd12_graph_space_facts hn p hD hDb
  have hpivot := dd12_source_graph_pivot p hD hDb
  let K := dd12_graph_K hn p hD hDb
  have hKnorm := dd12_graph_K_spec hn p hD hDb
  exact ⟨K, hKnorm.1, hspace.1, hspace.2, hpivot, hKnorm.2⟩


private theorem dd12_source_operator_preparation
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {a b : ℝ}
    (g : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Space n → PParabolic.HilbertVec n)
    (gLp : PParabolic.FunctionSpaces.Evolution.Time a b → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (B : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD →
      StrongDual ℝ (PParabolic.MixedGraph p hD))
    (c C G : ℝ) (hC : 0 < C) (hG : 0 ≤ G)
    (hgrep : ∀ t, (gLp t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] g t)
    (hgbound : ∀ t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ‖g t x‖ ≤ G)
    (hcoercive : ∀ t v, c * ‖v.val.fst.val.snd‖ ^ p.val -
      C * ‖gLp t‖ ^ p.val ≤ B t v v)
    (hgrowth : ∀ t v z, |B t v z| ≤ C *
      (‖gLp t‖ + ‖v.val.fst.val.snd‖) ^ (p.val - 1) * ‖z.val.fst.val.snd‖) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧
      (∀ t v, c * dd12EulerGraphGradientNorm v ^ p.val - C0 ≤ B t v v) ∧
      (∀ R : ℝ, 0 ≤ R → ∃ Cb : ℝ, 0 ≤ Cb ∧
        ∀ t v, ‖v‖ ≤ R → ‖B t v‖ ≤ Cb) := by
  let μD := PParabolic.FunctionSpaces.spatialMeasure D
  let : IsFiniteMeasure μD := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hGexists := dd12_uniform_Lp_bound_of_pointwise μD p.q g gLp G hG hgrep hgbound
  let G0 := Classical.choose hGexists
  have hG0 := (Classical.choose_spec hGexists).1
  have hGnorm := (Classical.choose_spec hGexists).2
  let M := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12SpatialGradientCLM p hD
  have hM (v : PParabolic.MixedGraph p hD) : M v = v.val.fst.val.snd := rfl
  have hgrowth' : ∀ t v z, ‖B t v z‖ ≤ C *
      (‖gLp t‖ + ‖M v‖) ^ (p.val - 1) * ‖M z‖ := by
    intro t v z
    rw [hM v, hM z, Real.norm_eq_abs]
    exact hgrowth t v z
  have hbound := dd12_uniform_operator_bound_of_growth p.val C G0 p.one_lt
    hC.le hG0 M gLp B hGnorm hgrowth'
  let C0 := C * G0 ^ p.val
  refine ⟨C0, mul_nonneg hC.le (Real.rpow_nonneg hG0 _), ?_, hbound⟩
  intro t v
  have hpow := Real.rpow_le_rpow (norm_nonneg (gLp t)) (hGnorm t) p.pos.le
  have hmul := mul_le_mul_of_nonneg_left hpow hC.le
  have hs := hcoercive t v
  dsimp [dd12EulerGraphGradientNorm, C0]
  linarith

private theorem dd12_source_time_steps_of_uniform_facts
    {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b)
    (B : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD →
      StrongDual ℝ (PParabolic.MixedGraph p hD))
    (q : PParabolic.FunctionSpaces.Evolution.Time a b → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (c C0 : ℝ) (hc : 0 < c) (hC0 : 0 ≤ C0)
    (hcoercive : ∀ t v, c * dd12EulerGraphGradientNorm v ^ p.val - C0 ≤ B t v v)
    (hBcont : ∀ t, Continuous (B t))
    (hBtime : ∀ v, Continuous (fun t => B t v))
    (hmono : ∀ t v w, 0 ≤ (B t v - B t w) (v - w))
    (hbound : ∀ R : ℝ, 0 ≤ R → ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ t v, ‖v‖ ≤ R → ‖B t v‖ ≤ Cb) :
    ∀ (N : ℕ) (hN : 0 < N) (k : Fin N),
      let tau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N
      let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc)
        (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ)
      let J := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
      let pivot := PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
      let A : PParabolic.MixedGraph p hD → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
        fun v => (tau⁻¹ : ℝ) • pivot (J v) + (tau⁻¹ : ℝ) • ∫ t, B t v ∂μ
      Continuous A ∧
        (∀ v w, 0 ≤ (A v - A w) (v - w)) ∧
        (∀ R : ℝ, 0 ≤ R → ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ v, ‖v‖ ≤ R → ‖A v‖ ≤ Cb) ∧
        (∀ v, tau⁻¹ * ‖J v‖ ^ 2 + c * ‖v.val.fst.val.snd‖ ^ p.val - C0 ≤ (A v) v) ∧
        (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ v, R ≤ ‖v‖ → M ≤ (A v) v / ‖v‖) ∧
        ∀ uPrev, ∃ u, A u = (tau⁻¹ : ℝ) • pivot (J uPrev) +
          (tau⁻¹ : ℝ) • ∫ t, q t ∂μ := by
  let K := dd12_graph_K hn p hD hDb
  have hKnorm := dd12_graph_K_spec hn p hD hDb
  have hspace := dd12_graph_space_facts hn p hD hDb
  let : TopologicalSpace.SeparableSpace (PParabolic.MixedGraph p hD) := hspace.1
  have hpivot := dd12_source_graph_pivot p hD hDb
  let : SecondCountableTopologyEither (PParabolic.FunctionSpaces.Evolution.Time a b)
      (StrongDual ℝ (PParabolic.MixedGraph p hD)) := ⟨Or.inl inferInstance⟩
  have hmeas : ∀ v, AEStronglyMeasurable (fun t => B t v)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := fun v => (hBtime v).aestronglyMeasurable
  have hbounded : ∀ R : ℝ, 0 ≤ R → ∃ Cb : ℝ, 0 ≤ Cb ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ v, ‖v‖ ≤ R → ‖B t v‖ ≤ Cb := by
    intro R hR
    obtain ⟨Cb, hCb, hb⟩ := hbound R hR
    exact ⟨Cb, hCb, Eventually.of_forall hb⟩
  intro N hN k
  exact dd12_euler_time_cell a b hab N hN k p.val c C0 K p.one_lt hc hC0 hKnorm.1
    hspace.2 (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD) (PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD) hpivot
    dd12EulerGraphGradientNorm (fun v => norm_nonneg _) hKnorm.2 B q hmeas
    (Eventually.of_forall hBcont) hbounded (Eventually.of_forall hmono)
    (Eventually.of_forall hcoercive)


private theorem dd12_source_poincare_simple {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D) :
    ∃ R : ℝ, 0 < R ∧ ∀ v : PParabolic.MixedGraph p hD,
      ‖v.val.fst.val.fst‖ ≤ R * ‖v.val.fst.val.snd‖ := by
  obtain ⟨R, hR, _hbox, _hline, _hsmooth, hP⟩ := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd11_graph_poincare hn p hD hDb
  refine ⟨R, hR, ?_⟩
  intro v
  simpa only [Lp.norm_def] using hP v

/-- For the actual smooth lift and its source operator and forcing, every
uniform-cell Euler equation has a solution. The structural witnesses retain
their source coercivity and growth properties for every source data set. -/
theorem _root_.PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_euler_steps {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
        (a b : ℝ) (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b),
        TopologicalSpace.SeparableSpace (PParabolic.MixedGraph p hD) ∧
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (PParabolic.MixedGraph p hD)) ∧
        (∃ R : ℝ, 0 < R ∧ ∀ v : PParabolic.MixedGraph p hD,
          ‖v.val.fst.val.fst‖ ≤ R * ‖v.val.fst.val.snd‖) ∧
        MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t)
          p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
        (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v z : PParabolic.MixedGraph p hD),
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z = ∫ x, inner ℝ
            (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x + v.val.fst.val.snd x) -
              PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x)) (z.val.fst.val.snd x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
        (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD),
          PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t v =
            -(∫ x, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftTimeDerivative F t x * v.val.fst.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
            ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x)) (v.val.fst.val.snd x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D) ∧
        (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD),
          c * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖ ^ p.val -
            C * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ ^ p.val ≤
              PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v v) ∧
        (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v z : PParabolic.MixedGraph p hD),
          |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z| ≤ C *
            (‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ +
              ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD v‖) ^ (p.val - 1) *
                ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection p hD z‖) ∧
        ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (N : ℕ) (hN : 0 < N) (k : Fin N),
          let tau := PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N
          let μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc)
            (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ)
          let J := PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD
          let pivot := PParabolic.FunctionSpaces.Internal.sourceMixedAdjoint p hD
          let A : PParabolic.MixedGraph p hD → StrongDual ℝ (PParabolic.MixedGraph p hD) :=
            fun v => (tau⁻¹ : ℝ) • pivot (J v) + (tau⁻¹ : ℝ) •
              ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v ∂μ
          Continuous A ∧
            (∀ v w, 0 ≤ (A v - A w) (v - w)) ∧
            (∀ R : ℝ, 0 ≤ R → ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ v, ‖v‖ ≤ R → ‖A v‖ ≤ Cb) ∧
            (∀ v, tau⁻¹ * ‖J v‖ ^ 2 + c * ‖v.val.fst.val.snd‖ ^ p.val - C0 ≤
              (A v) v) ∧
            (∀ M : ℝ, ∃ R : ℝ, 0 < R ∧ ∀ v, R ≤ ‖v‖ → M ≤ (A v) v / ‖v‖) ∧
            ∀ uPrev, ∃ u, A u = (tau⁻¹ : ℝ) • pivot (J uPrev) +
              (tau⁻¹ : ℝ) • ∫ t, PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F t ∂μ := by
  let w := PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12_operator_data.{0} hn p
  let c := Classical.choose w
  let wC := Classical.choose_spec w
  let C := Classical.choose wC
  have hspec := Classical.choose_spec wC
  refine ⟨c, C, hspec.1, hspec.2.1, ?_⟩
  intro D hD hDb a b hab F
  have hdata := hspec.2.2 D hD hDb a b F
  rcases hdata with ⟨⟨M, hM, hLift⟩, _hFtMem, hgMem, hqMem, _hqBound,
    hBformula, hqFormula, hcoercive, hgrowth, _hmono, _hFlux,
    hBcont, _hBbounded, hBtime, _hqcont, _hBmeas, _hqmeas⟩
  have hspace := Wiener.Resolutivity.Dirichlet.dd12_graph_space_facts hn p hD hDb
  have hP := Wiener.Resolutivity.Dirichlet.dd12_source_poincare_simple hn p hD hDb
  refine ⟨hspace.1, hspace.2, hP, hqMem, hBformula, hqFormula,
    hcoercive, hgrowth, ?_⟩
  have hrep (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t := by
    exact (PParabolic.Existence.Internal.Resolutivity.Dirichlet.memLp_dd12LiftGradient hn p hD hDb F t).coeFn_toLp
  have hgbound (t : PParabolic.FunctionSpaces.Evolution.Time a b) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x‖ ≤ M := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact (hLift t x hx).1
  have hformula' (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v z : PParabolic.MixedGraph p hD) :
      PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z = ∫ x, inner ℝ
        (PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x + Wiener.Resolutivity.Dirichlet.dd12EulerGraphGradient v x) -
          PParabolic.Equation.pFlux p (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t x)) (Wiener.Resolutivity.Dirichlet.dd12EulerGraphGradient z x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D := hBformula t v z
  have hcoercive' (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v : PParabolic.MixedGraph p hD) :
      c * ‖v.val.fst.val.snd‖ ^ p.val - C * ‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ ^ p.val ≤
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v v := by
    simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection_apply, c, C, w, wC] using hcoercive t v
  have hgrowth' (t : PParabolic.FunctionSpaces.Evolution.Time a b) (v z : PParabolic.MixedGraph p hD) :
      |PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v z| ≤ C *
        (‖PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F t‖ + ‖v.val.fst.val.snd‖) ^ (p.val - 1) *
          ‖z.val.fst.val.snd‖ := by
    simpa only [PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12GradientProjection_apply, c, C, w, wC] using hgrowth t v z
  have hprep := Wiener.Resolutivity.Dirichlet.dd12_source_operator_preparation p hD hDb (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F)
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradientLp hn p hD hDb F) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F)
    c C M hspec.2.1 hM hrep hgbound hcoercive' hgrowth'
  obtain ⟨C0, hC0, hcoerciveC0, hbound⟩ := hprep
  have hmono (t : PParabolic.FunctionSpaces.Evolution.Time a b) : ∀ v w,
      0 ≤ (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t v -
        PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t w) (v - w) :=
    Wiener.Resolutivity.Dirichlet.dd12_monotone_of_shifted_integral p hD (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12LiftGradient F t) (hgMem t)
      (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F t) (hformula' t)
  refine ⟨C0, hC0, ?_⟩
  exact Wiener.Resolutivity.Dirichlet.dd12_source_time_steps_of_uniform_facts hn p hD hDb hab
    (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12ShiftedOperator hn p hD hDb F) (PParabolic.Existence.Internal.Resolutivity.Dirichlet.dd12Forcing hn p hD hDb F)
    c C0 hspec.1 hC0 hcoerciveC0 hBcont hBtime hmono hbound


end Wiener.Resolutivity.Dirichlet

end
