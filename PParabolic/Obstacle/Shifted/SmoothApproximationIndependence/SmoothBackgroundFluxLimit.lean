/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.SingularObstacleStability
import PParabolic.Obstacle.Shifted.RemovingRegularization
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSol
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Existence.Rothe.Legacy.ShiftedObstacleResidualDuals
import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import PParabolic.Analysis.ConjugateExponent
import PParabolic.Analysis.Exponent
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.SetNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import PParabolic.Obstacle.Shifted.StrongShiftedFluxConvergence
import PParabolic.Existence.CauchyDirichlet.CauchyDirichletEnergyExistence.LiftData
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Obstacle.Shifted.RemovingRegularization.FluxError
import PParabolic.Obstacle.Shifted.RemovingRegularization.RegularizedPathFamily
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
import PParabolic.Obstacle.Shifted.RemovingRegularization.CarrierError
import PParabolic.Obstacle.Shifted.SingularObstacleStability.RegSolEnergy
public import PParabolic.Obstacle.Shifted.SingularObstacleStability.SingularStabilityInputs
public import PParabolic.Obstacle.Shifted.RemovingRegularization.CarrierError
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.ShiftedMinty
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

local notation "C24Parameter" => {δ : NNReal // 0 < δ ∧ δ ≤ 1}
local notation "C24Limit" => Filter.comap (Subtype.val : C24Parameter → NNReal)
  (nhdsWithin 0 (Set.Ioi (0 : NNReal)))

private theorem rc26p6_hpath_sq_sup_eq {n : ℕ} {D : Set (PParabolic.Space n)}
    {T : ℝ} (hT : 0 ≤ T) (u : PParabolic.FunctionSpaces.Evolution.HPath D 0 T) :
    sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T => ‖u t‖ ^ 2)) = ‖u‖ ^ 2 := by
  let f : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T → ℝ := fun t => ‖u t‖ ^ 2
  have hBdd : BddAbove (Set.range f) := by
    refine ⟨‖u‖ ^ 2, ?_⟩
    rintro x ⟨t, rfl⟩
    have ht : ‖u t‖ ≤ ‖u‖ := (ContinuousMap.norm_le u (norm_nonneg u)).mp le_rfl t
    nlinarith [norm_nonneg (u t), norm_nonneg u]
  have hne : (Set.range f).Nonempty := ⟨f ⟨0, le_rfl, hT⟩, Set.mem_range_self _⟩
  have hupper : sSup (Set.range f) ≤ ‖u‖ ^ 2 := by
    apply csSup_le hne
    rintro x ⟨t, rfl⟩
    have ht : ‖u t‖ ≤ ‖u‖ := (ContinuousMap.norm_le u (norm_nonneg u)).mp le_rfl t
    nlinarith [norm_nonneg (u t), norm_nonneg u]
  have hlower : ‖u‖ ^ 2 ≤ sSup (Set.range f) := by
    have hsupNonneg : 0 ≤ sSup (Set.range f) := by
      have h0 := le_csSup hBdd (Set.mem_range_self (⟨0, le_rfl, hT⟩ : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T))
      dsimp [f] at h0
      nlinarith [sq_nonneg ‖u ⟨0, le_rfl, hT⟩‖]
    have hnorm : ‖u‖ ≤ Real.sqrt (sSup (Set.range f)) :=
      (ContinuousMap.norm_le u (Real.sqrt_nonneg _)).2 (by
        intro t
        have hpoint := le_csSup hBdd (Set.mem_range_self t)
        dsimp [f] at hpoint
        have hsqrt := Real.sq_sqrt hsupNonneg
        nlinarith [norm_nonneg (u t), Real.sqrt_nonneg (sSup (Set.range f))])
    calc
      ‖u‖ ^ 2 ≤ Real.sqrt (sSup (Set.range f)) ^ 2 := by
        nlinarith [hnorm, norm_nonneg u, Real.sqrt_nonneg (sSup (Set.range f))]
      _ = sSup (Set.range f) := Real.sq_sqrt hsupNonneg
  exact le_antisymm hupper hlower

/-- Assuming `hU₁`, `hU₂`, `hG₁`, `hG₂`, and `hErr` give the stated path,
gradient, and error limits, and `hEstimate` gives the stability inequality at
each index, the same inequality holds for the limiting paths, gradients, and
error. -/
private theorem c26_c22_stability_passes_to_filter_limits
    {ι : Type*} (l : Filter ι) [l.NeBot] {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {T : ℝ} (hT : 0 ≤ T)
    {μ : Measure (PParabolic.Space n × ℝ)}
    (U₁ U₂ : ι → PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (G₁ G₂ : ι → Lp (PParabolic.HilbertVec n) p.q μ)
    (err : ι → ℝ) (C : ℝ)
    (U₁lim U₂lim : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (G₁lim G₂lim : Lp (PParabolic.HilbertVec n) p.q μ) (errLim : ℝ)
    (hU₁ : Tendsto U₁ l (𝓝 U₁lim)) (hU₂ : Tendsto U₂ l (𝓝 U₂lim))
    (hG₁ : Tendsto G₁ l (𝓝 G₁lim)) (hG₂ : Tendsto G₂ l (𝓝 G₂lim))
    (hErr : Tendsto err l (𝓝 errLim))
    (hEstimate : ∀ i, sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T =>
        ‖U₁ i t - U₂ i t‖ ^ 2)) + ‖G₁ i - G₂ i‖ ^ 2 ≤ C * err i ^ 2) :
    sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T =>
      ‖U₁lim t - U₂lim t‖ ^ 2)) + ‖G₁lim - G₂lim‖ ^ 2 ≤ C * errLim ^ 2 := by
  have hPath (i : ι) :
      sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T =>
        ‖U₁ i t - U₂ i t‖ ^ 2)) = ‖U₁ i - U₂ i‖ ^ 2 := by
    exact rc26p6_hpath_sq_sup_eq hT (U₁ i - U₂ i)
  have hPathLim :
      sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T =>
        ‖U₁lim t - U₂lim t‖ ^ 2)) = ‖U₁lim - U₂lim‖ ^ 2 :=
    rc26p6_hpath_sq_sup_eq hT (U₁lim - U₂lim)
  have hU : Tendsto (fun i => U₁ i - U₂ i) l (𝓝 (U₁lim - U₂lim)) := hU₁.sub hU₂
  have hUnorm : Tendsto (fun i => ‖U₁ i - U₂ i‖ ^ 2) l
      (𝓝 (‖U₁lim - U₂lim‖ ^ 2)) := by
    simpa using hU.norm.pow 2
  have hG : Tendsto (fun i => G₁ i - G₂ i) l (𝓝 (G₁lim - G₂lim)) := hG₁.sub hG₂
  have hGnorm : Tendsto (fun i => ‖G₁ i - G₂ i‖ ^ 2) l
      (𝓝 (‖G₁lim - G₂lim‖ ^ 2)) := by
    simpa using hG.norm.pow 2
  have hLeft : Tendsto (fun i => ‖U₁ i - U₂ i‖ ^ 2 + ‖G₁ i - G₂ i‖ ^ 2) l
      (𝓝 (‖U₁lim - U₂lim‖ ^ 2 + ‖G₁lim - G₂lim‖ ^ 2)) := hUnorm.add hGnorm
  have hRight : Tendsto (fun i => C * err i ^ 2) l (𝓝 (C * errLim ^ 2)) := by
    simpa using (hErr.pow 2).const_mul C
  have hBound : ∀ i, ‖U₁ i - U₂ i‖ ^ 2 + ‖G₁ i - G₂ i‖ ^ 2 ≤ C * err i ^ 2 := by
    intro i
    rw [← hPath i]
    exact hEstimate i
  have hlim := le_of_tendsto_of_tendsto hLeft hRight (Eventually.of_forall hBound)
  simpa only [hPathLim] using hlim

/-- Assuming `hU₁`, `hU₂`, `hG₁`, `hG₂`, and `hE` give the stated limits, and
`hEstimate` bounds the paths and gradients by the dual-space error at each
index, the same estimate holds for their limits with the limiting error field. -/
private theorem c26_c22_lp_error_stability_passes_to_filter_limits
    {ι : Type*} (l : Filter ι) [l.NeBot] {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {T : ℝ} (hT : 0 ≤ T)
    {μ : Measure (PParabolic.Space n × ℝ)}
    (U₁ U₂ : ι → PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (G₁ G₂ : ι → Lp (PParabolic.HilbertVec n) p.q μ)
    (E : ι → Lp (PParabolic.HilbertVec n) p.dual.q μ) (C : ℝ)
    (U₁lim U₂lim : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (G₁lim G₂lim : Lp (PParabolic.HilbertVec n) p.q μ)
    (Elim : Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hU₁ : Tendsto U₁ l (𝓝 U₁lim)) (hU₂ : Tendsto U₂ l (𝓝 U₂lim))
    (hG₁ : Tendsto G₁ l (𝓝 G₁lim)) (hG₂ : Tendsto G₂ l (𝓝 G₂lim))
    (hE : Tendsto E l (𝓝 Elim))
    (hEstimate : ∀ i, sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T =>
        ‖U₁ i t - U₂ i t‖ ^ 2)) + ‖G₁ i - G₂ i‖ ^ 2 ≤ C * ‖E i‖ ^ 2) :
    sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T =>
      ‖U₁lim t - U₂lim t‖ ^ 2)) + ‖G₁lim - G₂lim‖ ^ 2 ≤ C * ‖Elim‖ ^ 2 := by
  exact @c26_c22_stability_passes_to_filter_limits ι l ‹l.NeBot› n p D T hT μ U₁ U₂ G₁ G₂
    (fun i => ‖E i‖) C U₁lim U₂lim G₁lim G₂lim ‖Elim‖ hU₁ hU₂ hG₁ hG₂
    hE.norm hEstimate

/-- Assuming `hG` gives convergence of the gradients, the difference of the
shifted fluxes with fixed shifts converges to the corresponding difference at
the limiting gradient. -/
private theorem c26_unregularized_shifted_flux_difference_tendsto
    {ι : Type*} (l : Filter ι) {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (a b : Lp (PParabolic.HilbertVec n) p.q μ)
    (G : ι → Lp (PParabolic.HilbertVec n) p.q μ) (Glim : Lp (PParabolic.HilbertVec n) p.q μ)
    (hG : Tendsto G l (𝓝 Glim)) :
    Tendsto (fun i => PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i) -
      PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i)) l
      (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a Glim - PParabolic.Obstacle.Internal.shiftedFluxLp p b Glim)) := by
  have hAarg : Tendsto (fun i => a + G i) l (𝓝 (a + Glim)) :=
    tendsto_const_nhds.add hG
  have hBarg : Tendsto (fun i => b + G i) l (𝓝 (b + Glim)) :=
    tendsto_const_nhds.add hG
  have hA := ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_pFluxLp_continuous hn p).tendsto
    (a + Glim)).comp hAarg
  have hB := ((PParabolic.Existence.Internal.Resolutivity.Dirichlet.source_pFluxLp_continuous hn p).tendsto
    (b + Glim)).comp hBarg
  have hAshift : Tendsto (fun i => PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i)) l
      (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a Glim)) := by
    change Tendsto (fun i => PParabolic.Equation.Internal.pFluxLp p (a + G i) - PParabolic.Equation.Internal.pFluxLp p a) l
      (𝓝 (PParabolic.Equation.Internal.pFluxLp p (a + Glim) - PParabolic.Equation.Internal.pFluxLp p a))
    exact hA.sub_const _
  have hBshift : Tendsto (fun i => PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i)) l
      (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p b Glim)) := by
    change Tendsto (fun i => PParabolic.Equation.Internal.pFluxLp p (b + G i) - PParabolic.Equation.Internal.pFluxLp p b) l
      (𝓝 (PParabolic.Equation.Internal.pFluxLp p (b + Glim) - PParabolic.Equation.Internal.pFluxLp p b))
    exact hB.sub_const _
  exact hAshift.sub hBshift

/-- For `p ≤ 2`, assuming `hδ` and `hσ` make both parameters tend to zero,
`hRa` and `hRb` identify the dual-space fields with the regularized shifted
fluxes, and `hG` gives convergence of the shared gradient, their difference
converges to the difference of the unregularized shifted fluxes. -/
private theorem c26_regularized_cross_flux_error_tendsto
    {ι : Type*} (l : Filter ι) {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {n : ℕ}
    (hn : 1 ≤ n) (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (a b : Lp (PParabolic.HilbertVec n) p.q μ)
    (G : ι → Lp (PParabolic.HilbertVec n) p.q μ) (Glim : Lp (PParabolic.HilbertVec n) p.q μ)
    (δ σ : ι → NNReal)
    (hδ : Tendsto (fun i => (δ i : ℝ)) l (𝓝 0))
    (hσ : Tendsto (fun i => (σ i : ℝ)) l (𝓝 0))
    (Ra Rb : ι → Lp (PParabolic.HilbertVec n) p.dual.q μ)
    (hRa : ∀ i, Ra i =
      ((PParabolic.Existence.Internal.shiftedFlux_integrability hn p (δ i)
        (by intro hgt; exact False.elim ((not_lt_of_ge hp) hgt))
        a (fun y => G i y) (Lp.memLp a) (Lp.memLp (G i)) 0 0).1).toLp
          (fun y => PParabolic.Existence.Internal.shiftedFlux p (δ i) a y (G i y)))
    (hRb : ∀ i, Rb i =
      ((PParabolic.Existence.Internal.shiftedFlux_integrability hn p (σ i)
        (by intro hgt; exact False.elim ((not_lt_of_ge hp) hgt))
        b (fun y => G i y) (Lp.memLp b) (Lp.memLp (G i)) 0 0).1).toLp
          (fun y => PParabolic.Existence.Internal.shiftedFlux p (σ i) b y (G i y)))
    (hG : Tendsto G l (𝓝 Glim)) :
    Tendsto (fun i => Ra i - Rb i) l
      (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p a Glim - PParabolic.Obstacle.Internal.shiftedFluxLp p b Glim)) := by
  have hα : 0 < p.val - 1 := sub_pos.mpr p.one_lt
  have hδpow : Tendsto (fun i => (δ i : ℝ) ^ (p.val - 1)) l (𝓝 0) := by
    have hh := ((Real.continuous_rpow_const hα.le).tendsto (0 : ℝ)).comp hδ
    simpa only [Function.comp_def, Real.zero_rpow hα.ne'] using hh
  have hσpow : Tendsto (fun i => (σ i : ℝ) ^ (p.val - 1)) l (𝓝 0) := by
    have hh := ((Real.continuous_rpow_const hα.le).tendsto (0 : ℝ)).comp hσ
    simpa only [Function.comp_def, Real.zero_rpow hα.ne'] using hh
  have hconst : ‖Lp.const p.dual.q μ (1 : ℝ)‖ =
      μ.real Set.univ ^ (1 / p.conjugate) := by
    rw [Lp.norm_const' p.dual.q μ (1 : ℝ)
      p.dual.q_ne_zero p.dual.q_lt_top.ne,
      p.dual.q_toReal, norm_one, one_mul, p.dual_val]
  let K : ℝ := 2 * (2 : ℝ) ^ (2 - p.val) *
    (μ.real Set.univ) ^ (1 / p.conjugate)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hEa : Tendsto (fun i => ‖Ra i - PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i)‖)
      l (𝓝 0) := by
    have hKδ : Tendsto (fun i => K * (δ i : ℝ) ^ (p.val - 1)) l (𝓝 0) := by
      simpa using hδpow.const_mul K
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hKδ
      (fun i => norm_nonneg _)
    intro i
    let Mδ := PParabolic.Existence.Internal.shiftedFlux_integrability hn p (δ i)
      (by intro hgt; exact False.elim ((not_lt_of_ge hp) hgt))
      a (fun y => G i y) (Lp.memLp a) (Lp.memLp (G i)) 0 0
    have hRaAE : Ra i =ᵐ[μ] fun y => PParabolic.Existence.Internal.shiftedFlux p (δ i) a y (G i y) := by
      rw [hRa i]
      exact Mδ.1.coeFn_toLp
    have hbaseAE' : PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a (G i) =ᵐ[μ]
        fun y => PParabolic.Existence.Internal.shiftedFlux p 0 a y (G i y) := by
      filter_upwards [PParabolic.Existence.Internal.Replacement.coeFn_shiftedFluxLp p a (G i)] with y hy
      simpa only [PParabolic.Equation.Internal.Replacement.shiftedFlux, PParabolic.Existence.Internal.shiftedFlux,
        PParabolic.Equation.Internal.regularizedFlux_zero_parameter] using hy
    have hdef : PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i) =
        PParabolic.Existence.Internal.Replacement.shiftedFluxLp p a (G i) := rfl
    have hbaseAE : PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i) =ᵐ[μ]
        fun y => PParabolic.Existence.Internal.shiftedFlux p 0 a y (G i y) := by
      rw [hdef]
      exact hbaseAE'
    have hpoint : ∀ᵐ y ∂μ,
        ‖(Ra i - PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i)) y‖ ≤
          (2 * (2 : ℝ) ^ (2 - p.val) * (δ i : ℝ) ^ (p.val - 1)) *
            ‖Lp.const p.dual.q μ (1 : ℝ) y‖ := by
      filter_upwards [Lp.coeFn_sub (Ra i) (PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i)),
        hRaAE, hbaseAE, Lp.coeFn_const p.dual.q μ (1 : ℝ)] with y hsub hreg hbase hunit
      change (Ra i - PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i)) y =
        (Ra i) y - (PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i)) y at hsub
      change Lp.const p.dual.q μ (1 : ℝ) y = 1 at hunit
      rw [hsub, hreg, hbase, hunit]
      have hB3 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_shifted_flux_parameter_error p hp hn
        (fun y => a y) (fun y => G i y) y (δ i) 0
      have hz0 : ((0 : NNReal) : ℝ) ^ (p.val - 1) = 0 := by
        simp [Real.zero_rpow hα.ne']
      rw [hz0, add_zero] at hB3
      simpa only [norm_one, mul_one] using hB3
    have hnorm := Lp.norm_le_mul_norm_of_ae_le_mul hpoint
    calc
      ‖Ra i - PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i)‖ ≤
          (2 * (2 : ℝ) ^ (2 - p.val) * (δ i : ℝ) ^ (p.val - 1)) *
            ‖Lp.const p.dual.q μ (1 : ℝ)‖ := hnorm
      _ = K * (δ i : ℝ) ^ (p.val - 1) := by
        rw [hconst]
        dsimp [K]
        ring
  have hEb : Tendsto (fun i => ‖Rb i - PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i)‖)
      l (𝓝 0) := by
    have hKσ : Tendsto (fun i => K * (σ i : ℝ) ^ (p.val - 1)) l (𝓝 0) := by
      simpa using hσpow.const_mul K
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hKσ
      (fun i => norm_nonneg _)
    intro i
    let Mσ := PParabolic.Existence.Internal.shiftedFlux_integrability hn p (σ i)
      (by intro hgt; exact False.elim ((not_lt_of_ge hp) hgt))
      b (fun y => G i y) (Lp.memLp b) (Lp.memLp (G i)) 0 0
    have hRbAE : Rb i =ᵐ[μ] fun y => PParabolic.Existence.Internal.shiftedFlux p (σ i) b y (G i y) := by
      rw [hRb i]
      exact Mσ.1.coeFn_toLp
    have hbaseAE' : PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b (G i) =ᵐ[μ]
        fun y => PParabolic.Existence.Internal.shiftedFlux p 0 b y (G i y) := by
      filter_upwards [PParabolic.Existence.Internal.Replacement.coeFn_shiftedFluxLp p b (G i)] with y hy
      simpa only [PParabolic.Equation.Internal.Replacement.shiftedFlux, PParabolic.Existence.Internal.shiftedFlux,
        PParabolic.Equation.Internal.regularizedFlux_zero_parameter] using hy
    have hdef : PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i) =
        PParabolic.Existence.Internal.Replacement.shiftedFluxLp p b (G i) := rfl
    have hbaseAE : PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i) =ᵐ[μ]
        fun y => PParabolic.Existence.Internal.shiftedFlux p 0 b y (G i y) := by
      rw [hdef]
      exact hbaseAE'
    have hpoint : ∀ᵐ y ∂μ,
        ‖(Rb i - PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i)) y‖ ≤
          (2 * (2 : ℝ) ^ (2 - p.val) * (σ i : ℝ) ^ (p.val - 1)) *
            ‖Lp.const p.dual.q μ (1 : ℝ) y‖ := by
      filter_upwards [Lp.coeFn_sub (Rb i) (PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i)),
        hRbAE, hbaseAE, Lp.coeFn_const p.dual.q μ (1 : ℝ)] with y hsub hreg hbase hunit
      change (Rb i - PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i)) y =
        (Rb i) y - (PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i)) y at hsub
      change Lp.const p.dual.q μ (1 : ℝ) y = 1 at hunit
      rw [hsub, hreg, hbase, hunit]
      have hB3 := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_shifted_flux_parameter_error p hp hn
        (fun y => b y) (fun y => G i y) y (σ i) 0
      have hz0 : ((0 : NNReal) : ℝ) ^ (p.val - 1) = 0 := by
        simp [Real.zero_rpow hα.ne']
      rw [hz0, add_zero] at hB3
      simpa only [norm_one, mul_one] using hB3
    have hnorm := Lp.norm_le_mul_norm_of_ae_le_mul hpoint
    calc
      ‖Rb i - PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i)‖ ≤
          (2 * (2 : ℝ) ^ (2 - p.val) * (σ i : ℝ) ^ (p.val - 1)) *
            ‖Lp.const p.dual.q μ (1 : ℝ)‖ := hnorm
      _ = K * (σ i : ℝ) ^ (p.val - 1) := by
        rw [hconst]
        dsimp [K]
        ring
  have hbase := c26_unregularized_shifted_flux_difference_tendsto l hn p
    a b G Glim hG
  have hsum : Tendsto
      (fun i => ‖Ra i - PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i)‖ +
        ‖Rb i - PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i)‖) l (𝓝 0) := by
    simpa using hEa.add hEb
  have hErr : Tendsto
      (fun i => ‖(Ra i - Rb i) -
        (PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i) - PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i))‖)
      l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun i => norm_nonneg _)
    intro i
    calc
      ‖(Ra i - Rb i) -
          (PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i) - PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i))‖ =
          ‖(Ra i - PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i)) -
            (Rb i - PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i))‖ := by congr 1; abel
      _ ≤ ‖Ra i - PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i)‖ +
          ‖Rb i - PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i)‖ := norm_sub_le _ _
  have hdiff : Tendsto (fun i => (Ra i - Rb i) -
      (PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i) - PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i))) l
      (𝓝 (0 : Lp (PParabolic.HilbertVec n) p.dual.q μ)) := by
    have hErr' : Tendsto (fun i => ‖((Ra i - Rb i) -
        (PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i) - PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i))) -
          (0 : Lp (PParabolic.HilbertVec n) p.dual.q μ)‖) l (𝓝 0) := by
      simpa only [sub_zero] using hErr
    exact (tendsto_iff_norm_sub_tendsto_zero).2 hErr'
  have hfinal := hdiff.add hbase
  have hfun : (fun i => Ra i - Rb i) = (fun i =>
      ((Ra i - Rb i) -
        (PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i) - PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i))) +
        (PParabolic.Obstacle.Internal.shiftedFluxLp p a (G i) - PParabolic.Obstacle.Internal.shiftedFluxLp p b (G i))) := by
    funext i
    abel
  simpa only [← hfun, zero_add] using hfinal

/-- For `p ≤ 2`, there is a positive constant such that, under the stated
measure, time, source, and background bounds, any two regularized solution
families whose coefficient norms satisfy the stated bound obey the flux-error
stability estimate. Their paths, gradients, and dual flux error converge as
the parameter tends to zero, and the same estimate holds for the limits. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c26_c22_smooth_background_limit_transfer
    {n : ℕ} (p : PParabolic.Exponent) (hp : p.val ≤ 2)
    (m T Q B : ℝ) (hm : 0 ≤ m) (hT : 0 ≤ T) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : PParabolic.ShiftedObstacleData n p),
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d).real Set.univ = m → d.T = T → ‖d.q‖ = Q →
      ∀ (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N)
        (b : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (hb : ContDiffOn ℝ (⊤ : ℕ∞) b N)
        (hNc : closure (PParabolic.Existence.Resolutivity.Obstacle.cDataCylinder d.center d.radius d.T) ⊆ N)
        (zA : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ))
        (zB : ∀ δ : C24Parameter, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc 1 (by simp [hp])) hp δ)),
      (eLpNorm d.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal +
        (eLpNorm b p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)).toReal ≤ B →
      let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
      let U₁ : C24Parameter → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp zA
      let U₂ : C24Parameter → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc 1 (by simp [hp])) hp zB
      let G₁ : C24Parameter → Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp zA
      let G₂ : C24Parameter → Lp (PParabolic.HilbertVec n) p.q μ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc 1 (by simp [hp])) hp zB
      let aLp : Lp (PParabolic.HilbertVec n) p.q μ := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_aExtension_memLp d).toLp d.aExtension
      let bLp : Lp (PParabolic.HilbertVec n) p.q μ := (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_continuousOn_closure_memLp d b (hb.continuousOn.mono hNc)).toLp b
      ∃ limA limB : PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T × Lp (PParabolic.HilbertVec n) p.q μ,
      ∃ E : C24Parameter → Lp (PParabolic.HilbertVec n) p.dual.q μ,
        Tendsto U₁ C24Limit (𝓝 limA.1) ∧
        Tendsto G₁ C24Limit (𝓝 limA.2) ∧
        Tendsto U₂ C24Limit (𝓝 limB.1) ∧
        Tendsto G₂ C24Limit (𝓝 limB.2) ∧
        (∀ δ, E δ =ᵐ[μ] fun y =>
          PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y (G₂ δ y) -
            PParabolic.Existence.Internal.shiftedFlux p δ.val b y (G₂ δ y)) ∧
        Tendsto E C24Limit
          (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p aLp limB.2 - PParabolic.Obstacle.Internal.shiftedFluxLp p bLp limB.2)) ∧
        (∀ δ, sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
            ‖U₁ δ t - U₂ δ t‖ ^ 2)) + ‖G₁ δ - G₂ δ‖ ^ 2 ≤ C * ‖E δ‖ ^ 2) ∧
        sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
          ‖limA.1 t - limB.1 t‖ ^ 2)) + ‖limA.2 - limB.2‖ ^ 2 ≤
          C * ‖PParabolic.Obstacle.Internal.shiftedFluxLp p aLp limB.2 -
            PParabolic.Obstacle.Internal.shiftedFluxLp p bLp limB.2‖ ^ 2 := by
  classical
  obtain ⟨C, hC, hFamily⟩ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_singular_stability_source
    (n := n) p hp m T Q B hm hT hB
  refine ⟨C, hC, ?_⟩
  intro d hMass hTime hQnorm N hN b hb hNc zA zB hBounds
  let μ := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let _ : IsFiniteMeasure μ := inferInstance
  let aLp : Lp (PParabolic.HilbertVec n) p.q μ :=
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_aExtension_memLp d).toLp d.aExtension
  let bMem : MemLp b p.q μ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22_continuousOn_closure_memLp d b (hb.continuousOn.mono hNc)
  let bLp : Lp (PParabolic.HilbertVec n) p.q μ := bMem.toLp b
  let U₁ : C24Parameter → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath d hp zA
  let U₂ : C24Parameter → PParabolic.FunctionSpaces.Evolution.HPath d.D 0 d.T :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyPath (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc 1 (by simp [hp])) hp zB
  let G₁ : C24Parameter → Lp (PParabolic.HilbertVec n) p.q μ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient d hp zA
  let G₂ : C24Parameter → Lp (PParabolic.HilbertVec n) p.q μ :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24CarrierFamilyGradient
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc 1 (by simp [hp])) hp zB
  let Ra : C24Parameter → Lp (PParabolic.HilbertVec n) p.dual.q μ := fun δ =>
    ((PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p δ.val
      (by intro hgt; exact False.elim ((not_lt_of_ge hp) hgt))
      (fun y => aLp y) (fun y => G₂ δ y) (Lp.memLp aLp) (Lp.memLp (G₂ δ)) 0 0).1).toLp
      (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val (fun y => aLp y) y (G₂ δ y))
  let Rb : C24Parameter → Lp (PParabolic.HilbertVec n) p.dual.q μ := fun δ =>
    ((PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p δ.val
      (by intro hgt; exact False.elim ((not_lt_of_ge hp) hgt))
      (fun y => bLp y) (fun y => G₂ δ y) (Lp.memLp bLp) (Lp.memLp (G₂ δ)) 0 0).1).toLp
      (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val (fun y => bLp y) y (G₂ δ y))
  have hRa : ∀ δ, Ra δ =
      ((PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p δ.val
        (by intro hgt; exact False.elim ((not_lt_of_ge hp) hgt))
        aLp (fun y => G₂ δ y) (Lp.memLp aLp) (Lp.memLp (G₂ δ)) 0 0).1).toLp
          (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val aLp y (G₂ δ y)) := by
    intro δ
    rfl
  have hRb : ∀ δ, Rb δ =
      ((PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p δ.val
        (by intro hgt; exact False.elim ((not_lt_of_ge hp) hgt))
        bLp (fun y => G₂ δ y) (Lp.memLp bLp) (Lp.memLp (G₂ δ)) 0 0).1).toLp
          (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val bLp y (G₂ δ y)) := by
    intro δ
    rfl
  have hCompleteA := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_carrier_family_step1_source d hp zA
  have hCompleteB := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24_carrier_family_step1_source
    (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc 1 (by simp [hp])) hp zB
  rcases hCompleteA with ⟨_, _, hLimitA⟩
  rcases hCompleteB with ⟨_, _, hLimitB⟩
  rcases hLimitA with ⟨limA, hlimA, _⟩
  rcases hLimitB with ⟨limB, hlimB, _⟩
  have hpos : Set.Ioi (0 : NNReal) ∈
      nhdsWithin 0 (Set.Ioi (0 : NNReal)) := self_mem_nhdsWithin
  have hlt : Set.Iio (1 : NNReal) ∈
      nhdsWithin 0 (Set.Ioi (0 : NNReal)) :=
    (eventually_lt_nhds (show (0 : NNReal) < 1 by norm_num)).filter_mono
      nhdsWithin_le_nhds
  have hrange : Set.range (Subtype.val : C24Parameter → NNReal) ∈
      nhdsWithin 0 (Set.Ioi (0 : NNReal)) := by
    apply Filter.mem_of_superset (inter_mem hpos hlt)
    rintro x ⟨hx0, hx1⟩
    exact ⟨⟨x, hx0, le_of_lt hx1⟩, rfl⟩
  have hmap : Filter.map (Subtype.val : C24Parameter → NNReal) C24Limit =
      nhdsWithin 0 (Set.Ioi (0 : NNReal)) :=
    Filter.map_comap_of_mem hrange
  have hNeBot : NeBot C24Limit := by
    apply (Filter.map_neBot_iff (f := (Subtype.val : C24Parameter → NNReal))).mp
    rw [hmap]
    infer_instance
  have hval : Tendsto (Subtype.val : C24Parameter → NNReal) C24Limit
      (nhdsWithin 0 (Set.Ioi (0 : NNReal))) := Filter.map_comap_le
  have hval0 : Tendsto (Subtype.val : C24Parameter → NNReal) C24Limit
      (𝓝 (0 : NNReal)) := hval.mono_right nhdsWithin_le_nhds
  have hvalReal : Tendsto (fun δ : C24Parameter => (δ.val : ℝ)) C24Limit
      (𝓝 0) := by
    simpa only [NNReal.coe_zero] using NNReal.tendsto_coe.mpr hval0
  have hEstimate : ∀ δ : C24Parameter,
      sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
        ‖U₁ δ t - U₂ δ t‖ ^ 2)) + ‖G₁ δ - G₂ δ‖ ^ 2 ≤
          C * ‖Ra δ - Rb δ‖ ^ 2 ∧
      (Ra δ - Rb δ) =ᵐ[μ] fun y =>
        PParabolic.Existence.Internal.shiftedFlux p δ.val d.aExtension y (G₂ δ y) -
          PParabolic.Existence.Internal.shiftedFlux p δ.val b y (G₂ δ y) := by
    intro δ
    let dδ := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt d hp δ
    have hσ : if p.val ≤ 2 then 0 < δ.val ∧ δ.val ≤ 1 else δ.val = 0 := by
      simp [hp, δ.property]
    have hData : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData dδ N hN b hb hNc δ.val hσ =
        PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData d N hN b hb hNc 1 (by simp [hp])) hp δ := by
      rfl
    let r2 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSol (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c22SecondData dδ N hN b hb hNc δ.val hσ) :=
      hData ▸ zB δ
    have hmass : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure dδ).real Set.univ = m := by
      exact hMass
    have hTdata : dδ.T = T := hTime
    have hQdata : ‖dδ.q‖ = Q := hQnorm
    have hnorms : (eLpNorm dδ.aExtension p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure dδ)).toReal +
        (eLpNorm b p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure dδ)).toReal ≤ B := by
      exact hBounds
    have hsrc := hFamily dδ hmass hTdata hQdata N hN b hb hNc
      δ.val hσ (zA δ) r2 hnorms
    have hgradNorm : ‖G₁ δ - G₂ δ‖ =
        (eLpNorm (fun y => G₁ δ y - G₂ δ y) p.q μ).toReal := by
      rw [Lp.norm_def]
      exact congrArg ENNReal.toReal
        (eLpNorm_congr_ae (Lp.coeFn_sub (G₁ δ) (G₂ δ)))
    have hRaAE : Ra δ =ᵐ[μ] fun y =>
        PParabolic.Existence.Internal.shiftedFlux p δ.val dδ.aExtension y (G₂ δ y) := by
      rw [hRa δ]
      have h := (PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p δ.val
        (by intro hgt; exact False.elim ((not_lt_of_ge hp) hgt))
        (fun y => aLp y) (fun y => G₂ δ y) (Lp.memLp aLp) (Lp.memLp (G₂ δ)) 0 0).1
      filter_upwards [h.coeFn_toLp,
        (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_aExtension_memLp d).coeFn_toLp] with y hflux ha
      have ha' : aLp y = dδ.aExtension y := by
        simpa [aLp, dδ, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c24DataAt] using ha
      calc
        _ = PParabolic.Existence.Internal.shiftedFlux p δ.val aLp y (G₂ δ y) := hflux
        _ = PParabolic.Existence.Internal.shiftedFlux p δ.val dδ.aExtension y (G₂ δ y) := by
          change PParabolic.Equation.Internal.regularizedFlux p δ.val (aLp y + G₂ δ y) -
            PParabolic.Equation.Internal.regularizedFlux p δ.val (aLp y) =
            PParabolic.Equation.Internal.regularizedFlux p δ.val (dδ.aExtension y + G₂ δ y) -
            PParabolic.Equation.Internal.regularizedFlux p δ.val (dδ.aExtension y)
          rw [ha']
    have hRbAE : Rb δ =ᵐ[μ] fun y =>
        PParabolic.Existence.Internal.shiftedFlux p δ.val b y (G₂ δ y) := by
      rw [hRb δ]
      have h := (PParabolic.Existence.Internal.shiftedFlux_integrability d.dimension_pos p δ.val
        (by intro hgt; exact False.elim ((not_lt_of_ge hp) hgt))
        (fun y => bLp y) (fun y => G₂ δ y) (Lp.memLp bLp) (Lp.memLp (G₂ δ)) 0 0).1
      filter_upwards [h.coeFn_toLp, bMem.coeFn_toLp] with y hflux hbval
      have hbval' : bLp y = b y := by
        change bLp y = b y at hbval
        exact hbval
      calc
        _ = PParabolic.Existence.Internal.shiftedFlux p δ.val bLp y (G₂ δ y) := hflux
        _ = PParabolic.Existence.Internal.shiftedFlux p δ.val b y (G₂ δ y) := by
          change PParabolic.Equation.Internal.regularizedFlux p δ.val (bLp y + G₂ δ y) -
            PParabolic.Equation.Internal.regularizedFlux p δ.val (bLp y) =
            PParabolic.Equation.Internal.regularizedFlux p δ.val (b y + G₂ δ y) -
            PParabolic.Equation.Internal.regularizedFlux p δ.val (b y)
          rw [hbval']
    have hErrorAE : (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val dδ.aExtension y (G₂ δ y) -
        PParabolic.Existence.Internal.shiftedFlux p δ.val b y (G₂ δ y)) =ᵐ[μ]
        fun y => (Ra δ - Rb δ) y := by
      filter_upwards [hRaAE, hRbAE,
        Lp.coeFn_sub (Ra δ) (Rb δ)] with y ha hbval hsub
      change (Ra δ - Rb δ) y = (Ra δ) y - (Rb δ) y at hsub
      calc
        _ = (Ra δ) y - (Rb δ) y := by rw [← ha, ← hbval]
        _ = (Ra δ - Rb δ) y := hsub.symm
    have herrorNorm : ‖Ra δ - Rb δ‖ =
        (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val dδ.aExtension y (G₂ δ y) -
          PParabolic.Existence.Internal.shiftedFlux p δ.val b y (G₂ δ y)) p.dual.q μ).toReal := by
      rw [Lp.norm_def]
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae hErrorAE.symm)
    change sSup (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T =>
      ‖U₁ δ t - U₂ δ t‖ ^ 2)) +
        (eLpNorm (fun y => G₁ δ y - G₂ δ y) p.q μ).toReal ^ 2 ≤
      C * (eLpNorm (fun y => PParabolic.Existence.Internal.shiftedFlux p δ.val dδ.aExtension y (G₂ δ y) -
        PParabolic.Existence.Internal.shiftedFlux p δ.val b y (G₂ δ y)) p.dual.q μ).toReal ^ 2 at hsrc
    rw [← hgradNorm, ← herrorNorm] at hsrc
    exact ⟨hsrc, hErrorAE.symm⟩
  have hE : Tendsto (fun δ : C24Parameter => Ra δ - Rb δ) C24Limit
      (𝓝 (PParabolic.Obstacle.Internal.shiftedFluxLp p aLp limB.2 -
        PParabolic.Obstacle.Internal.shiftedFluxLp p bLp limB.2)) :=
    Wiener.Resolutivity.Obstacle.c26_regularized_cross_flux_error_tendsto C24Limit d.dimension_pos p hp
      aLp bLp G₂ limB.2 (fun δ => δ.val) (fun δ => δ.val)
      hvalReal hvalReal Ra Rb hRa hRb hlimB.2.1
  have hStable := @Wiener.Resolutivity.Obstacle.c26_c22_lp_error_stability_passes_to_filter_limits
    C24Parameter C24Limit hNeBot n p d.D d.T d.T_pos.le μ U₁ U₂ G₁ G₂
    (fun δ => Ra δ - Rb δ) C limA.1 limB.1 limA.2 limB.2
    (PParabolic.Obstacle.Internal.shiftedFluxLp p aLp limB.2 -
      PParabolic.Obstacle.Internal.shiftedFluxLp p bLp limB.2)
    hlimA.1 hlimB.1 hlimA.2.1 hlimB.2.1 hE (fun δ => (hEstimate δ).1)
  exact ⟨limA, limB, (fun δ => Ra δ - Rb δ),
    hlimA.1, hlimA.2.1, hlimB.1, hlimB.2.1,
    (fun δ => (hEstimate δ).2), hE, (fun δ => (hEstimate δ).1), hStable⟩

end Wiener.Resolutivity.Obstacle
end
