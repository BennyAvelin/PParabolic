/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module


public import PParabolic.Examples.BallBand.AdmissibleSource
public import PParabolic.Examples.BallBand.MassConstant
public import PParabolic.Examples.BallBand.SingularRatio
public import PParabolic.Examples.BallBand.RadialProfile
public import PParabolic.Examples.BallBand.SourceSolution
public import PParabolic.Examples.Geometry.ClosedBall
public import PParabolic.Capacity.CompactCapacity
public import PParabolic.Capacity.IntrinsicCapacity
public import PParabolic.Analysis.Series.SeriesDivergence
public import PParabolic.Equation.Scaling.IntrinsicGeometry
import PParabolic.Examples.BallBand.ComparisonBounds
import PParabolic.Examples.BallBand.EnergyBound
import PParabolic.Examples.BallBand.GlobalZeroTrace
import PParabolic.Examples.BallBand.LowerBound
import PParabolic.Examples.BallBand.Normalized
import PParabolic.Examples.BallBand.Admissibility
import PParabolic.Examples.BallBand.FixedIncrement
import PParabolic.Examples.BallBand.RadialWeak
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples
namespace Wiener.Examples.BallBand
end Wiener.Examples.BallBand

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open Wiener.Sufficiency Wiener.Capacity Wiener.Selection
open scoped ENNReal Topology

namespace Wiener.Examples.BallBand

/-- The radial profile has the stated kernel integrability, sign,
monotonicity, and weak-solution properties. -/
private theorem ballBandRadialProfileClaim :
    ∀ {n : ℕ}, 2 ≤ n → (p : PParabolic.Exponent) → 1 < p.val → p.val < n →
      (r sigma g : ℝ) → 0 < r → 0 < sigma → sigma < 1 → 0 < g →
      (y : PParabolic.Space n) →
      (∀ x : PParabolic.Space n, IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p.val (sigma*r))
        (Set.Ioi (PParabolic.spatialLength (x-y)))) ∧
      (∀ x, 0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      (∀ x x', PParabolic.spatialLength (x-y) ≤ PParabolic.spatialLength (x'-y) →
        PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x' ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      PParabolic.Examples.Internal.Examples.BallBand.IsBallBandRadialWeakSolution p r sigma y g (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g) :=
  fun {n} hn p _hpLower hpUpper r sigma g hr hsigma hsigma1 hg y =>
    PParabolic.Examples.Internal.Examples.ball_band_radial_profile (n := n) hn p hpUpper r sigma g
      hr hsigma hsigma1 hg y

/-- Assuming `hsol` states that `u` solves the zero-data source equation on the
given horizon, comparison bounds its values by the radial profile. -/
private theorem ball_band_comparison_bounds_final
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpUpper : p.val < n) (hneq2 : p.val ≠ 2)
    (sigma : ℝ) (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (L r s a : ℝ) (y : PParabolic.Space n) (t₀ t₁ : ℝ)
    (hL : 4 < L) (hr : 0 < r) (hs : 0 < s) (ha : 0 < a)
    (ht₀t₁ : t₀ < t₁) (hJ : Set.Icc t₀ t₁ ⊆ Set.Ioo (-5*s) s)
    (hball : closure (PParabolic.Examples.euclideanBallAt y (sigma*r)) ⊆
      PParabolic.euclideanBall (n := n) (8*L*r))
    (T : ℝ) (hT : -5*s < T)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8*L*r)) (-5*s) T)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L*r))
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8*L*r))
      (lt_trans (div_lt_div_of_pos_left (by positivity)
        (by positivity : (0 : ℝ) < (n : ℝ)+1) (by linarith)) hpc) hT 0
      (fun x t _ => PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a
        (PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1)
        r sigma y (Set.Icc t₀ t₁) (x,t.val)) u) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5*s) T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (8*L*r)),
        0 ≤ u t x ∧
        u t x ≤ a * PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y
          (PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1) x ∧
        a * PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y
          (PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1) x ≤ a := by
  exact PParabolic.Examples.Internal.Examples.BallBand.ball_band_comparison_bounds
    ballBandRadialProfileClaim hn p hpc hpUpper hneq2 sigma hsigma hsigma1
    L r s a y t₀ t₁ hL hr hs ha ht₀t₁ hJ hball T hT u hsol

/-- Assuming `hsol` supplies the zero-data source solution on every horizon,
this theorem constructs a common global energy profile and bounds its energy. -/
private theorem ball_band_energy_bound_final
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpUpper : p.val < n) (hneq2 : p.val ≠ 2)
    (sigma : ℝ) (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (L r s a : ℝ) (y : PParabolic.Space n) (t₀ t₁ : ℝ)
    (hL : 4 < L) (hr : 0 < r) (hs : 0 < s) (ha : 0 < a)
    (ht : t₀ < t₁) (hJ : Icc t₀ t₁ ⊆ Ioo (-5*s) s)
    (hball : closure (PParabolic.Examples.euclideanBallAt y (sigma*r)) ⊆ PParabolic.euclideanBall (n := n) (8*L*r))
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (u : ∀ (T : ℝ), -5*s < T → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8*L*r)) (-5*s) T)
    (hsol : ∀ (T : ℝ) (hT : -5*s < T),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L*r))
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8*L*r)) hp hT
        0 (fun x t _ => PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a
          (PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1)
          r sigma y (Icc t₀ t₁) (x,t.val)) (u T hT)) :
    ∃ U : PParabolic.Space n × ℝ → ℝ, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.euclideanBall (8*L*r) ×ˢ Ioi (-5*s)) U ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.euclideanBall (8*L*r) ×ˢ Ioi (-5*s)) U H ∧
      (∀ (T : ℝ) (hT : s < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5*s) T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L*r))]
          (u T (by linarith)).interior t) ∧
      (∀ (T : ℝ) (_hT : s < T), PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (8*L*r)) (-5*s) T U H) ∧
      Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (PParabolic.euclideanBall (8*L*r) ×ˢ Ioi (-5*s))) ∧
      (∫ z in PParabolic.euclideanBall (8*L*r) ×ˢ Ioi (-5*s), ‖H z‖ ^ p.val) ≤
        a^p.val * PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1 * r^(-p.val) *
          (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (sigma*r))).toReal * (t₁-t₀) := by
  exact PParabolic.Examples.Internal.Examples.BallBand.ball_band_energy_bound
    ballBandRadialProfileClaim hn p hpc hpUpper hneq2 sigma hsigma hsigma1
    L r s a y t₀ t₁ hL hr hs ha ht hJ hball hp u hsol

/-- Admissible source measure and zero-trace source profile.
-/
private theorem ball_band_admissible_source_final
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpUpper : p.val < n) (hneq2 : p.val ≠ 2)
    (hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (sigma : ℝ) (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (L r s a : ℝ) (y : PParabolic.Space n) (t₀ t₁ : ℝ)
    (hL : 4 < L) (hr : 0 < r) (hs : 0 < s) (ha : 0 < a)
    (ht₀t₁ : t₀ < t₁) (hJ : Icc t₀ t₁ ⊆ Ioo (-5*s) s)
    (hball : closure (PParabolic.Examples.euclideanBallAt y (sigma*r)) ⊆ PParabolic.euclideanBall (n := n) r) :
    let g := PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1
    let f := PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a g r sigma y (Icc t₀ t₁)
    let d := PParabolic.Examples.Internal.Examples.BallBand.ballBandCapacityData L r s sigma a y t₀ t₁ hL hr hs ha hball hJ
    let Ω := PParabolic.Capacity.continuation d
    let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun z => ENNReal.ofReal (f z)))
    IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
    ν.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
    ∃ w : PParabolic.Space n × ℝ → ℝ, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (8*L*r)),
      MemLp z p.q (volume.restrict (Ioi (-5*s))) ∧
      (∀ᵐ t ∂volume.restrict (Ioi (-5*s)),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L*r))] fun x => w (x,t)) ∧
      (∃ v : ∀ S : ℝ, s < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L*r)) (-5*s) S,
        (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L*r))
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8*L*r))
          (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
          (by linarith) 0 (fun x t _ => f (x,t.val)) (v S hS)) ∧
        (∀ S hS, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5*s) S,
          (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L*r))] (v S hS).interior t)) ∧
      Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L*r))))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter (-5*s) s) (𝓝 0) ∧
      (w =ᵐ[volume.restrict (PParabolic.euclideanBall (8*L*r) ×ˢ Ioo (-5*s) t₀)] fun _ => 0) ∧
      (∀ z : Ω, 0 ≤ w z.val ∧ w z.val ≤ a) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω w ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω w H ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val) (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) ν ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val z) = ∫ z : Ω, φ.val z.val ∂ν) ∧
      ν (Subtype.val ⁻¹' d.compactSet) = ENNReal.ofReal (∫ z in d.compactSet, f z ∂volume) ∧
      ν (Subtype.val ⁻¹' d.compactSet) ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding d ∧
      (∫ z in d.compactSet, f z ∂volume) ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding d).toReal := by
  exact PParabolic.Examples.Internal.Examples.BallBand.ball_band_admissible_source
    ballBandRadialProfileClaim hn p hpc hpUpper hneq2 hpStanding
    sigma hsigma hsigma1 L r s a y t₀ t₁ hL hr hs ha ht₀t₁ hJ hball

/-- Capacity lower bound for a closed ball and a time interval.
-/
private theorem ball_band_lower_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpUpper : p.val < n) (hneq2 : p.val ≠ 2)
    (sigma : ℝ) (hsigma : 0 < sigma) (hsigma1 : sigma < 1) :
    let c := PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p.val sigma hn p.one_lt hpUpper hsigma hsigma1
    0 < c ∧ ∀ (L r s a : ℝ) (y : PParabolic.Space n) (t₀ t₁ : ℝ)
      (hL : 4 < L) (hr : 0 < r) (hs : 0 < s) (ha : 0 < a)
      (_ht : t₀ < t₁) (hJ : Icc t₀ t₁ ⊆ Ioo (-5*s) s)
      (hball : closure (PParabolic.Examples.euclideanBallAt y (sigma*r)) ⊆ PParabolic.euclideanBall (n := n) r),
      let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
        (lt_or_gt_of_ne hneq2).elim (fun h => Or.inl ⟨hpc,h⟩) Or.inr
      let d := PParabolic.Examples.Internal.Examples.BallBand.ballBandCapacityData L r s sigma a y t₀ t₁ hL hr hs ha hball hJ
      c * a ^ (p.val-1) * (t₁-t₀) * r ^ ((n:ℝ)-p.val) ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding d).toReal := by
  exact PParabolic.Examples.Internal.Examples.BallBand.g_ball_band
    ballBandRadialProfileClaim hn p hpc hpUpper hneq2 sigma hsigma hsigma1

/-- Normalized intrinsic ball-band capacity lower bound.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.BallBand.g_normalized_ball_band_final
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpUpper : p.val < n) (hneq2 : p.val ≠ 2)
    (sigma : ℝ) (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) (_hj : 1 ≤ j)
    (q : ℝ) (hq : 0 < q) (_hqa : q ≤ a) (y : PParabolic.Space n)
    (hball : closure (PParabolic.Examples.euclideanBallAt y (sigma*PParabolic.intrinsicRadius p j q hq)) ⊆
      PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq)) :
    let r := PParabolic.intrinsicRadius p j q hq
    let s := PParabolic.intrinsicTime j
    let hJ : Icc (-4*s) (-2*s) ⊆ Ioo (-5*s) s := by
      intro t ht
      have hs := (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1
      constructor <;> linarith [ht.1,ht.2]
    let d := PParabolic.Examples.Internal.Examples.BallBand.ballBandCapacityData T.scale r s sigma a y (-4*s) (-2*s)
      T.four_lt_scale (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).2.1
      (PParabolic.Equation.Internal.Sufficiency.intrinsic_radius_identity p j q hq).1 ha hball hJ
    let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      (lt_or_gt_of_ne hneq2).elim (fun h => Or.inl ⟨hpc,h⟩) Or.inr
    (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding d).toReal / (q*r^n) ≥
      2 * PParabolic.Examples.Internal.Examples.g_ball_band_c_sigma p.val sigma hn p.one_lt hpUpper hsigma hsigma1 *
        (a/q) ^ (p.val-1) := by
  exact PParabolic.Examples.Internal.Examples.BallBand.g_normalized_ball_band
    Wiener.Examples.BallBand.ballBandRadialProfileClaim hn p hpc hpUpper hneq2 sigma hsigma hsigma1
    T a ha j _hj q hq _hqa y hball

/-- Ball-band test is admissible for every intrinsic data set.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.BallBand.singular_ratio_admissible
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpUpper : p.val < n) (hneq2 : p.val ≠ 2)
    (sigma : ℝ) (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (j : ℕ) (hj : 1 ≤ j)
    (q : ℝ) (hq : 0 < q)
    (hqeta : q ≤ PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn p.one_lt hpUpper
      hsigma hsigma1 T.threshold_pos * a) (y : PParabolic.Space n)
    (hball : closure (PParabolic.Examples.euclideanBallAt y (sigma*PParabolic.intrinsicRadius p j q hq)) ⊆
      PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq))
    (hK : closure (PParabolic.Examples.euclideanBallAt y (sigma*PParabolic.intrinsicRadius p j q hq)) ×ˢ
      Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j) ⊆ PParabolic.intrinsicTestSet T j q hq) :
    let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      (lt_or_gt_of_ne hneq2).elim (fun h => Or.inl ⟨hpc,h⟩) Or.inr
    q ∈ Ioc (0:ℝ) a ∧
    PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p hpStanding T a ha j q hq > T.threshold*q*(PParabolic.intrinsicRadius p j q hq)^n ∧
    q ∈ PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hpStanding T a ha j ∧
    q ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha j := by
  exact PParabolic.Examples.Internal.Examples.BallBand.g_singular_ratio_admissibility
    Wiener.Examples.BallBand.ballBandRadialProfileClaim hn p hpc hpUpper hneq2 sigma hsigma hsigma1
    T a ha j hj q hq hqeta y hball hK

/-- A fixed positive tail increment forces Wiener-series divergence.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.BallBand.singular_ratio_fixed_q_divergence
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpUpper : p.val < n) (hneq2 : p.val ≠ 2)
    (sigma : ℝ) (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a) (q : ℝ) (hq : 0 < q)
    (hqeta : q ≤ PParabolic.Examples.Internal.Examples.g_ball_band_eta_sigma p.val sigma T.threshold hn p.one_lt hpUpper
      hsigma hsigma1 T.threshold_pos * a)
    (j₀ : ℕ) (hj₀ : 1 ≤ j₀)
    (hgeometry : ∀ j : ℕ, j₀ ≤ j → ∃ y : PParabolic.Space n,
      closure (PParabolic.Examples.euclideanBallAt y (sigma*PParabolic.intrinsicRadius p j q hq)) ⊆
        PParabolic.euclideanBall (PParabolic.intrinsicRadius p j q hq) ∧
      closure (PParabolic.Examples.euclideanBallAt y (sigma*PParabolic.intrinsicRadius p j q hq)) ×ˢ
        Icc (-4*PParabolic.intrinsicTime j) (-2*PParabolic.intrinsicTime j) ⊆ PParabolic.intrinsicTestSet T j q hq) :
    let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
      (lt_or_gt_of_ne hneq2).elim (fun h => Or.inl ⟨hpc,h⟩) Or.inr
    (∀ j : ℕ, j₀ ≤ j → q ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha j) ∧
    PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha) := by
  exact PParabolic.Examples.Internal.Examples.BallBand.g_singular_ratio_fixed_q_divergence
    Wiener.Examples.BallBand.ballBandRadialProfileClaim hn p hpc hpUpper hneq2 sigma hsigma hsigma1
    T a ha q hq hqeta j₀ hj₀ hgeometry

end Wiener.Examples.BallBand
