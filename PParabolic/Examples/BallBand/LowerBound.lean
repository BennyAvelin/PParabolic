/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.BallBand.AdmissibleSource
import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples
namespace Wiener.Examples.BallBand
end Wiener.Examples.BallBand

public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace Wiener.Examples.BallBand

/-- Exact mass of the literal ball-band density on the closed conductor.
-/
private theorem ball_band_source_mass {n : ℕ} (p a g r sigma : ℝ) (y : PParabolic.Space n)
    (t₀ t₁ : ℝ) (ht : t₀ < t₁) :
    (∫ z in closure (PParabolic.Examples.euclideanBallAt y (sigma*r)) ×ˢ Icc t₀ t₁,
      PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p a g r sigma y (Icc t₀ t₁) z ∂volume) =
      a ^ (p-1) * g * r ^ (-p) *
        (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall y (sigma*r))).toReal * (t₁-t₀) := by
  classical
  let X := PParabolic.FunctionSpaces.quantitativePhysicalBall y (sigma*r)
  let A := X ×ˢ Icc t₀ t₁
  let M := a ^ (p-1) * g * r ^ (-p)
  let K := closure (PParabolic.Examples.euclideanBallAt y (sigma*r)) ×ˢ Icc t₀ t₁
  let f := PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p a g r sigma y (Icc t₀ t₁)
  have hA : MeasurableSet A := (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall y (sigma*r)).measurableSet.prod measurableSet_Icc
  have hformula : f = A.indicator (fun _ => M) := by
    funext z
    by_cases hz : PParabolic.spatialLength (z.1-y) < sigma*r ∧ z.2 ∈ Icc t₀ t₁
    · have hzA : z ∈ A := hz
      simp only [f,PParabolic.Examples.Internal.Examples.BallBand.ballBandSource, if_pos hz, indicator_of_mem hzA, M]
    · have hzA : z ∉ A := hz
      simp only [f,PParabolic.Examples.Internal.Examples.BallBand.ballBandSource, if_neg hz, indicator_of_notMem hzA]
  have hzero : ∀ z ∉ K, f z = 0 := by
    intro z hz
    rw [hformula]
    apply indicator_of_notMem
    intro hzA
    apply hz
    exact ⟨subset_closure hzA.1,hzA.2⟩
  calc
    (∫ z in K, f z ∂volume) = ∫ z, f z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hzero
    _ = ∫ z, A.indicator (fun _ => M) z ∂volume := by rw [hformula]
    _ = (volume A).toReal * M := by rw [integral_indicator_const M hA]; rfl
    _ = M * (volume X).toReal * (t₁-t₀) := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ht.le)]
      ring
    _ = _ := rfl

/-- Assuming the radial integrability, nonnegativity, monotonicity, and weak
solution properties `staged_radial_profile`, capacity of a ball throughout a
closed time interval has a positive lower-bound constant fixed before the
spatial, temporal, height, and containing-ball data. The corresponding theorem
in `BallBand.Final` supplies this profile using `ball_band_radial_profile`
from `BallBand.RadialWeak`.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.BallBand.g_ball_band
    (staged_radial_profile :
      ∀ {n : ℕ}, 2 ≤ n → (p : PParabolic.Exponent) → 1 < p.val → p.val < n →
      (r sigma g : ℝ) → 0 < r → 0 < sigma → sigma < 1 → 0 < g →
      (y : PParabolic.Space n) →
      (∀ x : PParabolic.Space n, IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p.val (sigma*r))
        (Set.Ioi (PParabolic.spatialLength (x-y)))) ∧
      (∀ x, 0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      (∀ x x', PParabolic.spatialLength (x-y) ≤ PParabolic.spatialLength (x'-y) →
        PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x' ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      PParabolic.Examples.Internal.Examples.BallBand.IsBallBandRadialWeakSolution p r sigma y g (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g))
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
  dsimp only
  have hmass := PParabolic.Examples.Internal.Examples.g_ball_band_mass_constant p.val sigma hn p.one_lt hpUpper hsigma hsigma1
  refine ⟨hmass.2.1,?_⟩
  intro L r s a y t₀ t₁ hL hr hs ha ht hJ hball
  let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val :=
    (lt_or_gt_of_ne hneq2).elim (fun h => Or.inl ⟨hpc,h⟩) Or.inr
  have hcap := PParabolic.Examples.Internal.Examples.BallBand.ball_band_source_mass_le_capacity staged_radial_profile hn p hpc hpUpper hneq2
    hpStanding sigma hsigma hsigma1 L r s a y t₀ t₁ hL hr hs ha ht hJ hball
  dsimp only at hcap
  have hmassEq := Wiener.Examples.BallBand.ball_band_source_mass p.val a
    (PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1) r sigma y t₀ t₁ ht
  have hscale := hmass.2.2 r a (t₁-t₀) hr ha (sub_pos.mpr ht) y
  rw [PParabolic.Examples.Internal.Examples.BallBand.ballBandCapacityData] at hcap
  dsimp only at hcap
  rw [hmassEq,hscale] at hcap
  exact hcap

end Wiener.Examples.BallBand
