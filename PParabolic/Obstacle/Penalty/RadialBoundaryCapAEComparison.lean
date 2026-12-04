/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.RadialBoundaryCap
import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeIdentity
import PParabolic.Obstacle.Penalty.Existence
import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
import PParabolic.Equation.Weak.Testing.NonnegativeDensity
import PParabolic.Elliptic.EllipticBoundaryDecay.SingularClock
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
open Set MeasureTheory Wiener Wiener.Evolution
open scoped ENNReal Topology
namespace Wiener.Evolution.Penalty
open Filter Wiener.Replacement

private theorem boundaryCap_flux_test_nonneg {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
    (hv : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ v.scalarLp x) :
    0 ≤ ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient p a r R x)) (v.gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hmG, _, _, _, _, _, _, hpos⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties hn p a r R ha hr hrR
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
  have hA : MemLp (fun x => PParabolic.Equation.pFlux p (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient (n := n) p a r R x))
      p.dual.q (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) :=
    PParabolic.Equation.Internal.memLp_pFlux p (hmG.mono_exponent (show p.q ≤ ∞ from le_top))
  let A := hA.toLp (fun x => PParabolic.Equation.pFlux p (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient (n := n) p a r R x))
  let L := PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (ho := PParabolic.Analysis.isOpen_euclideanBall R)
    (hb := PParabolic.Analysis.isBounded_euclideanBall R) A
  have he (w : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)) :
      L w = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient p a r R x)) (w.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) := by
    change PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual A w = _
    rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
    apply integral_congr_ae
    filter_upwards [hA.coeFn_toLp] with x hx
    rw [hx]
  have hneg : -L v ≤ 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.nonpos_on_dirichlet_of_nonpos_on_nonneg_supportedSmooth
      L.continuous.neg (fun φ hφ hc hs hφ0 => by
        change -L (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth φ hφ hc hs) ≤ 0
        rw [he]
        have heq : (∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient p a r R x))
            ((PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p)
              (ho := PParabolic.Analysis.isOpen_euclideanBall R) (hb := PParabolic.Analysis.isBounded_euclideanBall R)
              φ hφ hc hs).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
            ∫ x in PParabolic.euclideanBall R,
              inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient p a r R x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) := by
          apply integral_congr_ae
          filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ofSupportedSmooth_gradient_ae
            (hn := hn) (hb := PParabolic.Analysis.isBounded_euclideanBall R) φ hφ hc hs] with x hx
          rw [hx]
        rw [heq]
        exact neg_nonpos.mpr (hpos φ hφ hc hs hφ0)) v hv
  rw [he] at hneg
  exact neg_nonpos.mp hneg

private theorem constant_full_energy_witness {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {b T : ℝ} (hbt : b < T)
    (q : PParabolic.FunctionSpaces.ValueLp D) (z : PParabolic.Sobolev p ho)
    (hz : (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] q) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp (ContinuousMap.const _ q)
      (fun _ : PParabolic.FunctionSpaces.Evolution.Time b T => z) (fun _ => 0) := by
  refine ⟨memLp_const z, memLp_const 0, Eventually.of_forall (fun _ => hz), ?_⟩
  intro v φ hφ _hcφ hsφ
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ q ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
    -(∫ _t : PParabolic.FunctionSpaces.Evolution.Time b T, (0 : ℝ) * φ _t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  rw [integral_const_mul, PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hbt.le,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hφ.differentiable (by simp) x)
      ((hφ.continuous_deriv (by simp)).intervalIntegrable b T)]
  have hb0 : φ b = 0 := image_eq_zero_of_notMem_tsupport (fun hx => (hsφ hx).1.false)
  have hT0 : φ T = 0 := image_eq_zero_of_notMem_tsupport (fun hx => (hsφ hx).2.false)
  rw [hb0, hT0, sub_self, mul_zero]
  simp only [zero_mul, integral_zero, neg_zero]

/-- The source cap comparison at every closed energy time, before selecting
any continuous space-time representative. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_le_boundary_cap_ae {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (a r R b T : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (N : ℕ) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      u t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x := by
  let D := PParabolic.euclideanBall (n := n) R
  let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) R
  let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) R
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let F := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap (n := n) p a r R
  let G := PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCapGradient (n := n) p a r R
  obtain ⟨_, _, _, _, _, _, _, _, hwF, hmF, hmG, hinner, _, hbF, _, _, _, _⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.boundary_cap_explicit_properties hn p a r R ha hr hrR
  have hFm : MemLp F p.q (PParabolic.FunctionSpaces.spatialMeasure D) := hmF.mono_exponent le_top
  have hGm : MemLp G p.q (PParabolic.FunctionSpaces.spatialMeasure D) := hmG.mono_exponent le_top
  have hF2 : MemLp F 2 (PParabolic.FunctionSpaces.spatialMeasure D) := hmF.mono_exponent le_top
  let q := hF2.toLp F
  have hq : (q : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] F := hF2.coeFn_toLp
  let pair : PParabolic.FunctionSpaces.SobolevLpPair p D := WithLp.toLp p.q (hFm.toLp F, hGm.toLp G)
  have hpair : PParabolic.FunctionSpaces.Internal.IsSobolevPair p D pair := by
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hwF) hFm.coeFn_toLp.symm)
    intro i
    filter_upwards [hGm.coeFn_toLp] with x hx
    exact (congrArg (fun v : PParabolic.HilbertVec n => v i) hx).symm
  let z : PParabolic.Sobolev p ho := ⟨pair, hpair⟩
  have hzF : (z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] F := hFm.coeFn_toLp
  have hzG : (z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] G := hGm.coeFn_toLp
  let P : PParabolic.FunctionSpaces.Evolution.HPath D b T := ContinuousMap.const _ q
  have hP : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P (fun _ => z) (fun _ => 0) :=
    Wiener.Evolution.Penalty.constant_full_energy_witness hn p ho hb hp hbt q z (hzF.trans hq.symm)
  obtain ⟨zu, du, hw⟩ := hu.2
  have hF0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ F x := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact (hbF x hx.le).1
  have hnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ P.interior t x := by
    filter_upwards with t
    filter_upwards [hq, hF0] with x hx h0
    change 0 ≤ q x
    rwa [hx]
  obtain ⟨w, hwLp, hwH, hwG⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.exists_reaction_full_positivePart hp hw hP hnonneg
  have hψF (x : PParabolic.Space n) (hx : x ∈ D) (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ψ (x, t.val) ≤ F x := by
    by_cases hxr : PParabolic.spatialLength x ≤ r
    · rw [show F x = a from hinner x hxr]
      exact (hψbounds _).2
    · have hzψ : ψ (x, t.val) = 0 := image_eq_zero_of_notMem_tsupport
        (fun hs => hxr (hsψ hs).1.le)
      rw [hzψ]
      exact (hbF x hx.le).1
  have hpairs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (du t - (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)) (w t) ≤ 0 := by
    filter_upwards [hw.2.2.2.2, hwH, hwG] with t hEq hH hGrad
    have hHeq : (u - P).interior t - 0 = u.interior t - q := by
      change (u.interior t - q) - 0 = u.interior t - q
      rw [sub_zero]
    rw [hHeq] at hH
    have hWv : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x) = max (u.interior t x - F x) 0 := by
      rw [hH]
      filter_upwards [Lp.coeFn_posPart (u.interior t - q), Lp.coeFn_sub (u.interior t) q, hq] with x hx hs hqx
      rw [hx, hs, Pi.sub_apply, hqx]
    have hW0 : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (w t).scalarLp x := by
      filter_upwards [hWv, (w t).toValueLp_ae hp] with x hx hs
      rw [← hs, hx]
      exact le_max_right _ _
    have hload : (∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hWv, ae_restrict_mem ho.measurableSet] with x hx hxD
      change PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ x t (u.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x) = 0
      rw [hx]
      by_cases hxu : u.interior t x ≤ F x
      · rw [max_eq_right (sub_nonpos.mpr hxu), mul_zero]
      · have hsrc : ψ (x, t.val) - max (u.interior t x) 0 ≤ 0 :=
          sub_nonpos.mpr ((hψF x hxD t).trans ((lt_of_not_ge hxu).le.trans (le_max_left _ _)))
        rw [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty, max_eq_right hsrc, mul_zero, zero_mul]
    have hstat : 0 ≤ ∫ x, inner ℝ (PParabolic.Equation.pFlux p (z.val.snd x)) ((w t).gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      have heq : (∫ x, inner ℝ (PParabolic.Equation.pFlux p (z.val.snd x)) ((w t).gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G x)) ((w t).gradientLp x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        apply integral_congr_ae
        filter_upwards [hzG] with x hx
        rw [hx]
      rw [heq]
      exact Wiener.Evolution.Penalty.boundaryCap_flux_test_nonneg hn p a r R ha hr hrR (w t) hW0
    have hmono : 0 ≤ (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).gradientLp x)) ((w t).gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) - ∫ x, inner ℝ (PParabolic.Equation.pFlux p (z.val.snd x)) ((w t).gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [← integral_sub
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zu t).gradientLp) (Lp.memLp (w t).gradientLp))
        (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp z.val.snd) (Lp.memLp (w t).gradientLp))]
      apply integral_nonneg_of_ae
      filter_upwards [hGrad] with x hx
      rw [← inner_sub_left, hx]
      split_ifs
      · exact PParabolic.Equation.Internal.pFlux_monotone p _ _
      · simp only [inner_zero_right, Pi.zero_apply, le_refl]
    have h := hEq (w t)
    rw [hload] at h
    change du t (w t) - 0 ≤ 0
    linarith only [h, hstat, hmono]
  obtain ⟨_, hEnergy⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt (u - P) 0
    (hw.2.1.sub hP.2.1) hwLp
    (hw.2.2.2.1.sub hp hP.2.2.2 hw.2.1 hP.2.1) hwH
  have hInitial : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((u - P) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) 0 = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [hq, hF0, Lp.coeFn_sub (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (P (PParabolic.FunctionSpaces.Evolution.initialTime hbt)),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hqx hFx hs hz
    change (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) - q) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x
    change (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) - q) x = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x - q x at hs
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hz
    rw [hs, hz, hu.1, hz, hqx]
    exact sub_nonpos.mpr hFx
  intro t
  have hEt := hEnergy (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  rw [hInitial, sub_zero] at hEt
  have hI : (∫ τ, (du τ - (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)) (w τ)
      ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    integral_nonpos_of_ae (hpairs.filter_mono (ae_mono Measure.restrict_le_self))
  have he0 := le_antisymm (hEt.trans_le hI) (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg ((u - P) t) 0)
  have horder := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp he0
  filter_upwards [horder, Lp.coeFn_sub (u t) (P t), Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D), hq]
    with x hx hs hz hqx
  change (u t - q) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x at hx
  change (u t - q) x = u t x - q x at hs
  change (0 : PParabolic.FunctionSpaces.ValueLp D) x = (0 : ℝ) at hz
  rw [hs, hz, hqx] at hx
  exact sub_nonpos.mp hx


end Wiener.Evolution.Penalty
