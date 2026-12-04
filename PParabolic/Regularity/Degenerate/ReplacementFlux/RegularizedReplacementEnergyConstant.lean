/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.HomogeneousReplacementEnergyConstant
public import PParabolic.Regularity.Degenerate.ReplacementFlux.ShiftedRaw
public import PParabolic.Regularity.Degenerate.ReplacementFlux.EssSupMass
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity

/-- Positive regularization of the SAME raw homogeneous field has genuine
AE mass smoothing with S+epsilon*volume(B4R), including original S=0. All
membership, positivity, mass and homogeneous-equation hypotheses are derived. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_regularized_J1_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (R b T M S : ℝ), 0 < R → b < T →
      ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (4*R)) b T V G →
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall (4*R)) b T V G →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) b T, 0 ≤ V y ∧ V y ≤ M) →
      essSup (fun t : ℝ => ∫ x in PParabolic.euclideanBall (4*R), V (x,t)) (volume.restrict (Ioo b T)) ≤ S →
      ∀ eps : ℝ, 0 < eps →
      (T-b)*(S+eps*(volume (PParabolic.euclideanBall (n := n) (4*R))).toReal)^(p.val-2) ≤
        c*R^((n:ℝ)*(p.val-2)+p.val) →
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (y.2.val-b)^(-(1:ℝ)/2)*
        (V (y.1,y.2.val)+eps)^(p.val/2)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (2*R)) b T) ∧
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, (y.2.val-b)^(-(1:ℝ)/2)*(V (y.1,y.2.val)+eps)^(p.val/2)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
        C*(S+eps*(volume (PParabolic.euclideanBall (n := n) (4*R))).toReal)^(1+p.val*(p.val-2)/(2*((n:ℝ)*(p.val-2)+p.val)))*(T-b)^(p.val/(2*((n:ℝ)*(p.val-2)+p.val))) := by
  obtain ⟨c,C,hc,hC,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_homogeneous_J1_constant n hn p hp
  refine ⟨c,C,hc,hC,?_⟩
  intro R b T M S hR hbt V G hraw hweak hr hm eps heps hsmall
  have hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)
  obtain ⟨hS,hmass⟩ := PParabolic.Regularity.Internal.Necessity.ae_raw_mass_of_essSup_bound p hb hbt V G hraw M S hr hm
  have hvol : 0 < (volume (PParabolic.euclideanBall (n := n) (4*R))).toReal := by
    simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos (0 : PParabolic.Space n) (mul_pos (by norm_num : (0:ℝ)<4) hR)
  have hSe : 0 < S+eps*(volume (PParabolic.euclideanBall (n := n) (4*R))).toReal :=
    add_pos_of_nonneg_of_pos hS (mul_pos heps hvol)
  have hre : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) b T,
      0 ≤ V y+eps ∧ V y+eps ≤ M+eps := by
    filter_upwards [hr] with y hy
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hshiftMass := PParabolic.Regularity.Internal.Necessity.shifted_raw_mass_bound p hb V G hraw hmass eps
  have hlower : ∀ᵐ t ∂volume.restrict (Ioo b T), 0 ≤ (∫ x in PParabolic.euclideanBall (4*R), (V (x,t)+eps)) := by
    have hs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hre
    filter_upwards [hs] with t ht
    exact integral_nonneg_of_ae (ht.mono fun _ h => h.1)
  have hne : volume.restrict (Ioo b T) ≠ (0 : Measure ℝ) := by
    intro hz
    have hh := Measure.restrict_eq_zero.mp hz
    rw [Real.volume_Ioo,ENNReal.ofReal_eq_zero] at hh
    exact (sub_pos.mpr hbt).not_ge hh
  let : NeZero (volume.restrict (Ioo b T)) := ⟨hne⟩
  have hshiftSup := essSup_le_of_ae_le _ hshiftMass (isCoboundedUnder_le_of_eventually_le _ hlower)
  exact H R b T _ hR hbt hSe (fun y => V y+eps) G
    (PParabolic.Regularity.Internal.Necessity.raw_energy_add_const p (PParabolic.Analysis.isOpen_euclideanBall _) hb V G hraw eps)
    ((PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.add_const (h := hweak) eps)) (M+eps) hre hshiftSup hsmall
end Wiener.Necessity
