/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Mass.OuterEvolution
public import PParabolic.Regularity.Singular.Mass.ExtinctionScale
public import PParabolic.Regularity.Singular.Mass.Restart
public import PParabolic.Regularity.Singular.Extinction
public import PParabolic.Regularity.Upper.Energy.Homogeneous
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Mass-dependent extinction for an outer-ball evolution, using intrinsic
rescaling after the initial smoothing estimate. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Evolution

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_extinction_time_constant
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R : ℝ) (_hR : 0 < R) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
      (T : ℝ) (hT : 0 < T) (a : ℝ)
      (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (6*R))) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (6*R)) 0 T),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), 0 ≤ u0 x ∧ u0 x ≤ a) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), x ∉ PParabolic.euclideanBall R → u0 x = 0) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
        (PParabolic.Analysis.isBounded_euclideanBall (6*R)) hp hT u0 (fun _ _ _ => 0) u →
      0 < (∫ x in PParabolic.euclideanBall R, u0 x) →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T,
        C*(R^(p.val-(n:ℝ)*(2-p.val))*(∫ x in PParabolic.euclideanBall R, u0 x)^(2-p.val)) ≤ t.val →
        u t = 0 := by
  obtain ⟨A,hA,hsmooth⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_homogeneous_terminal_smoothing_constant
    n hn p hpLow hpHigh (1/2) (by norm_num) (by norm_num)
  let H := 2*A
  let Q := PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.singularExtinctionConstant n hn p hpHigh
  have hH : 0 < H := mul_pos (by norm_num) hA
  have hQ : 0 < Q := PParabolic.Regularity.Internal.LocalEnergy.Singular.singularExtinctionConstant_pos hn p hpHigh
  let C := 2+Q*H^(2-p.val)
  have hC1 : 1 < C := by
    have hnn : 0 ≤ Q*H^(2-p.val) := by positivity
    dsimp only [C]
    linarith only [hnn]
  refine ⟨C,zero_lt_one.trans hC1,?_⟩
  intro R hR hp T hT a u0 u hb hs hu hm t ht
  let m := ∫ x in PParabolic.euclideanBall R, u0 x
  let t1 := R^(p.val-(n:ℝ)*(2-p.val))*m^(2-p.val)
  have ht1 : 0 < t1 := mul_pos (Real.rpow_pos_of_pos hR _) (Real.rpow_pos_of_pos hm _)
  have ht1T : t1 < T := by
    have hct : t1 < C*t1 := by nlinarith only [hC1,ht1]
    exact hct.trans_le (ht.trans t.property.2)
  obtain ⟨w0,w,hwb,hw,hmass,horder⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_outer_evolution n hn p hp R hR
    T hT a u0 u hb hs hu
  have hlim : 0+t1 ≤ T := by simpa only [zero_add] using ht1T.le
  have hpos : 0 < 0+t1 := by simpa only [zero_add] using ht1
  have hshort := hw.restrictHorizon hpos hlim
  have hsm := hsmooth (PParabolic.euclideanBall (12*R)) (PParabolic.Analysis.isOpen_euclideanBall (12*R))
    (PParabolic.Analysis.isBounded_euclideanBall (12*R))
    (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall (by positivity)) hp (0 : PParabolic.Space n)
    0 (12*R) t1 (max a 0) w0 (w.restrictHorizon hlim) (by positivity) ht1
    (by rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero]) hwb hshort
  let s1 : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T := ⟨t1,ht1.le,ht1T.le⟩
  have heval : (w.restrictHorizon hlim) (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right 0 ht1)) = w s1 := by
    apply congrArg w
    apply Subtype.ext
    exact zero_add t1
  rw [heval,PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero,PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero,
    show (1/2:ℝ)*(12*R) = 6*R by ring,hmass] at hsm
  have hfirst : t1^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*m^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val) =
      m/R^(n:ℝ) := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_restart_smoothing_factor n p hpLow hR hm
  have hsecond : (t1/(12*R)^p.val)^(1/(2-p.val)) ≤ m/R^(n:ℝ) := by
    calc
      _ ≤ (t1/R^p.val)^(1/(2-p.val)) :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left ht1.le (Real.rpow_pos_of_pos hR _)
            (Real.rpow_le_rpow hR.le (by linarith only [hR]) p.pos.le))
          (one_div_nonneg.mpr (sub_pos.mpr hpHigh).le)
      _ = _ := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_restart_radius_factor n p hpHigh hR hm
  have hheight : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), w s1 x ≤ H*m/R^(n:ℝ) := by
    filter_upwards [hsm] with x hx
    have hx' : w s1 x ≤ A*(t1^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
      m^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+(t1/(12*R)^p.val)^(1/(2-p.val))) := hx
    rw [hfirst] at hx'
    calc
      _ ≤ A*(m/R^(n:ℝ)+m/R^(n:ℝ)) := hx'.trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsecond) hA.le)
      _ = _ := by dsimp only [H]; ring
  have hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction (PParabolic.euclideanBall (n := n) (6*R))
      0 T 0 (fun _ _ _ => 0) :=
    ⟨⟨fun _ => measurable_const.nullMeasurable,
      Eventually.of_forall fun _ => continuous_const⟩,
      Eventually.of_forall fun _ => ⟨fun _ => abs_zero.le, antitone_const⟩⟩
  have hbounds := hu.interval_invariant hp hT hg hb
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)
  have hbottom : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
      0 ≤ u s1 x ∧ u s1 x ≤ H*m/R^(n:ℝ) := by
    filter_upwards [hbounds s1,horder s1,hheight] with x hx hox hhx
    exact ⟨hx.1,hox.trans hhx⟩
  have hrestarted := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_restart_solution ht1.le ht1T hu
  have hdelay : Q*R^p.val*(H*m/R^(n:ℝ))^(2-p.val) = Q*H^(2-p.val)*t1 := by
    calc
      _ = Q*(R^p.val*(H*m/R^(n:ℝ))^(2-p.val)) := by ring
      _ = Q*(H^(2-p.val)*t1) :=
        congrArg (Q * ·) (PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_restart_extinction_delay n p hR hm hH.le)
      _ = _ := by ring
  have hthreshold : t1+Q*R^p.val*(H*m/R^(n:ℝ))^(2-p.val) ≤ t.val := by
    rw [hdelay]
    have hc : t1+Q*H^(2-p.val)*t1 ≤ C*t1 := by
      dsimp only [C]
      nlinarith only [ht1]
    exact hc.trans ht
  have ht1t' : t1 ≤ t.val := by
    have hnonneg : 0 ≤ Q*R^p.val*(H*m/R^(n:ℝ))^(2-p.val) := by positivity
    linarith only [hthreshold,hnonneg]
  have hzero := (PParabolic.Regularity.Internal.Legacy.LocalEnergy.Singular.quantitative_singular_extinction hn p hpHigh hp).2 R (H*m/R^(n:ℝ))
    t1 T hR (by positivity) ht1T (u s1) (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartPath u ht1.le)
    hrestarted hbottom ⟨t.val,ht1t',t.property.2⟩ hthreshold
  exact hzero

end Wiener.LocalEnergy.Singular
