/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Moser.Degenerate.CutoffEnergy
public import PParabolic.Regularity.Moser.Cutoff.Cylinders
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Moser
end Wiener.LocalEnergy.Moser
namespace Wiener.LocalEnergy.Moser.Degenerate
end Wiener.LocalEnergy.Moser.Degenerate


/-! The cutoff applied on a strictly interior physical energy window. -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace Wiener.LocalEnergy.Moser.Degenerate

/-- Strictly interior ambient radius containing the constructed cutoff support. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius (sigma rho : ℝ) : ℝ :=
  PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorRadius (1+sigma) (1+rho)

/-- Strictly positive ambient bottom below the cutoff's initial zero plateau. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyBottom (sigma rho : ℝ) : ℝ :=
  PParabolic.Regularity.Internal.LocalEnergy.Moser.cutoffInteriorBottom ((1-rho)/2) ((1-sigma)/2)

/-- Original weak PDE data give the actual cutoff energy, uniformly in every
interior top time. The outer radius one and bottom zero require no additional
energy membership at the source boundary. -/
private theorem exists_window_energy_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : PParabolic.Space n × ℝ → ℝ)
      (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.euclideanBall 2) 0 1 v g →
      ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1, 1 ≤ v y ∧ v y ≤ M) →
      ∀ sigma rho eps c : ℝ, 0 ≤ sigma → sigma < rho → rho ≤ 1 →
      1 ≤ eps → PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyBottom sigma rho < c → c < 1 →
      essSup (fun t => ∫ x in PParabolic.euclideanBall (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho),
        v (x,t)^(1+eps)*PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff sigma rho (x,t)^p.val)
        (volume.restrict (Ioo (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyBottom sigma rho) c)) +
      (∫ y, v y^(eps-1)*‖g y‖^p.val*PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff sigma rho y^p.val
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho))
          (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyBottom sigma rho) c) ≤
      C*(1+eps)^p.val/(rho-sigma)^p.val *
        (∫ y, v y^(p.val-1+eps) ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho) := by
  obtain ⟨CE, hCE, henergy⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.exists_bounded_cutoff_energy_constant n hn p hp
  obtain ⟨CK, hCK, hcutoff⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_degenerateCutoff_bound p
  refine ⟨CE*CK, mul_pos hCE hCK, ?_⟩
  intro v g H M hrange sigma rho eps c hs hsr hr heps hc hc1
  have hrad : 1+sigma < 1+rho := by linarith only [hsr]
  have hrad0 : 0 ≤ 1+sigma := by linarith only [hs]
  have htime : (1-rho)/2 < (1-sigma)/2 := by linarith only [hsr]
  have hbottom : 0 < PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyBottom sigma rho :=
    lt_of_le_of_lt (by linarith only [hr]) (PParabolic.Regularity.Internal.LocalEnergy.Moser.lt_cutoffInteriorBottom htime)
  have hspace : closure (PParabolic.euclideanBall (n := n) (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho)) ⊆
      PParabolic.euclideanBall 2 := by
    apply (PParabolic.Regularity.Internal.LocalEnergy.Moser.closure_cutoffInteriorBall_subset hrad).trans
    intro x hx
    change PParabolic.spatialLength x < 2
    exact lt_of_lt_of_le (show PParabolic.spatialLength x < 1+rho from hx) (by linarith only [hr])
  have hUc := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall n (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho)
  have hU := PParabolic.Analysis.isOpen_euclideanBall (n := n) (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho)
  let K := CK/(rho-sigma)^p.val
  have hK : 0 ≤ K := (div_pos hCK (Real.rpow_pos_of_pos (sub_pos.mpr hsr) _)).le
  obtain ⟨_, _, hest⟩ := henergy (PParabolic.euclideanBall 2)
    (PParabolic.euclideanBall (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho)) 0 1 (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyBottom sigma rho) c
    v (PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff sigma rho) g (PParabolic.Analysis.isOpen_euclideanBall 2) H hU hUc hspace
    hbottom hc hc1 M eps K hrange heps hK
    (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_degenerateCutoff n sigma rho).contDiffOn
    (fun y _ => PParabolic.Regularity.Internal.LocalEnergy.Moser.degenerateCutoff_bounds sigma rho y)
    (fun t _ => PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spaceTimeCutoff_slice_interior hrad0 hrad
      ((1-rho)/2) ((1-sigma)/2) t)
    (by
      obtain ⟨d, hd, hzero⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.spaceTimeCutoff_bottom (n := n)
        (r := 1+sigma) (R := 1+rho) htime c
      exact ⟨d, hd, fun x _ t ht => hzero x t ht⟩)
    (Eventually.of_forall (fun y => by
      have hb := hcutoff n sigma rho hs hsr hr y
      change _ ≤ CK/(rho-sigma)^p.val
      linarith only [hb]))
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyRadius sigma rho))
      (PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.energyBottom sigma rho) c ≤ PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho := by
    apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
    · exact subset_closure.trans (PParabolic.Regularity.Internal.LocalEnergy.Moser.closure_cutoffInteriorBall_subset hrad)
    · intro t ht
      exact ⟨(PParabolic.Regularity.Internal.LocalEnergy.Moser.lt_cutoffInteriorBottom htime).trans ht.1, ht.2.trans hc1⟩
  have hi := PParabolic.Regularity.Internal.LocalEnergy.Moser.Degenerate.source_power_integrable H.toHasLocalEnergy hrange hr (p.val-1+eps)
  have hr0 : 0 ≤ᵐ[PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) rho] (fun y => v y^(p.val-1+eps)) := by
    have hsub : PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) rho ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 2) 0 1 := by
      apply PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
      · intro x hx
        change PParabolic.spatialLength x < 2
        exact lt_of_lt_of_le (show PParabolic.spatialLength x < 1+rho from hx) (by linarith only [hr])
      · intro t ht
        exact ⟨lt_of_le_of_lt (by linarith only [hr]) ht.1, ht.2⟩
    have hrr : ∀ᵐ y ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure (n := n) rho, 1 ≤ v y ∧ v y ≤ M :=
      ae_mono hsub hrange
    exact hrr.mono (fun _ hy => Real.rpow_nonneg (zero_le_one.trans hy.1) _)
  have hInt := integral_mono_measure hmeasure hr0 hi
  have hcoef : 0 ≤ CE*(1+eps)^p.val*K :=
    mul_nonneg (mul_nonneg hCE.le (Real.rpow_nonneg (by linarith only [heps]) _)) hK
  calc
    _ ≤ CE*(1+eps)^p.val*K * _ := hest
    _ ≤ CE*(1+eps)^p.val*K * (∫ y, v y^(p.val-1+eps) ∂PParabolic.Regularity.LocalEnergy.Moser.degenerateMeasure rho) :=
      mul_le_mul_of_nonneg_left hInt hcoef
    _ = _ := by dsimp only [K]; ring

end Wiener.LocalEnergy.Moser.Degenerate
