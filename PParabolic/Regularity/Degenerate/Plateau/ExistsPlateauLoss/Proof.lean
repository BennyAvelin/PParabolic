/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Classes
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Supersolutions.API.HasComparisonInitialTraceAtLeast

import PParabolic.Regularity.Degenerate.Plateau.ExistsPlateauLoss.ShiftedBarrierComparison
import PParabolic.Regularity.Singular.PlateauShiftedBarrier

/-! Proof of the plateau-loss theorem (manuscript, `lem:persistence`). -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierB

/-- Proof module for exists_plateau_loss, (manuscript, `subsec:preservation-lower`). -/
theorem exists_plateau_loss {n : ℕ} (_hn : 2 ≤ n)
    (p : Exponent) (_hp : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ v : Space n × ℝ → ℝ,
      IsWeakSupersolution p
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
        0 ≤ v y ∧ v y ≤ M) →
      HasInitialTraceAtLeast x0 R b s S v →
      ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
        spatialLength (z.val.1-x0) ≤ R/2 →
        ((b-C*((z.val.2-s)/R^p.val)^(1/(2-p.val)) : ℝ) : EReal) ≤
          essLiminf (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z := by
  obtain ⟨Cbar, hCbar, hshifted⟩ := _root_.PParabolic.Internal.TierB.ExistsPlateauLoss.exists_shifted_barrier_le_canonical_representative _hn p _hp
  obtain ⟨C, hC, hinner⟩ := _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_singularLayer_inner_loss_constant p _hp hCbar
  refine ⟨C, hC, ?_⟩
  intro x0 R b s S hR hb hsS v hv hbounded htrace z hz

  let ε : ℕ → ℝ := fun j => ((j : ℝ) + 1)⁻¹
  have hε (j : ℕ) : 0 < ε j := by
    dsimp [ε]
    positivity
  have hεlim : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
    have h : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [ε, one_div] using h

  have hshiftedBound (j : ℕ) :
      ((b-Cbar*(z.val.2-s+ε j)^(1/(2-p.val))*R^(-p.val/(2-p.val))*
        (1-(spatialLength (z.val.1-x0)/R)^(p.val/(p.val-1)))^
          (-p.val/(2-p.val)) : ℝ) : EReal) ≤
        essLiminf
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z := by
    exact hshifted x0 R b s S hR hb hsS v hv hbounded htrace
      (ε j) (hε j) z hz

  have hlossBound (j : ℕ) :
      ((b-C*((z.val.2-s+ε j)/R^p.val)^(1/(2-p.val)) : ℝ) : EReal) ≤
        essLiminf
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z := by
    have hinner' := hinner n R s (z.val.2 + ε j) hR
      (by have := hε j; exact lt_of_lt_of_le z.property.2.1 (le_add_of_nonneg_right this.le))
      (z.val.1-x0) hz
    have htime : (z.val.2 + ε j) - s = z.val.2-s+ε j := by ring
    rw [htime] at hinner'
    have hreal :
        b-C*((z.val.2-s+ε j)/R^p.val)^(1/(2-p.val)) ≤
          b-Cbar*(z.val.2-s+ε j)^(1/(2-p.val))*R^(-p.val/(2-p.val))*
            (1-(spatialLength (z.val.1-x0)/R)^(p.val/(p.val-1)))^
              (-p.val/(2-p.val)) := by
      linarith only [hinner']
    exact (EReal.coe_le_coe_iff.mpr hreal).trans (hshiftedBound j)

  have hτ : 0 < z.val.2-s := sub_pos.mpr z.property.2.1
  have hden : 0 < R^p.val := Real.rpow_pos_of_pos hR _
  have hratio : 0 < (z.val.2-s)/R^p.val := div_pos hτ hden
  have htimeTendsto :
      Tendsto (fun j : ℕ => z.val.2-s+ε j) atTop (𝓝 (z.val.2-s)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => z.val.2-s) atTop
        (𝓝 (z.val.2-s))).add hεlim
  have hratioTendsto :
      Tendsto (fun j : ℕ => (z.val.2-s+ε j)/R^p.val) atTop
        (𝓝 ((z.val.2-s)/R^p.val)) := by
    exact htimeTendsto.div_const _
  have hpowerTendsto :
      Tendsto (fun j : ℕ => ((z.val.2-s+ε j)/R^p.val)^(1/(2-p.val))) atTop
        (𝓝 (((z.val.2-s)/R^p.val)^(1/(2-p.val)))) :=
    (Real.continuousAt_rpow_const ((z.val.2-s)/R^p.val) (1/(2-p.val))
      (Or.inl hratio.ne')).tendsto.comp hratioTendsto
  have hlossTendsto :
      Tendsto (fun j : ℕ => b-C*((z.val.2-s+ε j)/R^p.val)^(1/(2-p.val))) atTop
        (𝓝 (b-C*((z.val.2-s)/R^p.val)^(1/(2-p.val)))) := by
    exact tendsto_const_nhds.sub (hpowerTendsto.const_mul C)
  have hlossCastTendsto :
      Tendsto
        (fun j : ℕ => ((b-C*((z.val.2-s+ε j)/R^p.val)^(1/(2-p.val)) : ℝ) : EReal))
        atTop
        (𝓝 ((b-C*((z.val.2-s)/R^p.val)^(1/(2-p.val)) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hlossTendsto
  exact le_of_tendsto_of_tendsto hlossCastTendsto tendsto_const_nhds
    (Eventually.of_forall hlossBound)

end PParabolic.Internal.TierB

