/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Supersolutions.LocalEnergy.Degenerate.PlateauPersistence
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.FunctionSpaces.API.EnergyWitnessAndLateralAgreement
public import PParabolic.Supersolutions.Classes
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
public import PParabolic.Supersolutions.API.HasComparisonInitialTraceAtLeast
public import PParabolic.Supersolutions.LocalEnergy.Singular.PlateauComparison
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Analysis.Geometry.EssentialLowerLimitTranslation

/-! Proof module for `PParabolic.exists_plateau_loss_of_energy_trace`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierB

theorem exists_plateau_loss_of_energy_trace {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (_hp : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (x0 : Space n) (R b s S : ℝ), 0 < R → 0 < b → s < S →
      ∀ (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      IsWeakSupersolutionWith p
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v G →
      (∃ M : ℝ, ∀ᵐ y ∂volume.restrict
        (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S),
        0 ≤ v y ∧ v y ≤ M) →
      Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S
        (fun y => v (x0+y.1,y.2)) (fun y => G (x0+y.1,y.2)) →
      Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S (fun y => v (x0+y.1,y.2)) →
      ∀ z : spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S,
        spatialLength (z.val.1-x0) ≤ R/2 →
        ((b-C*((z.val.2-s)/R^p.val)^(1/(2-p.val)) : ℝ) : EReal) ≤
          essLiminf (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z := by
  let pp : {p : Exponent // p.val < 2} := ⟨p, _hp⟩
  obtain ⟨C, Cbar, hC, _hCbar, hbody⟩ :=
    Supersolutions.Internal.LocalEnergy.exists_singular_plateau_comparison n hn pp
  refine ⟨C, hC, ?_⟩
  intro x0 R b s S hR hb hsS v G hv hbound hsource htrace z hz
  obtain ⟨M, hM⟩ := hbound
  have htranslated := _root_.PParabolic.IsWeakSupersolutionWith.Internal.translate_physicalBall_to_center_with_bounds p x0 R s S M hR hsS v G hv hM
  have hv0 := htranslated.1
  have hbound0 := htranslated.2
  rw [spaceTimeCylinder, FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hv0 hbound0
  have hresult := hbody R b s S hR hb hsS
    (fun y => v (x0+y.1,y.2)) (fun y => G (x0+y.1,y.2))
    hv0 ⟨M, hbound0⟩ hsource htrace
  have hz0 : (z.val.1 - x0, z.val.2) ∈ euclideanBall R ×ˢ Ioo s S := by
    constructor
    · have hzball0 : z.val.1 ∈ FunctionSpaces.quantitativePhysicalBall x0 R :=
        z.property.1
      change spatialLength (z.val.1 - x0) < R at hzball0
      have hzball : z.val.1 - x0 ∈ euclideanBall R := by
        change spatialLength (z.val.1 - x0) < R
        exact hzball0
      exact hzball
    · exact z.property.2
  have hcenter := hresult.2.2.2.2 (z.val.1 - x0) hz z.val.2 z.property.2 hz0
  have hcanon :=
    _root_.PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_translate_physicalBall x0 R s S hR hsS v z
  have hset : euclideanBall R ×ˢ Ioo s S =
      spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall (0 : Space n) R) s S := by
    rw [spaceTimeCylinder, FunctionSpaces.Internal.quantitativePhysicalBall_zero]
  have hcanon' :
      essLiminf (euclideanBall R ×ˢ Ioo s S)
          (fun y => v (x0+y.1,y.2))
          ⟨(z.val.1 - x0, z.val.2), hz0⟩ =
        essLiminf (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z := by
    unfold essLiminf at hcanon ⊢
    dsimp only [Subtype.val] at hcanon ⊢
    rw [← hset] at hcanon
    exact hcanon
  exact hcenter.trans_eq hcanon'

end PParabolic.Internal.TierB
