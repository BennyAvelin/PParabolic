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
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Analysis.Geometry.EssentialLowerLimitTranslation

/-! Proof module for `PParabolic.exists_plateau_persistence_of_energy_trace`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierB

private theorem b2_essLiminf_congr_domain {n : ℕ}
    {D E : Set (Space n × ℝ)} (hDE : D = E)
    (V : Space n × ℝ → ℝ) (y : Space n × ℝ)
    (hyD : y ∈ D) (hyE : y ∈ E) :
    essLiminf D V ⟨y, hyD⟩ = essLiminf E V ⟨y, hyE⟩ := by
  cases hDE
  rfl

theorem exists_plateau_persistence_of_energy_trace {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (_hp : 2 < p.val) :
    ∃ κ : ℝ, 0 < κ ∧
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
        spatialLength (z.val.1-x0) < R/2 →
        z.val.2 < s+κ*b^(2-p.val)*R^p.val →
        (b : EReal) ≤ essLiminf
          (spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S) v z := by
  obtain ⟨κ, hκ, hcentred⟩ :=
    Regularity.Internal.LocalEnergy.exists_plateau_every_energy_slice n hn ⟨p, _hp⟩
  refine ⟨κ, hκ, ?_⟩
  intro x0 R b s S hR hb hsS v G hweak hbounded henergy htrace
  obtain ⟨M, hbound⟩ := hbounded
  let v0 : Space n × ℝ → ℝ := fun y => v (x0 + y.1, y.2)
  let G0 : Space n × ℝ → HilbertVec n := fun y => G (x0 + y.1, y.2)
  have htranslated := _root_.PParabolic.IsWeakSupersolutionWith.Internal.translate_physicalBall_to_center_with_bounds p x0 R s S M hR hsS v G hweak hbound
  have hweak0 : IsWeakSupersolutionWith p (euclideanBall R ×ˢ Ioo s S) v0 G0 := by
    simpa only [v0, G0, FunctionSpaces.Internal.quantitativePhysicalBall_zero,
      spaceTimeCylinder] using htranslated.1
  have hbound0 : ∀ᵐ y ∂volume.restrict (euclideanBall R ×ˢ Ioo s S),
      0 ≤ v0 y ∧ v0 y ≤ M := by
    simpa only [v0, FunctionSpaces.Internal.quantitativePhysicalBall_zero,
      spaceTimeCylinder] using htranslated.2
  have henergy0 : Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v0 G0 := by
    simpa only [v0, G0] using henergy
  have htrace0 : Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v0 := by
    simpa only [v0] using htrace
  have hresult := hcentred R b s S hR hb hsS v0 G0 hweak0 ⟨M, hbound0⟩ henergy0 htrace0
  intro z hz htime
  let y0 : Space n × ℝ := (z.val.1 - x0, z.val.2)
  let z0 : euclideanBall (R/2) ×ˢ Ioo s (min S (s + κ*b^(2-p.val)*R^p.val)) :=
    ⟨y0, by
      constructor
      · simpa only [y0, euclideanBall, Set.mem_ofPred_eq] using hz
      · exact ⟨z.property.2.1, lt_min z.property.2.2 htime⟩⟩
  have hcent := hresult.2.2.2 z0
  let Q0 := spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall (0 : Space n) R) s S
  let Qx := spaceTimeCylinder (FunctionSpaces.quantitativePhysicalBall x0 R) s S
  have hyQ0 : y0 ∈ Q0 := by
    change spatialLength (y0.1 - 0) < R ∧ y0.2 ∈ Ioo s S
    constructor
    · simpa only [y0, sub_zero, FunctionSpaces.quantitativePhysicalBall,
        Set.mem_ofPred_eq] using z.property.1
    · exact z.property.2
  let z0Q : Q0 := ⟨y0, hyQ0⟩
  have htranslatedCanonical := _root_.PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_translate_physicalBall x0 R s S hR hsS v z
  have hcanonical : essLiminf Q0 v0 z0Q = essLiminf Qx v z := by
    simpa only [Q0, Qx, v0] using htranslatedCanonical
  let z0full : euclideanBall R ×ˢ Ioo s S :=
    ⟨y0, by
      constructor
      · have hlength : spatialLength y0.1 < R :=
          lt_of_lt_of_le hz (by linarith : R/2 ≤ R)
        simpa only [euclideanBall, Set.mem_ofPred_eq] using hlength
      · exact z.property.2⟩
  have hdomain : Q0 = euclideanBall R ×ˢ Ioo s S := by
    simp [Q0, spaceTimeCylinder, FunctionSpaces.Internal.quantitativePhysicalBall_zero]
  have hbridge := b2_essLiminf_congr_domain hdomain v0 y0 hyQ0 z0full.property
  calc
    (b : EReal) ≤ essLiminf (euclideanBall R ×ˢ Ioo s S) v0 z0full := hcent
    _ = essLiminf Q0 v0 z0Q := hbridge.symm
    _ = essLiminf Qx v z := hcanonical

end PParabolic.Internal.TierB
