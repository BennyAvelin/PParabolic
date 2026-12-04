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

/-! Proof module for the source-energy result (manuscript, `suff:persistence`). -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierB

/-- `has_plateau_source_energy_of_energy_witness` (manuscript, `suff:persistence`): restrict
supplied full-energy data to each inner ball and shorter horizon, retaining their value and
gradient representatives. -/
theorem has_plateau_source_energy_of_energy_witness {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsEnergyExponent n p) (R s S : ℝ)
    (P : FunctionSpaces.Evolution.HPath (euclideanBall (n := n) R) s S)
    (z : FunctionSpaces.Evolution.Time s S → Sobolev p (Analysis.isOpen_euclideanBall R))
    (d : FunctionSpaces.Evolution.Time s S →
      FunctionSpaces.Evolution.DirichletDual hn p (Analysis.isOpen_euclideanBall R)
        (Analysis.isBounded_euclideanBall R))
    (_hfull : FunctionSpaces.Evolution.IsEnergyWitness hn p
      (Analysis.isOpen_euclideanBall R) (Analysis.isBounded_euclideanBall R) hp P z d)
    (v : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (_hvalue : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s S,
      (fun x => v (x,t.val)) =ᵐ[FunctionSpaces.spatialMeasure (euclideanBall R)]
        (P.interior t : Space n → ℝ))
    (_hgradient : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s S,
      (fun x => G (x,t.val)) =ᵐ[FunctionSpaces.spatialMeasure (euclideanBall R)]
        ((z t).val.snd : Space n → HilbertVec n)) :
    Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v G := by
  intro r hr hR c hsc hcS
  have hp' : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := hp
  have hball : euclideanBall (n := n) r ⊆ euclideanBall (n := n) R := by
    intro x hx
    change spatialLength x < r at hx
    change spatialLength x < R
    exact hx.trans hR
  have hfull' :
      FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p
        (Analysis.isOpen_euclideanBall R) (Analysis.isBounded_euclideanBall R)
        hp' P z d := _hfull
  let P0 := Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hball P
  let z0 := fun t => FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev
    p (Analysis.isOpen_euclideanBall R) (Analysis.isOpen_euclideanBall r) hball (z t)
  let d0 : FunctionSpaces.Evolution.Time s S →
      FunctionSpaces.Evolution.DirichletDual hn p (Analysis.isOpen_euclideanBall r)
        (Analysis.isBounded_euclideanBall r) := fun t =>
    Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual
      (hoD := Analysis.isOpen_euclideanBall R) (hbD := Analysis.isBounded_euclideanBall R)
      (hoU := Analysis.isOpen_euclideanBall r) (hbU := Analysis.isBounded_euclideanBall r)
      hball (d t)
  have hfull0 :
      FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p
        (Analysis.isOpen_euclideanBall r) (Analysis.isBounded_euclideanBall r)
        hp' P0 z0 d0 :=
    Regularity.Internal.LocalEnergy.fullEnergyWitness_spatial_restrict hfull' hball
  let Psmall := P0.restrictHorizon hcS.le
  let zsmall := fun t => z0 (Existence.Evolution.horizonTimeInclusion hcS.le t)
  let dsmall := fun t => d0 (Existence.Evolution.horizonTimeInclusion hcS.le t)
  have hfullSmall :
      FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p
        (Analysis.isOpen_euclideanBall r) (Analysis.isBounded_euclideanBall r)
        hp' Psmall zsmall dsmall :=
    Regularity.Internal.LocalEnergy.fullEnergyWitness_restrictHorizon hfull0 hcS.le
  have hvalueWindow : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s c,
      (P0.interior (Existence.Evolution.horizonTimeInclusion hcS.le t) : Space n → ℝ) =ᵐ[
        FunctionSpaces.spatialMeasure (euclideanBall r)] fun x => v (x,t.val) := by
    have hvalueSymm : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s S,
        (P.interior t : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure (euclideanBall R)]
          fun x => v (x,t.val) := by
      filter_upwards [_hvalue] with t ht
      exact ht.symm
    have hvalueRestricted : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s S,
        (P0.interior t : Space n → ℝ) =ᵐ[FunctionSpaces.spatialMeasure (euclideanBall r)]
          fun x => v (x,t.val) :=
      Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath_raw hball P hvalueSymm
    exact (Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion hcS.le).ae
      hvalueRestricted
  have hvalueSmall : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s c,
      (fun x => v (x,t.val)) =ᵐ[FunctionSpaces.spatialMeasure (euclideanBall r)]
        (Psmall.interior t : Space n → ℝ) := by
    filter_upwards [hvalueWindow] with t ht
    simpa only [Psmall, FunctionSpaces.Evolution.HPath.interior_restrictHorizon] using ht.symm
  have hgradientRestricted : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s S,
      ((z0 t).val.snd : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure (euclideanBall r)] fun x => G (x,t.val) := by
    have hgradientSymm : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s S,
        ((z t).val.snd : Space n → HilbertVec n) =ᵐ[
          FunctionSpaces.spatialMeasure (euclideanBall R)] fun x => G (x,t.val) := by
      filter_upwards [_hgradient] with t ht
      exact ht.symm
    filter_upwards [hgradientSymm] with t ht
    exact (FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_gradient_ae
      p (Analysis.isOpen_euclideanBall R) (Analysis.isOpen_euclideanBall r) hball (z t)).trans
      (ae_mono (Measure.restrict_mono hball le_rfl) ht)
  have hgradientWindow :=
    (Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion hcS.le).ae
      hgradientRestricted
  have hgradientSmall : ∀ᵐ t ∂FunctionSpaces.Evolution.timeMeasure s c,
      ((zsmall t).val.snd : Space n → HilbertVec n) =ᵐ[
        FunctionSpaces.spatialMeasure (euclideanBall r)] fun x => G (x,t.val) := by
    filter_upwards [hgradientWindow] with t ht
    have htime : (Existence.Evolution.horizonTimeInclusion hcS.le t).val = t.val := rfl
    simpa only [zsmall, htime] using ht
  refine ⟨Psmall, zsmall, dsmall, hfullSmall.1, hfullSmall.2.1, ?_, ?_⟩
  · filter_upwards [hfullSmall.2.2.1, hvalueSmall, hgradientSmall] with t ht hv hg
    exact ⟨ht, hv, hg.symm⟩
  · intro w θ hθ hcθ hsθ
    have hderiv := hfullSmall.2.2.2 w θ hθ hcθ hsθ
    calc
      (∫ t, (∫ x, v (x,t.val) * w.scalarLp x
          ∂FunctionSpaces.spatialMeasure (euclideanBall r)) * deriv θ t.val
          ∂FunctionSpaces.Evolution.timeMeasure s c)
          = ∫ t, (∫ x, (Psmall.interior t : Space n → ℝ) x * w.scalarLp x
              ∂FunctionSpaces.spatialMeasure (euclideanBall r)) * deriv θ t.val
              ∂FunctionSpaces.Evolution.timeMeasure s c := by
            apply integral_congr_ae
            filter_upwards [hvalueSmall] with t ht
            congr 1
            apply integral_congr_ae
            filter_upwards [ht] with x hx
            rw [hx]
      _ = ∫ t, inner ℝ (Psmall.interior t)
          (FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp') *
          deriv θ t.val ∂FunctionSpaces.Evolution.timeMeasure s c := by
            apply integral_congr_ae
            filter_upwards with t
            congr 1
            rw [L2.inner_def]
            apply integral_congr_ae
            filter_upwards [w.toValueLp_ae hp'] with x hx
            rw [← hx]
            simp
            ring
      _ = -(∫ t, dsmall t w * θ t.val
          ∂FunctionSpaces.Evolution.timeMeasure s c) := hderiv

end PParabolic.Internal.TierB
