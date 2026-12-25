/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
import PParabolic.Equation.Weak.Renormalized.StateBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz
import PParabolic.Regularity.Degenerate.Cold.LiteralDefinitions
import PParabolic.Regularity.Degenerate.Cold.ReflectedPower
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Continuity
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.Existence.Reaction.IntervalInvariance
import PParabolic.FunctionSpaces.Sobolev.Nonlinear.WeakCutoff
import PParabolic.Equation.Weak.Testing.ScalarPrimitive
import PParabolic.Equation.Weak.TruncatedEnergySteps
import PParabolic.FunctionSpaces.Sobolev.Replacement.FullDifference
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Equation.Weak.AveragedResidual.VectorResidual
import PParabolic.FunctionSpaces.Sobolev.GlobalSobolevChain
import PParabolic.Equation.Weak.Testing.Steklov
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import PParabolic.Analysis.FiniteMeasureNormConvergence
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
import PParabolic.Equation.Operator.FluxLpContinuity
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import PParabolic.Regularity.Power.Young
import PParabolic.Regularity.Entropy.Calculus.ODE
import PParabolic.Regularity.Power.Integrability
import PParabolic.Equation.Weak.ForcedEnergyEquation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

local notation3 "coldPowerCutoff" => (fun (epsilon delta r : ℝ) => (max r 0+delta)^epsilon)
local notation3 "coldPowerPrimitive" => (fun (epsilon delta r : ℝ) => ∫ s in (0 : ℝ)..r, (max s 0+delta)^epsilon)
local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

private theorem cold_l2_path_to_hpath {n : ℕ} {D E : Set (PParabolic.Space n)}
    {a c b : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    (hE : IsOpen E) (hEc : IsCompact (closure E)) (hED : closure E ⊆ D)
    (hpath : coldLocalL2Path D a b v) (hcb : c < b) :
    ∃ P : PParabolic.FunctionSpaces.Evolution.HPath E a c,
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c,
        (P t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict E] fun x => v (x,t.val) := by
  let F := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a c =>
    (hpath E hE hEc hED t.val ⟨t.property.1, t.property.2.trans_lt hcb⟩).1.toLp
      (fun x => v (x,t.val))
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun τ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c => fun x => v (x,τ.val))
      (fun τ => (hpath E hE hEc hED τ.val
        ⟨τ.property.1, τ.property.2.trans_lt hcb⟩).1)
      (fun x => v (x,t.val))
      (hpath E hE hEc hED t.val ⟨t.property.1,t.property.2.trans_lt hcb⟩).1).mpr
    have hinc : Tendsto (fun τ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c => τ.val) (𝓝 t)
        (𝓝[Ico a b] t.val) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨continuous_subtype_val.continuousAt,
          Eventually.of_forall fun τ => ⟨τ.property.1,τ.property.2.trans_lt hcb⟩⟩
    exact (hpath E hE hEc hED t.val
      ⟨t.property.1,t.property.2.trans_lt hcb⟩).2.comp hinc
  refine ⟨⟨F,hF⟩,?_⟩
  intro t
  exact (hpath E hE hEc hED t.val ⟨t.property.1,t.property.2.trans_lt hcb⟩).1.coeFn_toLp

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_l2_path_range_every_slice {n : ℕ} {D E : Set (PParabolic.Space n)}
    {a b : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    (hE : IsOpen E) (hEb : Bornology.IsBounded E)
    (hEc : IsCompact (closure E)) (hED : closure E ⊆ D)
    (hpath : coldLocalL2Path D a b v)
    {L : ℝ} (hbound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b),
      1 ≤ v z ∧ v z ≤ L) :
    ∀ t ∈ Ico a b, ∀ᵐ x ∂volume.restrict E,
      1 ≤ v (x,t) ∧ v (x,t) ≤ L := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure E) :=
    isFiniteMeasure_restrict.mpr hEb.measure_lt_top.ne
  intro t ht
  let c := (t+b)/2
  have htc : t < c := by dsimp [c]; linarith [ht.2]
  have hcb : c < b := by dsimp [c]; linarith [ht.2]
  have hac : a < c := ht.1.trans_lt htc
  obtain ⟨P,hP⟩ := Wiener.LocalEnergy.Degenerate.cold_l2_path_to_hpath hE hEc hED hpath hcb
  have hsub : E ×ˢ Ioo a c ⊆ D ×ˢ Ioo a b := by
    intro z hz
    exact ⟨hED (subset_closure hz.1), hz.2.1, lt_trans hz.2.2 hcb⟩
  have hboundE : ∀ᵐ z ∂volume.restrict (E ×ˢ Ioo a c),
      1 ≤ v z ∧ v z ≤ L :=
    hbound.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
  have hprod : ∀ᵐ z ∂(volume.restrict E).prod (volume.restrict (Ioo a c)),
      1 ≤ v z ∧ v z ≤ L := by
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using hboundE
  have hsecR : ∀ᵐ s ∂volume.restrict (Ioo a c),
      ∀ᵐ x ∂volume.restrict E, 1 ≤ v (x,s) ∧ v (x,s) ≤ L :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hprod
  have hsec : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ∀ᵐ x ∂volume.restrict E, 1 ≤ v (x,s.val) ∧ v (x,s.val) ≤ L :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hsecR
  have horderLo : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure E,
        (Lp.const (p := (2 : ℝ≥0∞)) (PParabolic.FunctionSpaces.spatialMeasure E) (1 : ℝ)) x ≤ P.interior s x := by
    filter_upwards [hsec] with s hs
    filter_upwards [hs, hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed s),
      Lp.coeFn_const (p := (2 : ℝ≥0∞)) (PParabolic.FunctionSpaces.spatialMeasure E) (1 : ℝ)] with x hx hPx h1
    have hPx' : P.interior s x = v (x,s.val) := by
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hPx
    have hxv : 1 ≤ P.interior s x := by rw [hPx']; exact hx.1
    have h1' : (Lp.const (p := (2 : ℝ≥0∞)) (PParabolic.FunctionSpaces.spatialMeasure E) (1 : ℝ) :
        PParabolic.FunctionSpaces.ValueLp E) x = 1 := by simpa only [Function.const_apply] using h1
    exact h1'.le.trans hxv
  have horderHi : ∀ᵐ s ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure E,
        P.interior s x ≤ (Lp.const (p := (2 : ℝ≥0∞)) (PParabolic.FunctionSpaces.spatialMeasure E) L) x := by
    filter_upwards [hsec] with s hs
    filter_upwards [hs, hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed s),
      Lp.coeFn_const (p := (2 : ℝ≥0∞)) (PParabolic.FunctionSpaces.spatialMeasure E) L] with x hx hPx hL
    have hPx' : P.interior s x = v (x,s.val) := by
      simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] using hPx
    have hxv : P.interior s x ≤ L := by rw [hPx']; exact hx.2
    have hL' : (Lp.const (p := (2 : ℝ≥0∞)) (PParabolic.FunctionSpaces.spatialMeasure E) L :
        PParabolic.FunctionSpaces.ValueLp E) x = L := by simpa only [Function.const_apply] using hL
    exact hxv.trans hL'.symm.le
  have hlo := PParabolic.Analysis.Internal.Analysis.order_closed_paths_of_ae hac
    (fun _ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c => Lp.const (p := (2 : ℝ≥0∞))
      (PParabolic.FunctionSpaces.spatialMeasure E) (1 : ℝ))
    P (continuous_const) P.continuous (by
      filter_upwards [horderLo] with s hs
      exact hs)
  have hhi := PParabolic.Analysis.Internal.Analysis.order_closed_paths_of_ae hac
    P (fun _ : PParabolic.FunctionSpaces.Evolution.ClosedTime a c => Lp.const (p := (2 : ℝ≥0∞))
      (PParabolic.FunctionSpaces.spatialMeasure E) L)
    P.continuous continuous_const (by
      filter_upwards [horderHi] with s hs
      exact hs)
  filter_upwards [hlo ⟨t,ht.1,le_of_lt htc⟩, hhi ⟨t,ht.1,le_of_lt htc⟩,
    Lp.coeFn_const (p := (2 : ℝ≥0∞)) (PParabolic.FunctionSpaces.spatialMeasure E) (1 : ℝ),
    Lp.coeFn_const (p := (2 : ℝ≥0∞)) (PParabolic.FunctionSpaces.spatialMeasure E) L,
    hP ⟨t,ht.1,le_of_lt htc⟩] with x hxlo hxhi h1 hL htx
  have hxlo' : 1 ≤ P ⟨t,ht.1,le_of_lt htc⟩ x := by
    have h1' : (Lp.const (p := (2 : ℝ≥0∞)) (PParabolic.FunctionSpaces.spatialMeasure E) (1 : ℝ) :
        PParabolic.FunctionSpaces.ValueLp E) x = 1 := by simpa only [Function.const_apply] using h1
    exact h1'.symm.le.trans hxlo
  have hxhi' : P ⟨t,ht.1,le_of_lt htc⟩ x ≤ L := by
    have hL' : (Lp.const (p := (2 : ℝ≥0∞)) (PParabolic.FunctionSpaces.spatialMeasure E) L :
        PParabolic.FunctionSpaces.ValueLp E) x = L := by simpa only [Function.const_apply] using hL
    exact hxhi.trans hL'.le
  rw [← htx]
  exact ⟨hxlo',hxhi'⟩

end Wiener.LocalEnergy.Degenerate
