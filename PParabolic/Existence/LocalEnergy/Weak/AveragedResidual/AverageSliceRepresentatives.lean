/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
import Mathlib.Tactic
public import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.CappedTestData
public import PParabolic.Equation.Analysis.SmoothApproximation.FiniteSelectionRealization
public import PParabolic.Equation.Weak.ResidualSource
public import PParabolic.Equation.Weak.AveragedResidual.JointTimeIdentity
public import PParabolic.Analysis.SmoothApproximation.BoundedSpaceTimeL1
public import PParabolic.Equation.Weak.TruncatedEnergyOpen
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Exact spatial representatives of backward Bochner averages. -/
public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace Wiener.LocalEnergy.Weak.Testing

/-- The spatial sections of a backward average of Lp-valued profiles agree
with the literal pointwise backward averages of their joint representatives. -/
theorem _root_.PParabolic.Existence.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_Lp_sections_sigmaFinite
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure α} [SigmaFinite μ]
    (p : PParabolic.Exponent) {f : α × ℝ → E} {F : ℝ → Lp E p.q μ}
    (hf : MemLp f p.q (μ.prod volume)) (hF : MemLp F p.q volume)
    (hsections : ∀ᵐ t ∂volume, (F t : α → E) =ᵐ[μ] fun x => f (x,t))
    (h t : ℝ) :
    ((PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h F t : Lp E p.q μ) : α → E) =ᵐ[μ]
      fun x => PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun r => f (x,r)) t := by
  let ρ : α × ℝ → α × ℝ := fun z => (z.1,-z.2)
  have hρ : MeasurePreserving ρ (μ.prod volume) (μ.prod volume) :=
    (MeasurePreserving.id μ).prod (Measure.measurePreserving_neg (volume : Measure ℝ))
  let fr : α × ℝ → E := fun z => f (z.1,-z.2)
  let Fr : ℝ → Lp E p.q μ := fun s => F (-s)
  have hfr : MemLp fr p.q (μ.prod volume) := hf.comp_measurePreserving hρ
  have hFr : MemLp Fr p.q volume :=
    hF.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hs : ∀ᵐ s ∂volume, (Fr s : α → E) =ᵐ[μ] fun x => fr (x,s) := by
    filter_upwards [
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hsections]
      with s hs
    exact hs
  have hm := PParabolic.Existence.Internal.movingTimeAverage_Lp_sections_sigmaFinite p hfr hFr hs h (-t)
  have hl : PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h F t = PParabolic.Analysis.Internal.movingTimeAverage h Fr (-t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected h F t
  have hr (x : α) : PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage h (fun r => f (x,r)) t =
      PParabolic.Analysis.Internal.movingTimeAverage h (fun s => fr (x,s)) (-t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.backwardTimeAverage_eq_reflected h (fun r => f (x,r)) t
  rw [hl]
  filter_upwards [hm] with x hx
  exact hx.trans (hr x).symm

end Wiener.LocalEnergy.Weak.Testing
end
