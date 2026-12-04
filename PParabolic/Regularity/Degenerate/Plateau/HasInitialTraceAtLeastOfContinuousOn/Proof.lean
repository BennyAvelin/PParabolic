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

/-! Proof module for `PParabolic.has_initial_trace_at_least_of_continuousOn`. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierB

/-- has_initial_trace_at_least_of_continuousOn; (manuscript, `lem:persistence`). Continuous bottom
data give the a.e. initial-trace branch with the bottom slice as its trace. -/
theorem has_initial_trace_at_least_of_continuousOn {n : ℕ}
    (x0 : Space n) (R b s S : ℝ) (_hR : 0 < R) (_hsS : s < S)
    (v : Space n × ℝ → ℝ)
    (_hv : ContinuousOn v
      (FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ Ico s S))
    (_hbottom : ∀ x ∈ FunctionSpaces.quantitativePhysicalBall x0 R, b ≤ v (x,s)) :
    HasInitialTraceAtLeast x0 R b s S v := by
  refine ⟨fun x => v (x,s), ?_, Or.inr ?_⟩
  · intro r hr hrR
    apply (ae_restrict_iff'
      (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 r).measurableSet).2
    filter_upwards with x
    intro hx
    exact _hbottom x (lt_trans hx hrR)
  · refine ⟨Set.univ, ?_, ?_⟩
    · simp
    · intro r hr hrR
      apply (ae_restrict_iff'
        (FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 r).measurableSet).2
      filter_upwards with x
      intro hx
      have hxR : x ∈ FunctionSpaces.quantitativePhysicalBall x0 R :=
        lt_trans hx hrR
      have hmap : Continuous fun t : ℝ => (x,t) := by
        fun_prop
      have hmaps : ∀ t ∈ Ico s S,
          (x,t) ∈ FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ Ico s S := by
        intro t ht
        exact ⟨hxR, ht⟩
      have hpath : ContinuousOn (fun t : ℝ => v (x,t)) (Ico s S) :=
        _hv.comp hmap.continuousOn hmaps
      have hs : s ∈ Ico s S := ⟨le_rfl, _hsS⟩
      have hlimit : Tendsto (fun t : ℝ => v (x,t)) (𝓝[Ico s S] s)
          (𝓝 (v (x,s))) := hpath.continuousWithinAt hs
      have hsubset : Ioo s S ⊆ Ico s S := by
        intro t ht
        exact ⟨le_of_lt ht.1, ht.2⟩
      have hfilter : 𝓝[Ioo s S] s ≤ 𝓝[Ico s S] s :=
        nhdsWithin_mono s hsubset
      simpa only [univ_inter] using hlimit.mono_left hfilter

end PParabolic.Internal.TierB
