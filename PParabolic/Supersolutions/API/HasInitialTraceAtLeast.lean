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

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic

/-- An initial right trace at least b, either locally in L² or a.e. in space
through one common full-measure set of times. No time derivative is assumed. -/
def HasInitialTraceAtLeast {n : ℕ} (x0 : Space n) (R b s S : ℝ)
    (v : Space n × ℝ → ℝ) : Prop :=
  ∃ v0 : Space n → ℝ,
    (∀ r : ℝ, 0 < r → r < R →
      ∀ᵐ x ∂volume.restrict (FunctionSpaces.quantitativePhysicalBall x0 r), b ≤ v0 x) ∧
    ((∀ r : ℝ, 0 < r → r < R →
        MemLp v0 2 (volume.restrict (FunctionSpaces.quantitativePhysicalBall x0 r)) ∧
        Tendsto (fun t => eLpNorm (fun x => v (x,t) - v0 x) 2
          (volume.restrict (FunctionSpaces.quantitativePhysicalBall x0 r)))
          (Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0)) ∨
      ∃ A : Set ℝ, volume Aᶜ = 0 ∧
        ∀ r : ℝ, 0 < r → r < R →
          ∀ᵐ x ∂volume.restrict (FunctionSpaces.quantitativePhysicalBall x0 r),
            Tendsto (fun t => v (x,t)) (𝓝[A ∩ Ioo s S] s) (𝓝 (v0 x)))

end PParabolic
