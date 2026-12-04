/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualProfileSource
public import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.StrongApproximation
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Discrete.Flux
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.AveragedShiftedFlux

/-! Proof of theorem `PParabolic.exists_averaged_shifted_flux_bound` (manuscript, `bridge:averaged-flux-bound`).-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierA

open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

/-- (manuscript, `bridge:averaged-flux-bound`): Assemble the arbitrary-cell join and
common-constant norm estimates into the theorem.
-/
theorem exists_averaged_shifted_flux_bound (p : Exponent) (hp2 : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (hn : 2 ≤ n)
      (D : Set (Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
      (b T : ℝ) (hbt : b < T) (N : ℕ) (hN : 0 < N)
      (c : Fin (N + 1) → ClosedTime b T)
      (hc : StrictMono (fun k => (c k).val))
      (hfirst : (c 0).val = b) (hlast : (c (Fin.last N)).val = T)
      (a : Space n × Time b T → HilbertVec n)
      (ha : MemLp a p.q (spaceTimeMeasure D b T))
      (z : Fin N → DirichletSpace hn p ho hb),
    let Q := fun k : Fin N => {t : Time b T | (c k.castSucc).val < t.val ∧ t.val ≤ (c k.succ).val}
    let Z := fun t : Time b T => ∑ k : Fin N, (Q k).indicator (fun _ => z k) t
    let F := fun xt : Space n × Time b T =>
      Equation.pFlux p (a xt + (Z xt.2).gradientLp xt.1) - Equation.pFlux p (a xt)
    let rhs := C * ((eLpNorm a p.q (spaceTimeMeasure D b T)).toReal ^ (p.val - 1) +
      (eLpNorm Z p.q (timeMeasure b T)).toReal ^ (p.val - 1))
    MemLp Z p.q (timeMeasure b T) ∧
    MemLp F p.dual.q (spaceTimeMeasure D b T) ∧
    ∃ Fprofile : Time b T → Lp (HilbertVec n) p.dual.q (spatialMeasure D),
      StronglyMeasurable Fprofile ∧
      MemLp Fprofile p.dual.q (timeMeasure b T) ∧
      (∀ᵐ t ∂timeMeasure b T,
        (Fprofile t : Space n → HilbertVec n) =ᵐ[spatialMeasure D] (fun x => F (x,t))) ∧
      let K := DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
      let B := fun t : Time b T => ∑ k : Fin N, (Q k).indicator
        (fun _ => ((c k.succ).val - (c k.castSucc).val)⁻¹ •
          ∫ s in Q k, K (Fprofile s) ∂timeMeasure b T) t
      AEStronglyMeasurable F (spaceTimeMeasure D b T) ∧
      MemLp B p.dual.q (timeMeasure b T) ∧
      (eLpNorm B p.dual.q (timeMeasure b T)).toReal ≤ rhs ∧
      (eLpNorm F p.dual.q (spaceTimeMeasure D b T)).toReal ≤ rhs ∧
      (eLpNorm Fprofile p.dual.q (timeMeasure b T)).toReal ≤ rhs := by
  obtain ⟨C, hC, hNorm⟩ := PParabolic.Existence.Internal.Replacement.exists_averaged_shifted_flux_norm_bound p hp2
  refine ⟨C, hC, ?_⟩
  intro n hn D ho hb b T hbt N hN c hc hfirst hlast a ha z
  obtain ⟨hZ, hF, _⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_joint_shifted_flux_profile p hp2 hn ho hb hbt N hN c hc hfirst hlast a ha z
  have hRemaining := hNorm hn ho hb hbt N hN c hc hfirst hlast a ha z
  exact ⟨hZ, hF, hRemaining⟩

end PParabolic.Internal.TierA
