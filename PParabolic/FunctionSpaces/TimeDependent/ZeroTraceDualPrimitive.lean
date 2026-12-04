/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDualMaps
public import PParabolic.FunctionSpaces.TimeDependent.BochnerPrimitive
public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity

/-! Weak dual paths with an integrable derivative have the literal Bochner primitive increments. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

namespace PParabolic.FunctionSpaces.Internal.Evolution

-- Fix the normed instance before unfolding the concrete Sobolev subtype. This is
-- Mathlib's canonical continuous enorm, with its operator-norm topology.
private instance sobolevZeroDualContinuousENorm (p : Exponent) {n : ℕ}
    {D : Set (Space n)} (ho : IsOpen D) :
    ContinuousENorm (StrongDual ℝ (SobolevZero p ho)) := by
  let group : NormedAddCommGroup (StrongDual ℝ (SobolevZero p ho)) := inferInstance
  exact @SeminormedAddGroup.toContinuousENorm (StrongDual ℝ (SobolevZero p ho))
    group.toSeminormedAddCommGroup.toSeminormedAddGroup

/-- Pointwise primitive identity for a weakly differentiated closed dual path. -/
theorem dual_path_eq_add_bochnerPrimitive {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b T : ℝ} (hbt : b < T) (u : C(ClosedTime b T, StrongDual ℝ V))
    {d : Time b T → StrongDual ℝ V} (hd : Integrable d (timeMeasure b T))
    (hweak : ∀ (φ : V) (ψ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ →
      HasCompactSupport ψ → tsupport ψ ⊆ Ioo b T →
      (∫ t, u (Time.toClosed t) φ * deriv ψ t.val ∂timeMeasure b T) =
        -(∫ t, d t φ * ψ t.val ∂timeMeasure b T)) :
    ∀ s : ClosedTime b T, u s = u (initialTime hbt) +
      PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d s := by
  intro s
  ext φ
  let ev : StrongDual ℝ V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ φ
  let uφ : C(ClosedTime b T, ℝ) := ⟨fun t => ev (u t), ev.continuous.comp u.continuous⟩
  have hdφ : Integrable (fun t => ev (d t)) (timeMeasure b T) := ev.integrable_comp hd
  have hφ := PParabolic.FunctionSpaces.Internal.Evolution.scalar_path_eq_add_bochnerPrimitive
    hbt uφ hdφ (hweak φ) s
  have hmap : ev (PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d s) =
      PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt (fun t => ev (d t)) s :=
    (ev.integral_comp_comm hd.integrableOn).symm
  change ev (u s) = ev (u (initialTime hbt)) +
    ev (PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hbt d s)
  rw [hmap]
  exact hφ

/-- (manuscript, `bridge:localized-chain-rule`).
The canonical dual image of the original closed H path equals its initial value
plus the literal Bochner primitive of the given dual derivative at every closed time. -/

theorem sobolevZero_dual_path_eq_add_bochnerPrimitive
    (p : Exponent) (hp2 : 2 < p.val) {n : ℕ} (_hn : 1 ≤ n)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (δ τ : ℝ) (hδτ : δ < τ)
    (U : HPath D δ τ)
    (d : Time δ τ → StrongDual ℝ (SobolevZero p ho))
    (hd : MemLp d p.dual.q (timeMeasure δ τ))
    (hderiv : ∀ φ : SobolevZero p ho, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo δ τ →
      (∫ t, (∫ x, U.interior t x * φ.val.fst x ∂spatialMeasure D) * deriv ψ t.val
        ∂timeMeasure δ τ) = -(∫ t, d t φ * ψ t.val ∂timeMeasure δ τ)) :
    ∀ s : ClosedTime δ τ,
      PParabolic.SobolevZero.valueLpToDual p ho hb hp2 (U s) =
        PParabolic.SobolevZero.valueLpToDual p ho hb hp2 (U (initialTime hδτ)) +
          PParabolic.FunctionSpaces.Internal.Evolution.bochnerPrimitive hδτ d s := by
  let j := PParabolic.SobolevZero.valueLpToDual p ho hb hp2
  let u : C(ClosedTime δ τ, StrongDual ℝ (SobolevZero p ho)) :=
    ⟨fun s => j (U s), j.continuous.comp U.continuous⟩
  have hdint : Integrable d (timeMeasure δ τ) := hd.integrable p.dual.q_one_lt.le
  apply dual_path_eq_add_bochnerPrimitive hδτ u hdint
  intro φ ψ hψ hcψ hsψ
  convert hderiv φ ψ hψ hcψ hsψ using 1
  apply integral_congr_ae
  exact Eventually.of_forall fun t => congrArg (fun z : ℝ => z * deriv ψ t.val)
    (PParabolic.SobolevZero.valueLpToDual_apply_integral p ho hb hp2 (U.interior t) φ)

end PParabolic.FunctionSpaces.Internal.Evolution
end
