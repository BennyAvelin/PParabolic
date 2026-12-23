/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Existence.Rothe.Variational.EulerEnergyLimits
public import PParabolic.FunctionSpaces.TimeDependent.TimeBoundaryIdentity
public import PParabolic.Existence.Rothe.Limits.InitialTraceAndBoundaryIdentityOfEulerLimits.TraceIdentification

/-! Proof module for
`PParabolic.Existence.Rothe.initial_trace_and_boundary_identity_of_euler_limits`. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace
open PParabolic.FunctionSpaces.Internal.Evolution
variable {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
  (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)
local notation "V" => DirichletSpace hn p ho hb
local notation "Vstar" => StrongDual ℝ V
local notation "H" => ValueLp D

namespace PParabolic.Internal.TierA

/-- In dimension at least two, with bounded open base and p > 2*n/(n+2), Euler arrays with
converging initial and step data, vanishing affine-step gaps, and the prescribed weak dual
derivative limit identify the initial trace and yield the boundary integration-by-parts identity
for C¹ time tests vanishing near the top. -/
theorem initial_trace_and_boundary_identity_of_euler_limits
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {b T : ℝ} (hbt : b < T) (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (a : (j : ℕ) → Fin (K j + 1) → H)
    (u : HPath D b T) (q0 : H)
    (d : Lp Vstar p.dual.q (timeMeasure b T))
    (hinitial : Tendsto (fun j => a j 0) atTop (𝓝 q0))
    (hstep : Tendsto (fun j => eLpNorm (fun t =>
      uniformStepProfile hbt (hK j) (fun k => a j k.succ) t - u.interior t)
        p.q (timeMeasure b T)) atTop (𝓝 0))
    (hgap : Tendsto (fun j => eLpNorm (fun t =>
      HPath.interior (affinePath hbt (hK j) (a j)) t -
        uniformStepProfile hbt (hK j) (fun k => a j k.succ) t)
          2 (timeMeasure b T)) atTop (𝓝 0))
    (hdual : ∀ L : StrongDual ℝ (Lp Vstar p.dual.q (timeMeasure b T)),
      Tendsto (fun j => L (affineDualDerivativeTimeLp hp hbt (hK j) (a j)))
        atTop (𝓝 (L d)))
    (hweak : HasDistributionalTimeDerivative hn p ho hb hp u (fun t => d t)) :
    u (initialTime hbt) = q0 ∧
    ∀ (v : V) (η : ℝ → ℝ), ContDiffOn ℝ 1 η (Icc b T) →
      (∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Icc (T-ε) T, η t = 0) →
      -(∫ t : Time b T, inner ℝ (u.interior t) (toValueLp hp v) *
        derivWithin η (Icc b T) t.val ∂timeMeasure b T) =
      inner ℝ q0 (toValueLp hp v) * η b +
        ∫ t : Time b T, d t v * η t.val ∂timeMeasure b T := by
  exact PParabolic.Internal.TierA.InitialTraceAndBoundaryIdentityOfEulerLimits.initial_trace_eq_of_endpoint_pairings hn p ho hb hp hbt K hK a u q0 d
    hinitial hstep hgap hdual hweak

end PParabolic.Internal.TierA
