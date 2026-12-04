/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.FullComparison
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open Evolution

/-- Subtract the ORIGINAL all-Dirichlet-test equations on their common
full-measure time set. The flux is A(Gu)-A(Gv), never A(Gu-Gv). -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.ae_forced_mixed_equation {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ}
    (zu zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (du dv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hu : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f zu du)
    (hv : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) zv dv) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ q : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (du t-dv t) q+
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x)-PParabolic.Equation.pFlux p ((zv t).val.snd x)) (q.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          ∫ x, f (x,t)*((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := q) hp)) x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  filter_upwards [hu,hv] with t hut hvt
  intro q
  have hiu := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zu t).val.snd) (Lp.memLp q.gradientLp)
  have hiv := PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zv t).val.snd) (Lp.memLp q.gradientLp)
  have he : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x)-PParabolic.Equation.pFlux p ((zv t).val.snd x)) (q.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x)) (q.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)-
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zv t).val.snd x)) (q.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    simp_rw [inner_sub_left]
    exact integral_sub hiu hiv
  rw [he]
  have hv0 := hvt q
  simp only [zero_mul,integral_zero] at hv0
  have hu0 := hut q
  change du t q-dv t q+_ = _
  linarith only [hu0,hv0]
end Wiener.Necessity
