/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Upper.Physical.Degenerate
public import PParabolic.Equation.Weak.Basic.Restriction
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
namespace Wiener.Necessity

/-- The public physical upper estimate gives an actual AE cylinder bound.
Only original bounded raw weak data are used; no continuous representative is
required. This is the local input for AE replacement mass smoothing. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_ae_physical_upper_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x0 : PParabolic.Space n) (t0 R T tau : ℝ),
      0 < R → 0 < tau → tau ≤ T →
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R))
        t0 (t0+T) u g → ∀ M : ℝ,
      (∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R))
        t0 (t0+T), 0 ≤ u z ∧ u z ≤ M) →
      ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)
        (t0+tau/2) (t0+tau),
        u z ≤ C*(R^p.val/tau)^(1/(p.val-2)) + C*tau/R^p.val *
          (essSup (fun t => (volume (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R))).toReal⁻¹ *
            ∫ x in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R), u (x,t))
            (volume.restrict (Ioo t0 (t0+tau))))^(p.val-1) := by
  obtain ⟨C,hC,H⟩ := PParabolic.IsWeakSubsolution.localUpperBound_degenerate n hn p hp
  refine ⟨C,hC,?_⟩
  intro x0 t0 R T tau hR htau htauT u g hu M hr
  have hs : PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R) := by
    intro x hx
    change PParabolic.spatialLength (x-x0) < 2*R
    change PParabolic.spatialLength (x-x0) < R at hx
    exact lt_trans hx (by linarith)
  have ht : Ioo (t0+tau/2) (t0+tau) ⊆ Ioo t0 (t0+T) := by
    intro t hx
    constructor <;> linarith [hx.1,hx.2]
  have hrf : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)
      (t0+tau/2) (t0+tau), 0 ≤ u z ∧ u z ≤ M :=
    ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hs ht) hr
  have hbound : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)
      (t0+tau/2) (t0+tau), u z ≤ M := by
    filter_upwards [hrf] with z hz
    exact hz.2
  have he := ae_le_essSup (show IsBoundedUnder (· ≤ ·)
    (ae (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)
      (t0+tau/2) (t0+tau))) u from ⟨M,hbound⟩)
  exact he.mono fun _ h => h.trans (H x0 t0 R T tau hR htau htauT u g hu M hr)
end Wiener.Necessity
