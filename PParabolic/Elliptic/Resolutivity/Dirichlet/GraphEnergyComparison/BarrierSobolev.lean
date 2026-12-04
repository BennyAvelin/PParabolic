/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.Resolutivity.Dirichlet.GraphEnergyComparison.LiftSobolev
public import PParabolic.Equation.ExplicitSolutions.TimeKink
public import PParabolic.Supersolutions.Explicit.BottomPowerBarriers
public import PParabolic.Elliptic.EllipticBoundaryCaps
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet


@[expose] public section
noncomputable section
open Wiener MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Dirichlet

/-- The exact bottom and lateral barrier formulas possess their full Sobolev
Lp time paths, with the time-independent spatial gradients identified. -/
theorem _root_.PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.barrier_lifts_sobolev {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) (a b : ℝ)
    (x₀ : PParabolic.Space n) (K L c ε A t₀ : ℝ) (B : PParabolic.Space n → ℝ)
    (hB : ContDiff ℝ (⊤ : ℕ∞) B) :
    let fb : PParabolic.Space n → ℝ := fun x => K*PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1))
    let fl : PParabolic.Space n → ℝ := fun x => c+ε+A*B x
    ∃ ℓb ℓl : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p hD,
      MemLp ℓb p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧ MemLp ℓl p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) ∧
      (∀ t, ((ℓb t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Equation.Internal.Comparison.bottomPowerBarrier p x₀ a K L (x,t.val)) ∧
      (∀ t, ((ℓl t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Equation.Internal.Comparison.lateralTimeBarrier B c ε A L t₀ (x,t.val)) ∧
      (∀ t, ((ℓb t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ fb x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      (∀ t, ((ℓl t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ fl x (PParabolic.FunctionSpaces.Internal.basisVec i))) := by
  let fb : PParabolic.Space n → ℝ := fun x => K*PParabolic.spatialLength (x-x₀)^(p.val/(p.val-1))
  let fl : PParabolic.Space n → ℝ := fun x => c+ε+A*B x
  have hfb : ContDiff ℝ 1 fb := by
    have hb := PParabolic.Equation.Internal.Comparison.bottomPowerBarrier_contDiff p x₀ a K L
    have hi : ContDiff ℝ 1 (fun x : PParabolic.Space n => (x,a)) := contDiff_id.prodMk contDiff_const
    have hh := hb.comp hi
    simpa only [fb, Function.comp_def, PParabolic.Equation.Internal.Comparison.bottomPowerBarrier, sub_self, mul_zero, add_zero] using hh
  have hfl : ContDiff ℝ 1 fl := by
    dsimp [fl]
    exact (contDiff_const.add contDiff_const).add (contDiff_const.mul (hB.of_le (by norm_num)))
  have hgb : Continuous (fun t : ℝ => L*(t-a)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hgl : Continuous (fun t : ℝ => L*|t-t₀|) :=
    continuous_const.mul (continuous_abs.comp (continuous_id.sub continuous_const))
  obtain ⟨ℓb,hℓb,hvb,hgb'⟩ := PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.separable_lift_sobolev p hD hDb a b fb hfb (fun t => L*(t-a)) hgb
  obtain ⟨ℓl,hℓl,hvl,hgl'⟩ := PParabolic.Elliptic.Internal.Resolutivity.Dirichlet.separable_lift_sobolev p hD hDb a b fl hfl (fun t => L*|t-t₀|) hgl
  refine ⟨ℓb,ℓl,hℓb,hℓl,?_,?_,hgb',hgl'⟩
  · intro t
    simpa only [fb,PParabolic.Equation.Internal.Comparison.bottomPowerBarrier] using hvb t
  · intro t
    simpa only [fl,PParabolic.Equation.Internal.Comparison.lateralTimeBarrier] using hvl t
end Wiener.Resolutivity.Dirichlet
end
