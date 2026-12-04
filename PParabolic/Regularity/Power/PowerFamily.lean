/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.CutoffFamily
public import PParabolic.FunctionSpaces.Sobolev.Multiplier.PowerCutoff
public import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/- Real-power cutoff families for nonlinear spatial tests. The
bounded-continuous carriers are built from raw cutoffs. -/

public section
noncomputable section

open Set
open scoped Topology BoundedContinuousFunction

namespace Wiener.LocalEnergy.Power

/-- Topological spatial derivative support stays in the original support. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.tsupport_smoothSpatialGradient_subset {n : ℕ} (f : PParabolic.Space n → ℝ) :
    tsupport (PParabolic.FunctionSpaces.smoothSpatialGradient f) ⊆ tsupport f := by
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra hxf
  apply hx
  apply PiLp.ext
  intro i
  change fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
  rw [fderiv_of_notMem_tsupport ℝ hxf]
  rfl

/-- Produce both actual bounded-continuous families needed by Spatial.Family
from the raw cutoff and its literal physical spatial derivatives. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_cutoff_bcf_family {ι : Type*} [TopologicalSpace ι]
    {n : ℕ} (p : PParabolic.Exponent) (phi : ι → PParabolic.Space n → ℝ) {K : Set (PParabolic.Space n)}
    (hK : IsCompact K) (hphi : ∀ t, ContDiff ℝ (⊤ : ℕ∞) (phi t))
    (hc : Continuous (fun y : ι × PParabolic.Space n => phi y.1 y.2))
    (hgc : Continuous (fun y : ι × PParabolic.Space n => PParabolic.FunctionSpaces.smoothSpatialGradient (phi y.1) y.2))
    (hs : ∀ t, tsupport (phi t) ⊆ K) :
    ∃ (q : ι → PParabolic.Space n →ᵇ ℝ) (dq : ι → PParabolic.Space n →ᵇ PParabolic.HilbertVec n),
      Continuous q ∧ Continuous dq ∧
      ∀ t, (q t : PParabolic.Space n → ℝ) = PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p (phi t) ∧
        (dq t : PParabolic.Space n → PParabolic.HilbertVec n) = PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p (phi t)) := by
  have hqc : Continuous (fun y : ι × PParabolic.Space n => phi y.1 y.2 ^ p.val) :=
    hc.rpow_const (fun _ => Or.inr p.pos.le)
  have hdc : Continuous (fun y : ι × PParabolic.Space n =>
      PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p (phi y.1)) y.2) := by
    have h : Continuous (fun y : ι × PParabolic.Space n =>
        (p.val * phi y.1 y.2 ^ (p.val - 1)) • PParabolic.FunctionSpaces.smoothSpatialGradient (phi y.1) y.2) :=
      (continuous_const.mul
        (hc.rpow_const (fun _ => Or.inr (sub_nonneg.mpr p.one_lt.le)))).smul hgc
    exact h.congr (fun y => (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.gradient_powerCutoff p (hphi y.1) y.2).symm)
  have hqs (t : ι) : tsupport (fun x => phi t x ^ p.val) ⊆ K :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.tsupport_powerCutoff_subset p (phi t)).trans (hs t)
  have hds (t : ι) : tsupport (PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p (phi t))) ⊆ K :=
    (PParabolic.Regularity.Internal.LocalEnergy.Power.tsupport_smoothSpatialGradient_subset _).trans (hqs t)
  obtain ⟨q, hq, hqval⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_continuous_bcf_family
    (fun y : ι × PParabolic.Space n => phi y.1 y.2 ^ p.val) hK hqc hqs
  obtain ⟨dq, hdq, hdqval⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_continuous_bcf_family
    (fun y : ι × PParabolic.Space n => PParabolic.FunctionSpaces.smoothSpatialGradient (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p (phi y.1)) y.2)
    hK hdc hds
  exact ⟨q, dq, hq, hdq, fun t => ⟨funext (hqval t), funext (hdqval t)⟩⟩

end Wiener.LocalEnergy.Power
