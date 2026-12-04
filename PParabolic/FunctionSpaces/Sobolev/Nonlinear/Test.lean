/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Composition
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Nonlinear
end Wiener.LocalEnergy.Nonlinear
namespace Wiener.LocalEnergy.Nonlinear.Spatial
end Wiener.LocalEnergy.Nonlinear.Spatial


/-! Genuine nonlinear compact C1 Dirichlet tests with physical gradients. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Wiener.LocalEnergy.Nonlinear.Spatial

variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}

/-- Compact localization of G(z) in the original gradient-norm Dirichlet space.
Neither the original z nor the composition is assumed to have zero trace. -/
def _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test (hn : 2 ≤ n) (hb : Bornology.IsBounded D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G)
    {A : ℝ} (hA : ∀ s, |deriv G s| ≤ A) (z : PParabolic.Sobolev p ho) :
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
  PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hb q hq hcq hsq
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA z)

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_value_ae (hn : 2 ≤ n) (hb : Bornology.IsBounded D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G)
    {A : ℝ} (hA : ∀ s, |deriv G s| ≤ A) (z : PParabolic.Sobolev p ho) :
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb q hq hcq hsq G hG hA z).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => q x * G (z.val.fst x) := by
  filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb q hq hcq hsq
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA z), PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb G hG hA z] with x ht hz
  exact ht.trans (congrArg (fun r : ℝ => q x * r) hz)

theorem _root_.PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test_gradient_ae (hn : 2 ≤ n) (hb : Bornology.IsBounded D)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) (G : ℝ → ℝ) (hG : ContDiff ℝ 1 G)
    {A : ℝ} (hA : ∀ s, |deriv G s| ≤ A) (z : PParabolic.Sobolev p ho) :
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb q hq hcq hsq G hG hA z).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (q x * deriv G (z.val.fst x)) • z.val.snd x +
        G (z.val.fst x) • PParabolic.FunctionSpaces.smoothSpatialGradient q x := by
  filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_gradient_ae hn hb q hq hcq hsq
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition hb G hG hA z), PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_value_ae hb G hG hA z,
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.composition_gradient_ae hb G hG hA z] with x ht hv hg
  change (PParabolic.FunctionSpaces.Internal.LocalEnergy.Nonlinear.Spatial.test hn hb q hq hcq hsq G hG hA z).gradientLp x = _ at ht
  rw [ht, hv, hg, smul_smul]

end Wiener.LocalEnergy.Nonlinear.Spatial
