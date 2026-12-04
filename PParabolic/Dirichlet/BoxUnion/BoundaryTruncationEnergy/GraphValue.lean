/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingStep
public import PParabolic.Comparison.DifferenceEnergy.MixedDensity
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open MeasureTheory Set Filter Wiener.Evolution
open scoped ENNReal Topology ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The mixed graph correction plus the same original lift pairs with a
supported smooth graph exactly as the original source value does. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_value_pairing_on_smooth_test {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (u : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.MixedGraph p hD) (L : PParabolic.FunctionSpaces.Evolution.HPath D a b)
    (hL : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b, (L t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => F.toFun (x,t.val))
    (uraw : PParabolic.Space n × ℝ → ℝ)
    (huident : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uraw (x,t.val) = (u t).val.snd x + F.toFun (x,t.val))
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D) :
    let v : PParabolic.MixedGraph p hD := ⟨WithLp.toLp 1 (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ).val,
      (PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ).property⟩
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) +
        inner ℝ (L.interior t) (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) =
      ∫ x, uraw (x,t.val) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let z := PParabolic.Comparison.Internal.supportedSmoothMixedGraph p hD ψ hψ hcψ hsψ
  let v : PParabolic.MixedGraph p hD := ⟨WithLp.toLp 1 z.val,z.property⟩
  have hψ2 : MemLp ψ 2 (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D
  have hv : (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ψ := by
    exact hψ2.coeFn_toLp
  filter_upwards [huident] with t ht
  rw [← inner_add_left, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht,hL (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),hv,
    Lp.coeFn_add (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t)) (L.interior t)] with x hx hl hvx hadd
  simp only [RCLike.inner_apply,conj_trivial]
  change (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) x *
    (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (u t) + L.interior t) x = _
  rw [hadd]
  change (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) x * ((u t).val.snd x + L.interior t x) = _
  change L.interior t x = F.toFun (x,t.val) at hl
  rw [hvx,hl,hx]
  ring
end Wiener.Resolutivity.Dirichlet
