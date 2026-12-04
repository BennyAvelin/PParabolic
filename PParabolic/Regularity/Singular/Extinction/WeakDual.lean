/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Extinction.Profile
public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity
public import PParabolic.Equation.Operator.FluxLpContinuity
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Extension of the explicit torsion identity to every original Dirichlet test. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution Wiener.Replacement

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.torsion_dirichlet_identity {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : p.val < 2) (R R₁ : ℝ) (hR : 0 < R) (hR₁ : R < R₁)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R) (PParabolic.Analysis.isBounded_euclideanBall R)) :
    (∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x)) (v.gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
      PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * ∫ x, v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) := by
  let D := PParabolic.euclideanBall (n := n) R
  have hf : MemLp (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x)) p.dual.q
      (PParabolic.FunctionSpaces.spatialMeasure D) := PParabolic.Equation.Internal.memLp_pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient_memLp p hp R p.q)
  have hk : MemLp (fun _ : PParabolic.Space n => PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.memLp_of_continuous_bounded (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      continuous_const _
  let F := hf.toLp (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x))
  let K := hk.toLp (fun _ : PParabolic.Space n => PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p)
  have := p.holder_conjugate.symm
  let A : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ] ℝ := PParabolic.Analysis.Internal.fluxLpPairing p F
  let B : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing (PParabolic.FunctionSpaces.spatialMeasure D) p.dual.q p.q K
  have hA : Continuous (fun z : PParabolic.FunctionSpaces.SobolevLpPair p D => A z.snd) :=
    A.continuous.comp (WithLp.continuous_snd p.q _ _)
  have hB : Continuous (fun z : PParabolic.FunctionSpaces.SobolevLpPair p D => B z.fst) :=
    B.continuous.comp (WithLp.continuous_fst p.q _ _)
  have hclosed : IsClosed {z : PParabolic.FunctionSpaces.SobolevLpPair p D | A z.snd = B z.fst} := isClosed_eq hA hB
  have hsmooth : PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D ⊆ {z : PParabolic.FunctionSpaces.SobolevLpPair p D | A z.snd = B z.fst} := by
    rintro z ⟨φ, hφ, hφc, hφs, rfl⟩
    have hg := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D) hφ hφc
    have hv : MemLp φ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
      (hφ.continuous.memLp_of_hasCompactSupport hφc).restrict D
    change A (PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hφc).snd =
      B (PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hφc).fst
    have hleft : A (PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hφc).snd =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
      change inner ℝ (F x) ((hg.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ)) x) = _
      rw [hx, hy]
    have hright : B (PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hφc).fst =
        PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * ∫ x, φ x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [ContinuousLinearMap.lpPairing_eq_integral, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hk.coeFn_toLp, hv.coeFn_toLp] with x hx hy
      change K x * (hv.toLp φ) x = _
      rw [hx, hy]
    rw [hleft, hright]
    exact PParabolic.Regularity.Internal.LocalEnergy.Singular.torsion_weak_pLaplacian p hp R R₁ hR hR₁ φ hφ hφc hφs
  have hv := (closure_minimal hsmooth hclosed)
    (PParabolic.FunctionSpaces.Internal.isZeroTracePair_mem_closure_supportedSmoothPairs p v.toClass.property)
  have hleft : A v.gradientLp =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionGradient p x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [PParabolic.Analysis.Internal.fluxLpPairing_apply]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    change inner ℝ (F x) (v.gradientLp x) = _
    rw [hx]
  have hright : B v.scalarLp = PParabolic.Regularity.Internal.LocalEnergy.Singular.torsionLoad n p * ∫ x, v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [ContinuousLinearMap.lpPairing_eq_integral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hk.coeFn_toLp] with x hx
    change K x * v.scalarLp x = _
    rw [hx]
  exact hleft.symm.trans (hv.trans hright)

end Wiener.LocalEnergy.Singular
