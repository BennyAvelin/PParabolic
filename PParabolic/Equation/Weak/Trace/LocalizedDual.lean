/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.Multiplier.CutoffMap
public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
public import PParabolic.Equation.Operator.FluxLpContinuity
public import PParabolic.Equation.Evolution.Equation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace


/-! Compact spatial localization of the original flux dual. The product gradient
is retained in the test, so no boundary condition on the unlocalized solution is
used. These operators do not assume a time derivative or an energy path. -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal ContDiff

namespace Wiener.LocalEnergy.Weak.Trace
open Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Forgetting zero trace, continuously in the full Sobolev norm. -/
def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.dirichletToSobolev : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.Sobolev p ho :=
  LinearMap.mkContinuous
    { toFun v := ⟨v.toClass.val, PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p ho v.toClass.property⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
    (Classical.choose (PParabolic.FunctionSpaces.DirichletSpace.exists_norm_toClass_le
      (hn := hn) (p := p) (ho := ho) (hb := hb)))
    (Classical.choose_spec (PParabolic.FunctionSpaces.DirichletSpace.exists_norm_toClass_le
      (hn := hn) (p := p) (ho := ho) (hb := hb))).2

/-- Multiplication of an original Dirichlet test by the compact cutoff. -/
def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.cutoffTestMap (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D) :
    PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
  (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hb q hq hcq hsq).comp PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.dirichletToSobolev

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.cutoffTestMap_value_ae (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.cutoffTestMap q hq hcq hsq v).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => q x * v.scalarLp x :=
  PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb q hq hcq hsq (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.dirichletToSobolev v)

private theorem cutoffTestMap_gradient_ae (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.cutoffTestMap q hq hcq hsq v).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => q x • v.gradientLp x + v.scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient q x :=
  PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_gradient_ae hn hb q hq hcq hsq (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.dirichletToSobolev v)

/-- The localized homogeneous PDE derivative, with its actual negative sign. -/
def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.localizedFluxToDual (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D) :
    Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ]
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
  -((ContinuousLinearMap.compL ℝ _ _ _).flip (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.cutoffTestMap q hq hcq hsq)).comp
    PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.localizedFluxToDual_apply (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.localizedFluxToDual q hq hcq hsq F v =
      -(∫ x, inner ℝ (F x)
        (q x • v.gradientLp x + v.scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient q x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  change -(PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual F (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.cutoffTestMap q hq hcq hsq v)) = _
  rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards [Wiener.LocalEnergy.Weak.Trace.cutoffTestMap_gradient_ae q hq hcq hsq v] with x hx
  rw [hx]

theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.integrable_localizedFlux (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    Integrable (fun x => inner ℝ (F x)
      (q x • v.gradientLp x + v.scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient q x))
      (PParabolic.FunctionSpaces.spatialMeasure D) := by
  apply (PParabolic.FunctionSpaces.DirichletSpace.integrable_fluxDensity F (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.cutoffTestMap q hq hcq hsq v)).congr
  filter_upwards [Wiener.LocalEnergy.Weak.Trace.cutoffTestMap_gradient_ae q hq hcq hsq v] with x hx
  rw [hx]

private theorem norm_localizedFluxToDual_apply_le (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.localizedFluxToDual (hn := hn) (ho := ho) (hb := hb) q hq hcq hsq F‖ ≤
      ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.cutoffTestMap (hn := hn) (p := p) (ho := ho) (hb := hb) q hq hcq hsq‖ * ‖F‖ := by
  change ‖-((PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual F).comp
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.cutoffTestMap q hq hcq hsq))‖ ≤ _
  rw [norm_neg]
  calc
    _ ≤ ‖PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual F‖ * ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.cutoffTestMap q hq hcq hsq‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖F‖ * ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.cutoffTestMap q hq hcq hsq‖ :=
      mul_le_mul_of_nonneg_right (PParabolic.FunctionSpaces.DirichletSpace.norm_fluxDensityToDual_apply_le F) (norm_nonneg _)
    _ = _ := mul_comm _ _

/-- Boundedness of the actual flux operator supplies Bochner measurability and
conjugate integrability together; no separability of the dual is assumed. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_localizedFlux {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D)
    {F : α → Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)}
    (hF : MemLp F p.dual.q μ) :
    MemLp (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.localizedFluxToDual (hn := hn) (ho := ho) (hb := hb) q hq hcq hsq (F t))
      p.dual.q μ :=
  (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.localizedFluxToDual q hq hcq hsq).comp_memLp' hF

/-- The genuine compactly supported Dirichlet profile comes from full Sobolev
membership by the proved bounded multiplier, without zero trace on the input. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_cutoffProfile {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D) {z : α → PParabolic.Sobolev p ho}
    (hz : MemLp z p.q μ) :
    MemLp (fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hb q hq hcq hsq (z t)) p.q μ :=
  (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hb q hq hcq hsq).comp_memLp' hz

end Wiener.LocalEnergy.Weak.Trace
end
