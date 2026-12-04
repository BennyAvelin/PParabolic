/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
public import PParabolic.Equation.Operator.SpatialDivergence
public import PParabolic.Equation.Weak.Testing.GradientProductDuality

/-! Spatial divergence and flux transport on zero-trace slices and spacetime profiles. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace PParabolic.Equation.Internal.LocalEnergy.Weak.Testing
/-- Coordinate projection for a Hilbert-space flux. -/
noncomputable def fluxCoordinate {n : ℕ} (i : Fin n) :
    PParabolic.HilbertVec n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
    (PParabolic.HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap
end PParabolic.Equation.Internal.LocalEnergy.Weak.Testing

namespace PParabolic.Equation.Internal
/-- Trace of the spatial block of a space-time derivative, summing only the
spatial coordinate directions. -/
def spatialTrace {n : ℕ} :
    (Space n × ℝ →L[ℝ] HilbertVec n) → ℝ := fun L =>
  ∑ i : Fin n, (L (FunctionSpaces.Internal.basisVec i, 0)) i

private theorem spatialTrace_continuous {n : ℕ} :
    Continuous (@spatialTrace n) := by
  apply continuous_finsetSum
  intro i hi
  exact ((PParabolic.Equation.componentCLM i).comp
    ((ContinuousLinearMap.apply ℝ (E := Space n × ℝ) (Fₗ := HilbertVec n))
      (FunctionSpaces.Internal.basisVec i, (0 : ℝ)))).continuous

/-- The joint ambient formula for the spatial divergence, used to establish
product-class membership. -/
def spaceTimeSpatialDivergence {n : ℕ}
    (F : Space n × ℝ → HilbertVec n) (z : Space n × ℝ) : ℝ :=
  ∑ i : Fin n, fderiv ℝ (fun w : Space n × ℝ => F w i) z
    (FunctionSpaces.Internal.basisVec i, 0)

private theorem jointSpatialDivergence_eq_trace {n : ℕ}
    {F : Space n × ℝ → HilbertVec n} (hF : ContDiff ℝ 1 F)
    (z : Space n × ℝ) :
    spaceTimeSpatialDivergence F z = spatialTrace (fderiv ℝ F z) := by
  have hcomp (i : Fin n) :
      fderiv ℝ (fun w : Space n × ℝ => F w i) z =
        (PParabolic.Equation.componentCLM i).comp (fderiv ℝ F z) := by
    change fderiv ℝ ((PParabolic.Equation.componentCLM i) ∘ F) z = _
    rw [fderiv_comp z (PParabolic.Equation.componentCLM i).differentiableAt
      ((hF.differentiable (by norm_num)) z)]
    simp
  simp only [spaceTimeSpatialDivergence, spatialTrace]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hcomp i]
  rfl

/-- Continuity of the ambient spatial divergence follows from joint C¹
regularity. -/
theorem continuous_spaceTimeSpatialDivergence {n : ℕ}
    {F : Space n × ℝ → HilbertVec n} (hF : ContDiff ℝ 1 F) :
    Continuous (spaceTimeSpatialDivergence F) := by
  rw [show spaceTimeSpatialDivergence F =
      spatialTrace ∘ fderiv ℝ F from by
        funext z
        exact jointSpatialDivergence_eq_trace hF z]
  exact spatialTrace_continuous.comp (hF.continuous_fderiv (by norm_num))

/-- Compact support of the ambient spatial divergence follows from compact
support of the joint field. -/
theorem hasCompactSupport_spaceTimeSpatialDivergence {n : ℕ}
    {F : Space n × ℝ → HilbertVec n} (hF : ContDiff ℝ 1 F)
    (hcF : HasCompactSupport F) :
    HasCompactSupport (spaceTimeSpatialDivergence F) := by
  rw [show spaceTimeSpatialDivergence F =
      spatialTrace ∘ fderiv ℝ F from by
        funext z
        exact jointSpatialDivergence_eq_trace hF z]
  exact (hcF.fderiv ℝ).comp_left (by simp [spatialTrace])
/-- Send a spacetime scalar density to its time-dependent Dirichlet-dual
functional by integrating against spatial test functions. -/
noncomputable def spatialReactionFunctional {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b τ : ℝ) :
    Lp ℝ p.dual.q (FunctionSpaces.Evolution.spaceTimeMeasure D b τ) →L[ℝ]
      Lp (StrongDual ℝ (FunctionSpaces.DirichletSpace hn p ho hb)) p.dual.q
        (FunctionSpaces.Evolution.timeMeasure b τ) :=
  Classical.choose (Classical.choose_spec
    (Equation.Internal.Evolution.exists_spaceTimeDensityToDual
      (hn := hn) (p := p) (ho := ho) (hb := hb) (b := b) (T := τ)))

/-- The fixed spacetime Lᵖ′ class of an ambient compact C¹ flux, restricted to the
exact source cylinder.
-/
noncomputable def spacetimeFluxClass {n : ℕ} (p : Exponent)
    (D : GeneralReference.ReferenceDomain n) (b τ : ℝ) (_hbt : b < τ)
    (F : Space n × ℝ → HilbertVec n) (hF : ContDiff ℝ 1 F)
    (hcF : HasCompactSupport F) :
    Lp (HilbertVec n) p.dual.q
      (FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) := by
  let hmem : MemLp F p.dual.q volume := hF.continuous.memLp_of_hasCompactSupport hcF
  let hres := hmem.restrict (D.carrier ×ˢ Set.Ioo b τ)
  exact Lp.compMeasurePreserving PParabolic.Equation.Internal.cylinderProductToSpaceTime
    (PParabolic.Equation.Internal.measurePreserving_cylinderProductToSpaceTime D.carrier b τ)
    (hres.toLp F)

end PParabolic.Equation.Internal

namespace PParabolic.Equation
/-- At a fixed time, the ambient spatial divergence equals the divergence of
the corresponding spatial slice. -/
theorem spaceTimeSpatialDivergence_eq_spatialFluxDivergence_slice {n : ℕ}
    {F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hF : ContDiff ℝ 1 F) (t : ℝ) (x : PParabolic.Space n) :
    PParabolic.Equation.Internal.spaceTimeSpatialDivergence F (x, t) =
      PParabolic.Equation.spatialDivergence
        (fun y : PParabolic.Space n => F (y, t)) x := by
  have hcomp (i : Fin n) :
      fderiv ℝ (fun y : PParabolic.Space n => F (y, t) i) x
          (PParabolic.FunctionSpaces.Internal.basisVec i) =
        fderiv ℝ (fun z : PParabolic.Space n × ℝ => F z i) (x, t)
          (PParabolic.FunctionSpaces.Internal.basisVec i, 0) := by
    let e : PParabolic.Space n → PParabolic.Space n × ℝ := fun y => (y, t)
    have he : DifferentiableAt ℝ e x := by fun_prop
    have hFiCD : ContDiff ℝ 1 (fun z : PParabolic.Space n × ℝ => F z i) := by
      change ContDiff ℝ 1
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i ∘ F)
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.fluxCoordinate i).contDiff.comp hF
    have hFi : DifferentiableAt ℝ (fun z : PParabolic.Space n × ℝ => F z i) (x, t) :=
      (hFiCD.differentiable (by norm_num)) (x, t)
    rw [show (fun y : PParabolic.Space n => F (y, t) i) =
        (fun z : PParabolic.Space n × ℝ => F z i) ∘ e from rfl]
    rw [fderiv_comp x hFi he]
    have hederiv : fderiv ℝ e x =
        (ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod 0 := by
      simp [e, DifferentiableAt.fderiv_prodMk]
    rw [hederiv]
    rfl
  simp only [PParabolic.Equation.Internal.spaceTimeSpatialDivergence,
    PParabolic.Equation.spatialDivergence]
  apply Finset.sum_congr rfl
  intro i hi
  exact (hcomp i).symm
/-- The coercion of the restricted-cylinder flux class agrees almost
everywhere with the ambient flux evaluated at the corresponding spacetime
point. -/
theorem coe_spacetimeFluxClass_ae_eq {n : ℕ}
    (p : PParabolic.Exponent) (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hF : ContDiff ℝ 1 F) (hcF : HasCompactSupport F) :
    (PParabolic.Equation.Internal.spacetimeFluxClass
      p D b τ hbt F hF hcF : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b τ → PParabolic.HilbertVec n) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ]
      fun z => F (z.1, z.2.val) := by
  let hmem : MemLp F p.dual.q volume := hF.continuous.memLp_of_hasCompactSupport hcF
  let hres := hmem.restrict (D.carrier ×ˢ Ioo b τ)
  let u := hres.toLp F
  let mp := PParabolic.Equation.Internal.measurePreserving_cylinderProductToSpaceTime D.carrier b τ
  change (Lp.compMeasurePreserving PParabolic.Equation.Internal.cylinderProductToSpaceTime mp u :
      PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
        PParabolic.HilbertVec n) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ] _
  have hu := mp.quasiMeasurePreserving.ae hres.coeFn_toLp
  filter_upwards [Lp.coeFn_compMeasurePreserving u mp, hu] with z hcomp hres
  exact hcomp.trans hres
end PParabolic.Equation
