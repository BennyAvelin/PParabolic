/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
Coordinate changes for space-time functions and their weak derivatives. -/

module

public import PParabolic.FunctionSpaces.Sobolev.WeakGradient
public import PParabolic.Equation.Weak.Basic.Definitions
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Topology.Algebra.Support
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Density
end Wiener.LocalEnergy.Weak.Density


/-! Product Lebesgue transport for joint smoothing with only spatial derivatives. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.Density

/-- The algebraic coordinate equivalence sends time to coordinate zero and
spatial coordinate `i` to coordinate `i.succ`. -/
noncomputable def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinateLinearEquiv {n : ℕ} :
    (PParabolic.Space n × ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
  (LinearEquiv.prodComm ℝ (PParabolic.Space n) ℝ).trans
    (Fin.consLinearEquiv ℝ (fun _ : Fin (n + 1) => ℝ))

/-- The actual continuous linear equivalence between the space-time product
carrier and the `Fin (n+1)` real-coordinate carrier. -/
noncomputable def _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate {n : ℕ} :
    (PParabolic.Space n × ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinateLinearEquiv.toContinuousLinearEquiv

/-- Full coordinate formula: time is the head and space is the tail. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_apply_eq_cons {n : ℕ} (z : (PParabolic.Space n × ℝ)) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z = Fin.cons z.2 z.1 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;>
    simp [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinateLinearEquiv]

@[simp] theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_apply_zero {n : ℕ} (z : (PParabolic.Space n × ℝ)) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z 0 = z.2 := by
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_apply_eq_cons]
  simp

@[simp] theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_apply_succ {n : ℕ} (z : (PParabolic.Space n × ℝ)) (i : Fin n) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z i.succ = z.1 i := by
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_apply_eq_cons]
  simp

/-- Full inverse formula for the coordinate equivalence. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symm_apply {n : ℕ} (y : Fin (n + 1) → ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y = (Fin.tail y, y 0) := by
  apply Prod.ext
  · funext i
    simp [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinateLinearEquiv]
  · simp [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate, PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinateLinearEquiv]

/-- The coordinate map preserves the actual product/Pi Lebesgue volume. This
uses Mathlib's Pi head/tail measure-preserving equivalence and product swap. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving {n : ℕ} :
    MeasurePreserving (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)) volume volume := by
  let q := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hq : MeasurePreserving q volume volume := by
    exact volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hqInv : MeasurePreserving q.symm volume volume := hq.symm
  have hswap : MeasurePreserving Prod.swap
      ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (PParabolic.Space n))) := by
    exact Measure.measurePreserving_swap
  have hcomp := hqInv.comp hswap
  have hfun : (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)) = q.symm ∘ Prod.swap := by
    funext z
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_apply_eq_cons]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [q, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv]
  rw [hfun]
  simpa [Measure.volume_eq_prod] using hcomp

/-- C-infinity (in particular C1) coordinate-side tests remain C-infinity
when pulled back to actual spacetime. -/
private theorem contDiff_spaceTimeCoordinate_pullback {n : ℕ} {m : WithTop ℕ∞}
    {f : (Fin (n + 1) → ℝ) → ℝ} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (fun z : (PParabolic.Space n × ℝ) => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) := by
  exact hf.comp PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.contDiff

/-- C-infinity spacetime tests remain C-infinity when expressed in the
`Fin (n+1)` coordinates. -/
private theorem contDiff_spaceTimeCoordinate_symm_pullback {n : ℕ} {m : WithTop ℕ∞}
    {φ : (PParabolic.Space n × ℝ) → ℝ} (hφ : ContDiff ℝ m φ) :
    ContDiff ℝ m (fun y : Fin (n + 1) → ℝ => φ (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)) := by
  exact hφ.comp PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm.contDiff

/-- The derivative of a coordinate-side function pulled back to spacetime is
obtained by applying the coordinate-side derivative to the explicit head/tail
image of the direction. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.fderiv_spaceTimeCoordinate_pullback_apply {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} {z : (PParabolic.Space n × ℝ)}
    (hf : DifferentiableAt ℝ f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) (w : (PParabolic.Space n × ℝ)) :
    fderiv ℝ (fun z : (PParabolic.Space n × ℝ) => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) z w =
      fderiv ℝ f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z) (Fin.cons w.2 w.1) := by
  have hcoord : HasFDerivAt (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n))
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.toContinuousLinearMap) z :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.hasFDerivAt (x := z)
  have hcomp := hf.hasFDerivAt.comp z hcoord
  have hcomp' : fderiv ℝ (fun z : (PParabolic.Space n × ℝ) => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) z =
      (fderiv ℝ f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)).comp PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.toContinuousLinearMap := by
    simpa only [Function.comp_def] using hcomp.fderiv
  calc
    fderiv ℝ (fun z : (PParabolic.Space n × ℝ) => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) z w =
        ((fderiv ℝ f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)).comp
          PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.toContinuousLinearMap) w := by rw [hcomp']
    _ = fderiv ℝ f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z) (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate w) := rfl
    _ = fderiv ℝ f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z) (Fin.cons w.2 w.1) := by
      simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_apply_eq_cons]

/-- The spatial directional derivative is transported with a zero time head. -/
private theorem fderiv_spaceTimeCoordinate_spatial {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} {z : (PParabolic.Space n × ℝ)}
    (hf : DifferentiableAt ℝ f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) (v : PParabolic.Space n) :
    fderiv ℝ (fun z : (PParabolic.Space n × ℝ) => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) z (v, 0) =
      fderiv ℝ f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z) (Fin.cons 0 v) := by
  simpa using PParabolic.Equation.Internal.LocalEnergy.Weak.Density.fderiv_spaceTimeCoordinate_pullback_apply hf (v, 0)

/-- C1 test functions obey the spatial derivative transport formula. -/
private theorem fderiv_spaceTimeCoordinate_C1_spatial {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℝ} {z : (PParabolic.Space n × ℝ)}
    (hf : ContDiff ℝ 1 f) (v : PParabolic.Space n) :
    fderiv ℝ (fun z : (PParabolic.Space n × ℝ) => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) z (v, 0) =
      fderiv ℝ f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z) (Fin.cons 0 v) := by
  apply fderiv_spaceTimeCoordinate_spatial
  exact (hf.contDiffAt.differentiableAt (by norm_num))

/-- Open domains transfer in both directions under the actual coordinate map. -/
private theorem isOpen_spaceTimeCoordinate_image_iff {n : ℕ} (U : Set ((PParabolic.Space n × ℝ))) :
    IsOpen (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate '' U) ↔ IsOpen U :=
  PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.toHomeomorph.isOpen_image

/-- Compact support transfers in both directions under the actual coordinate
map. -/
private theorem hasCompactSupport_spaceTimeCoordinate_comp_iff {n : ℕ} {E : Type*}
    [Zero E] (f : (Fin (n + 1) → ℝ) → E) :
    HasCompactSupport (fun z : (PParabolic.Space n × ℝ) => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) ↔
      HasCompactSupport f := by
  constructor
  · intro hf
    have h := hf.comp_homeomorph PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.toHomeomorph.symm
    change HasCompactSupport
      (fun y : Fin (n + 1) → ℝ =>
        f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.toHomeomorph.symm y))) at h
    have hfun : (fun y : Fin (n + 1) → ℝ =>
        f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.toHomeomorph.symm y))) = f := by
      funext y
      simp
    rw [hfun] at h
    exact h
  · intro hf
    exact hf.comp_homeomorph PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.toHomeomorph


/-- Transport any Banach-valued Lp profile to joint coordinates. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_symmPullback_memLp {n : ℕ} {q : ℝ≥0∞}
    {X : Type*} [NormedAddCommGroup X] {f : PParabolic.Space n × ℝ → X}
    (hf : MemLp f q volume) :
    MemLp (fun y : PParabolic.Space (n + 1) => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate.symm y)) q volume := by
  exact hf.comp_measurePreserving
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving.symm
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate (n := n)).toHomeomorph.toMeasurableEquiv)

/-- Transport the exact target seminorm, including the physical Hilbert norm. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.eLpNorm_comp_spaceTimeCoordinate {n : ℕ} {q : ℝ≥0∞}
    {X : Type*} [NormedAddCommGroup X] {f : PParabolic.Space (n + 1) → X}
    (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun z : PParabolic.Space n × ℝ => f (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) q volume =
      eLpNorm f q volume :=
  eLpNorm_comp_measurePreserving hf PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate_measurePreserving

private theorem coordinateSpatialBasis {n : ℕ} (i : Fin n) :
    Fin.cons (0 : ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i) = PParabolic.FunctionSpaces.Internal.basisVec i.succ := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [PParabolic.FunctionSpaces.Internal.basisVec_apply, eq_comm]
  · simp [PParabolic.FunctionSpaces.Internal.basisVec_apply, (Fin.succ_injective _).eq_iff, eq_comm]

/-- The actual spatial derivative after joint-coordinate transport. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Density.testSpatialGradient_pullback {n : ℕ}
    {ψ : PParabolic.Space (n + 1) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (z : PParabolic.Space n × ℝ) (i : Fin n) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun z => ψ (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) z i =
      (fderiv ℝ ψ (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) (PParabolic.FunctionSpaces.Internal.basisVec i.succ) := by
  change fderiv ℝ (fun z => ψ (PParabolic.Equation.Internal.LocalEnergy.Weak.Density.spaceTimeCoordinate z)) z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) = _
  rw [Wiener.LocalEnergy.Weak.Density.fderiv_spaceTimeCoordinate_spatial
    ((hψ.differentiable (by norm_num)).differentiableAt), Wiener.LocalEnergy.Weak.Density.coordinateSpatialBasis]

end Wiener.LocalEnergy.Weak.Density
