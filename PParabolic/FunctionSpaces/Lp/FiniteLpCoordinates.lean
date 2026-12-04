/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Exponent
public import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace Wiener
end Wiener
namespace Wiener.FiniteLpCoordinates
end Wiener.FiniteLpCoordinates


/-! Finite-basis coordinates on the original arbitrary-measure real `Lp` space.

The basis is data, not a chosen canonical object. No change of target norm or
measure is made. A finite basis supplies the finite-dimensional continuity used
by `equivFunL`; the lifted maps are exactly Mathlib's `compLpL`.
-/

@[expose] public section

open MeasureTheory

namespace Wiener.FiniteLpCoordinates

variable {ι E : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous coordinate functional associated with the supplied basis. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinate (b : Module.Basis ι ℝ E) (i : ι) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
    b.equivFunL.toContinuousLinearMap

/-- Insert a scalar along the supplied basis vector, in the original target norm. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injection (b : Module.Basis ι ℝ E) (i : ι) : ℝ →L[ℝ] E :=
  ContinuousLinearMap.toSpanSingleton ℝ (b i)

@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinate_apply (b : Module.Basis ι ℝ E) (i : ι) (x : E) :
    PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinate b i x = b.equivFun x i := rfl

omit [Fintype ι] in
@[simp] theorem _root_.PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injection_apply (b : Module.Basis ι ℝ E) (i : ι) (c : ℝ) :
    PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injection b i c = c • b i := rfl

/-- Pointwise reconstruction in the original normed target. -/
private theorem sum_injection_coordinate (b : Module.Basis ι ℝ E) (x : E) :
    (∑ i, PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injection b i (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinate b i x)) = x :=
  b.sum_equivFun x

variable {α : Type*} [MeasurableSpace α]

/-- Coordinate projection on the same original measure and exponent. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp (b : Module.Basis ι ℝ E) (p : PParabolic.Exponent)
    (μ : Measure α) (i : ι) : Lp E p.q μ →L[ℝ] Lp ℝ p.q μ :=
  (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinate b i).compLpL p.q μ

/-- Basis-vector injection on the same original measure and exponent. -/
noncomputable def _root_.PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injectionLp (b : Module.Basis ι ℝ E) (p : PParabolic.Exponent)
    (μ : Measure α) (i : ι) : Lp ℝ p.q μ →L[ℝ] Lp E p.q μ :=
  (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injection b i).compLpL p.q μ

variable (b : Module.Basis ι ℝ E) (p : PParabolic.Exponent) (μ : Measure α)

/-- The lifted coordinate has the literal basis coordinate as its a.e. representative. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coeFn_coordinateLp (i : ι) (f : Lp E p.q μ) :
    (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp b p μ i f : α → ℝ) =ᵐ[μ] fun x => b.equivFun (f x) i :=
  ContinuousLinearMap.coeFn_compLpL (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinate b i) f

omit [Fintype ι] in
/-- The lifted injection has scalar multiplication by the basis vector as its
actual a.e. representative. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coeFn_injectionLp (i : ι) (g : Lp ℝ p.q μ) :
    (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injectionLp b p μ i g : α → E) =ᵐ[μ] fun x => g x • b i :=
  ContinuousLinearMap.coeFn_compLpL (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injection b i) g

/-- Integrability of every actual coordinate follows from the lifted map. -/
private theorem memLp_coordinate (i : ι) (f : Lp E p.q μ) :
    MemLp (fun x => b.equivFun (f x) i) p.q μ :=
  (Lp.memLp (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp b p μ i f)).ae_eq (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coeFn_coordinateLp b p μ i f)

omit [Fintype ι] in
/-- Integrability of the actual scalar multiple follows from the lifted injection. -/
private theorem memLp_injection (i : ι) (g : Lp ℝ p.q μ) :
    MemLp (fun x => g x • b i) p.q μ :=
  (Lp.memLp (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injectionLp b p μ i g)).ae_eq (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coeFn_injectionLp b p μ i g)

/-- Lifting to `Lp` does not increase the coordinate operator norm. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.norm_coordinateLp_le (i : ι) :
    ‖PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp b p μ i‖ ≤ ‖PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinate b i‖ :=
  ContinuousLinearMap.norm_compLpL_le _

omit [Fintype ι] in
/-- Lifting to `Lp` does not increase the injection operator norm. -/
private theorem norm_injectionLp_le (i : ι) :
    ‖PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injectionLp b p μ i‖ ≤ ‖PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injection b i‖ :=
  ContinuousLinearMap.norm_compLpL_le _

/-- The coordinate estimate uses the actual coordinate functional norm. -/
private theorem norm_coordinateLp_apply_le (i : ι) (f : Lp E p.q μ) :
    ‖PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp b p μ i f‖ ≤ ‖PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinate b i‖ * ‖f‖ :=
  ContinuousLinearMap.norm_compLp_le (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinate b i) f

omit [Fintype ι] in
/-- The injection estimate uses the actual basis-vector injection norm. -/
private theorem norm_injectionLp_apply_le (i : ι) (g : Lp ℝ p.q μ) :
    ‖PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injectionLp b p μ i g‖ ≤ ‖PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injection b i‖ * ‖g‖ :=
  ContinuousLinearMap.norm_compLp_le (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injection b i) g

omit [Fintype ι] [NormedSpace ℝ E] in
private theorem sum_coeFn (s : Finset ι) (g : ι → Lp E p.q μ) :
    (∑ i ∈ s, g i : Lp E p.q μ) =ᵐ[μ] fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Lp.coeFn_zero E p.q μ
  | @insert i s his ih =>
      rw [Finset.sum_insert his]
      filter_upwards [Lp.coeFn_add (g i) (∑ j ∈ s, g j), ih] with x hadd hsum
      rw [hadd, Pi.add_apply, hsum, Finset.sum_insert his]

/-- The finite sum of lifted coordinates reconstructs the representative a.e.,
including empty bases and arbitrary (possibly infinite or zero) measures. -/
private theorem coeFn_sum_injectionLp_coordinateLp (f : Lp E p.q μ) :
    (∑ i, PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injectionLp b p μ i (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp b p μ i f) : Lp E p.q μ)
      =ᵐ[μ] (f : α → E) := by
  classical
  have hsum := sum_coeFn p μ Finset.univ
    (fun i => PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injectionLp b p μ i (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp b p μ i f))
  have hcoordinate : ∀ i, ∀ᵐ x ∂μ,
      PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp b p μ i f x = b.equivFun (f x) i :=
    fun i => PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coeFn_coordinateLp b p μ i f
  have hinjection : ∀ i, ∀ᵐ x ∂μ,
      PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injectionLp b p μ i (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp b p μ i f) x =
        PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp b p μ i f x • b i :=
    fun i => PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coeFn_injectionLp b p μ i (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp b p μ i f)
  filter_upwards [hsum, Filter.eventually_all.mpr hcoordinate,
    Filter.eventually_all.mpr hinjection] with x hsum hcoordinate hinjection
  rw [hsum]
  calc
    (∑ i, PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injectionLp b p μ i (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp b p μ i f) x) =
        ∑ i, b.equivFun (f x) i • b i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hinjection i, hcoordinate i]
    _ = f x := b.sum_equivFun (f x)

/-- Exact reconstruction of the whole `Lp` class from its scalar coordinates.
No coordinate integrability, continuity, or reconstruction hypothesis is needed. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinate_reconstruction (f : Lp E p.q μ) :
    f = ∑ i, PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.injectionLp b p μ i (PParabolic.FunctionSpaces.Internal.FiniteLpCoordinates.coordinateLp b p μ i f) :=
  (Lp.ext (Wiener.FiniteLpCoordinates.coeFn_sum_injectionLp_coordinateLp b p μ f)).symm

end Wiener.FiniteLpCoordinates
