/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Euclidean
public import PParabolic.FunctionSpaces.Sobolev.WeakGradient

/-! Coordinate divergence and smooth coordinate projections for spatial fluxes.-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section

namespace PParabolic.Equation

/-- The classical coordinate divergence of an ambient spatial flux. -/
def spatialDivergence {n : ℕ}
    (F : Space n → HilbertVec n) (x : Space n) : ℝ :=
  ∑ i : Fin n,
    fderiv ℝ (fun y : Space n => F y i) x (FunctionSpaces.Internal.basisVec i)

/-- The continuous linear map extracting one coordinate of a Hilbert vector. -/
noncomputable def componentCLM {n : ℕ} (i : Fin n) :
    HilbertVec n →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).comp
    (HilbertVec.continuousLinearEquivVec n).toContinuousLinearMap

/-- A coordinate of a `C¹` Hilbert-vector field is `C¹`, giving the required coordinate
regularity.
-/
theorem contDiff_spatialFlux_component {n : ℕ}
    {F : Space n → HilbertVec n}
    (hF : ContDiff ℝ 1 F) (i : Fin n) :
    ContDiff ℝ 1 (fun x : Space n => F x i) := by
  change ContDiff ℝ 1 (fun x => componentCLM i (F x))
  exact (componentCLM i).contDiff.comp hF

/-- The divergence of a continuously differentiable spatial field is continuous. -/
theorem continuous_spatialDivergence {n : ℕ}
    {F : Space n → HilbertVec n}
    (hF : ContDiff ℝ 1 F) :
    Continuous (spatialDivergence F) := by
  apply continuous_finsetSum
  intro i hi
  have hFi := contDiff_spatialFlux_component hF i
  exact (hFi.continuous_fderiv (by norm_num)).clm_apply continuous_const

end PParabolic.Equation
