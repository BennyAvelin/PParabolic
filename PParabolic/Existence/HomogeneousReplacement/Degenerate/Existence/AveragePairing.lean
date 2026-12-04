/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Discrete.Profiles
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Compactness.Extraction
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Limit.FluxAveragePairing
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement
namespace Wiener.Replacement.Construction
end Wiener.Replacement.Construction


/-! Fubini transport of the literal time averages, with no exceptional set
depending on the spatial test. -/

public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Wiener.Replacement.Construction
open Evolution Evolution.StrongTimeAveraging Compactness

variable {α E F : Type*} [MeasurableSpace α]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure α} [SFinite μ] {b T : ℝ}

/-- Averaging after forming a physical pairing commutes with the spatial
integral. The test is arbitrary, and the equality holds at every time. -/
private theorem integral_pair_average (B : E →L[ℝ] F →L[ℝ] ℝ)
    (hbt : b < T) {K : ℕ} (hK : 0 < K)
    {f : α × PParabolic.FunctionSpaces.Evolution.Time b T → E} (hf : Integrable f (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (g : α → F)
    (hi : Integrable (fun xt => B (f xt) (g xt.1)) (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    (∫ x, B (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hK f (x, t)) (g x) ∂μ) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK (fun s => ∫ x, B (f (x, s)) (g x) ∂μ) t := by
  let k := PParabolic.FunctionSpaces.Internal.Evolution.uniformCellIndex hbt hK t
  let s := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.castSucc
  let r := PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hbt hK k.succ
  let ν := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s r
  let : IsFiniteMeasure ν := by dsimp [ν, PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  have hfc : Integrable f (μ.prod ν) :=
    hf.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hic : Integrable (fun xt => B (f xt) (g xt.1)) (μ.prod ν) :=
    hi.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  change (∫ x, B ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ • ∫ τ, f (x, τ) ∂ν) (g x) ∂μ) =
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep b T K)⁻¹ • ∫ τ, (∫ x, B (f (x, τ)) (g x) ∂μ) ∂ν
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [integral_const_mul]
  congr 1
  calc
    _ = ∫ x, ∫ τ, B (f (x, τ)) (g x) ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards [hfc.prod_right_ae] with x hx
      exact ((ContinuousLinearMap.apply ℝ ℝ (g x)).comp B).integral_comp_comm hx |>.symm
    _ = _ := (integral_integral_swap hic)

section Physical
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- Physical flux pairing, with the original spatial gradient test. -/
private theorem integral_flux_average (hbt : b < T) {K : ℕ} (hK : 0 < K)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    (∫ x, inner ℝ (PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hK f (x, t)) (v.gradientLp x)
      ∂PParabolic.FunctionSpaces.spatialMeasure D) =
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK
      (fun s => ∫ x, inner ℝ (f (x, s)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) t := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by dsimp [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure]; infer_instance
  exact integral_pair_average (innerSL ℝ) hbt hK (hf.integrable Fact.out) _
    (PParabolic.Analysis.Internal.integrable_dual_inner p hf ((Lp.memLp v.gradientLp).comp_fst (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) t

/-- Physical scalar pairing on the same literal product time averages. -/
private theorem integral_scalar_average (hbt : b < T) {K : ℕ} (hK : 0 < K)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    (∫ x, PParabolic.FunctionSpaces.Internal.Evolution.StrongTimeAveraging.uniformTimeAverageProduct hbt hK f (x, t) * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
    PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK
      (fun s => ∫ x, f (x, s) * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) t := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by dsimp [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure]; infer_instance
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  exact integral_pair_average (ContinuousLinearMap.mul ℝ ℝ) hbt hK
    (hf.integrable Fact.out) _ (hf.integrable_mul
      ((Lp.memLp v.scalarLp).comp_fst (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))) t

/-- Original raw finite time equations give the product-class equation on one
AE time set before every V test. No limiting equation is assumed. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.Construction.finite_density_equation
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hbt : b < T) {K : ℕ} (hK : 0 < K)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    {r : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hr : MemLp r p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (heq : ∀ t (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb),
      d t v + PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK
        (fun s => ∫ x, inner ℝ (f (x, s)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) t =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK
        (fun s => ∫ x, r (x, s) * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) t) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      d t v + (∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt hK (hf.toLp f) (x, t))
        (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt hK (hr.toLp r) (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hF := (PParabolic.Existence.Internal.Replacement.FluxAverage.coeFn_averageLp p.dual hbt hK (hf.toLp f)).trans
    (PParabolic.Existence.Internal.Replacement.FluxAverage.average_congr hbt hK hf.coeFn_toLp)
  have hR := (PParabolic.Existence.Internal.Replacement.FluxAverage.coeFn_averageLp p.dual hbt hK (hr.toLp r)).trans
    (PParabolic.Existence.Internal.Replacement.FluxAverage.average_congr hbt hK hr.coeFn_toLp)
  filter_upwards [PParabolic.Existence.Internal.Evolution.ae_spatial_sections_of_ae_spaceTime hF,
    PParabolic.Existence.Internal.Evolution.ae_spatial_sections_of_ae_spaceTime hR] with t htF htR
  intro v
  have hflux : (∫ x, inner ℝ (PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt hK (hf.toLp f) (x, t))
      (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK
        (fun s => ∫ x, inner ℝ (f (x, s)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) t := by
    rw [← Wiener.Replacement.Construction.integral_flux_average hbt hK hf v t]
    exact integral_congr_ae (htF.mono fun x hx => congrArg (fun y => inner ℝ y (v.gradientLp x)) hx)
  have hsource : (∫ x, PParabolic.Existence.Internal.Replacement.Compactness.averageDensity p.dual hb hbt hK (hr.toLp r) (x, t) *
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverageProfile hbt hK
        (fun s => ∫ x, r (x, s) * v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D) t := by
    rw [← Wiener.Replacement.Construction.integral_scalar_average hbt hK hr v t]
    apply integral_congr_ae
    filter_upwards [htR, v.toValueLp_ae hp] with x hx hv
    change PParabolic.Existence.Internal.Replacement.FluxAverage.averageLp p.dual hbt hK (hr.toLp r) (x, t) * _ = _
    rw [hx, hv]
  rw [hflux, hsource]
  exact heq t v
end Physical

end Wiener.Replacement.Construction
