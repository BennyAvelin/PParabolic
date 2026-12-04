/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
public import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.FluxBase
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.Coercivity
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ParentAdapters
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Obstacle

private instance c11C10EquationHolder (p : PParabolic.Exponent) :
    ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm

private theorem c11SourceBeta_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (y : PParabolic.Space n × ℝ) (s : ℝ) :
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y s =
      PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y s := by
  rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source]
  rfl

/-- Assuming the section identities `hFsections`, `hPsections`, `hGsections`, the
coefficient identity `hcoeff`, and the joint equation `hEquation`, the equation
holds for the corresponding source flux, gradient, and penalty maps. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c11_c10_equation_to_parent {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (epsilon : ℝ) (he : 0 < epsilon) (h : PParabolic.Space n × ℝ → ℝ)
    (F Pmap : d.X → Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (Gmap : d.X → Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
    (hFsections : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      F w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (hPsections : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Pmap w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p
        (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (w.1 t) x)
    (hGsections : ∀ w, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      Gmap w (x,t) = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) x)
    (hcoeff : h =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerCoefficient d)
    (u : d.X) (du : d.XStar)
    (hEquation : ∀ v : d.X,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, (inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon (fun z => max (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataResidualFunction d z) 0) y
            (Pmap u y - d.psiExtension y) * Pmap v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, d.q y * Pmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :
    ∀ v : d.X,
      (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
          (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d +
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d =
        ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
  let c11EquationSpatialFinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure d.D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d).measure_lt_top.ne
  let c11EquationTimeFinite : IsFiniteMeasure (PParabolic.FunctionSpaces.timeMeasure d.T) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let c11EquationProductFinite : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := inferInstance
  have hFae (w : d.X) : (F w : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (Pmap w : PParabolic.Space n × ℝ → ℝ) :=
    PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c10Parent_value_ae_of_sections d w (F w) (Pmap w) (hFsections w) (hPsections w)
  have hGradient (w : d.X) : Gmap w = PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d w := by
    let e := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv d
    have he : ∀ f, ∀ᵐ t ∂PParabolic.FunctionSpaces.timeMeasure d.T,
        (e f t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure d.D]
          (fun x => f (x,t)) :=
      Classical.choose_spec (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientSectionEquiv_existsUnique d).exists
    have hIter : e (Gmap w) = e (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d w) := by
      apply Lp.ext
      filter_upwards [he (Gmap w), hGsections w, (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct_spec d w).1]
        with t h₁ h₃ h₄
      apply Lp.ext
      have hmap : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d (w.1 t) : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure d.D] (fun x => (w.val t).val.fst.val.snd x) :=
        Lp.ext_iff.mp (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply d (w.1 t))
      filter_upwards [h₁, h₃, h₄, hmap] with x hx₁ hx₃ hx₄ hxmap
      exact hx₁.trans (hx₃.trans (hxmap.trans hx₄.symm))
    exact e.injective hIter
  have hGradAE (w : d.X) :
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d w : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => Gmap w y) := Lp.ext_iff.mp (hGradient w).symm
  have hq : (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d]
      (fun y => d.q y) := by
    change (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d : PParabolic.Space n × ℝ → ℝ) =ᵐ[
      (PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T)] (fun y => d.q y)
    rw [← PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d]
    exact PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct_ae d
  intro v
  have hFlux : (∫ y, inner ℝ (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct d u y)
      (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeGradientProduct d v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y))
        (Gmap v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    apply integral_congr_ae
    filter_upwards [PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataTimeFluxProduct_ae d u, hGradAE u, hGradAE v] with y hf hu hv
    exact congrArg₂ (inner ℝ)
      (hf.trans (congrArg (fun z => PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y z) hu)) hv
  have hPenalty : (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta epsilon h y (F u y - d.psiExtension y) * F v y
      ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Pmap u y - d.psiExtension y) * Pmap v y
        ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    apply integral_congr_ae
    filter_upwards [hcoeff, hFae u, hFae v] with y hh hu hv
    rw [PParabolic.Existence.Internal.Resolutivity.Obstacle.cappedPenaltyBeta_eq_source, hu, hv, hh]
    rfl
  have hQ : (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) =
      ∫ y, d.q y * Pmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := by
    apply integral_congr_ae
    filter_upwards [hq, hFae v] with y hqv hv
    exact congrArg₂ (fun a b : ℝ => a * b) hqv hv
  have hIntegrability := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_product_integrability d epsilon he (Pmap u) (Gmap u)
  have hFluxInt : Integrable (fun y => inner ℝ
      (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y))
      (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p hIntegrability.1 (Lp.memLp (Gmap v))
  have hPenaltyDual : MemLp (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
      (Pmap u y - d.psiExtension y)) p.dual.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    hIntegrability.2.1.mono_exponent le_top
  have hPenaltyInt : Integrable (fun y => PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y
      (Pmap u y - d.psiExtension y) * Pmap v y) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
    hPenaltyDual.integrable_mul (Lp.memLp (Pmap v))
  have hSource := hEquation v
  simp only [Wiener.Resolutivity.Obstacle.c11SourceBeta_eq] at hSource
  have hSplit := integral_add hFluxInt hPenaltyInt
  calc
    _ = (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y))
          (Gmap v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
        (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Pmap u y - d.psiExtension y) * Pmap v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) :=
      congrArg₂ (fun a b : ℝ =>
        (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + a + b) hFlux hPenalty
    _ = (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        ((∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y))
          (Gmap v y) ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) +
        (∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Pmap u y - d.psiExtension y) * Pmap v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) := add_assoc _ _ _
    _ = (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) +
        (∫ y, inner ℝ (PParabolic.Existence.Internal.shiftedFlux p d.delta d.aExtension y (Gmap u y)) (Gmap v y) +
          PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerBeta d epsilon y (Pmap u y - d.psiExtension y) * Pmap v y
          ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := congrArg (fun z : ℝ =>
            (∫ t, du.val t (v.val t) ∂PParabolic.FunctionSpaces.timeMeasure d.T) + z) hSplit.symm
    _ = ∫ y, d.q y * Pmap v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hSource
    _ = ∫ y, PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerQProduct d y * F v y ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d := hQ.symm

end Wiener.Resolutivity.Obstacle
end
