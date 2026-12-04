/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SurfaceMeasure
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Restriction
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.Complete
namespace Wiener
end Wiener
namespace Wiener.BoundaryTrace
end Wiener.BoundaryTrace


/-! Functional extension into actual boundary Lp. The conditional theorem below
is internal infrastructure; its comparison and density premises must be proved
from source geometry inside the eventual source-facing theorem. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.BoundaryTrace

/-- INTERNAL CONDITIONAL functional construction. This theorem does not establish
an original-data geometric trace theorem by assuming its analytic prerequisites. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.BoundaryTrace.existsUnique_spatialTrace_of_smooth_estimate_dense {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (C : ℝ) (hC : 0 < C)
    (hestimate : ∀ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hc : HasCompactSupport φ),
      MemLp (fun ξ : PParabolic.HilbertVec n => φ ξ.toVec) p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) ∧
      (eLpNorm (fun ξ : PParabolic.HilbertVec n => φ ξ.toVec) p.q
        (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D)).toReal ≤ C * ‖PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc‖)
    (hdensity : ∀ (z : PParabolic.Sobolev p hD) (ε : ℝ), 0 < ε →
      ∃ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
        (hc : HasCompactSupport φ), ‖PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hc - z‖ < ε) :
    ∃! T : PParabolic.Sobolev p hD →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D),
      (∀ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
        (hc : HasCompactSupport φ),
        (T (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hc) : PParabolic.HilbertVec n → ℝ)
          =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] (fun ξ : PParabolic.HilbertVec n => φ ξ.toVec)) ∧
      ∃ B : ℝ, 0 < B ∧ ∀ z : PParabolic.Sobolev p hD, ‖T z‖ ≤ B * ‖z‖ := by
  let E := TestFunction (⊤ : TopologicalSpace.Opens (PParabolic.Space n)) ℝ ⊤
  let value : E → PParabolic.Sobolev p hD := fun φ =>
    PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ φ.contDiff φ.hasCompactSupport
  let i : E →ₗ[ℝ] PParabolic.Sobolev p hD :=
    { toFun := value
      map_add' := by
        intro φ ψ
        apply PParabolic.Sobolev.value_injective p hD
        apply Lp.ext
        filter_upwards [(PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD (φ + ψ)
            (φ + ψ).contDiff (φ + ψ).hasCompactSupport).1,
          (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD φ φ.contDiff φ.hasCompactSupport).1,
          (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD ψ ψ.contDiff ψ.hasCompactSupport).1,
          Lp.coeFn_add (value φ).val.fst (value ψ).val.fst] with x hsum hφ hψ hadd
        change (value (φ + ψ)).val.fst x = ((value φ).val.fst + (value ψ).val.fst) x
        change (value (φ + ψ)).val.fst x = (φ + ψ) x at hsum
        change (value φ).val.fst x = φ x at hφ
        change (value ψ).val.fst x = ψ x at hψ
        rw [hadd, Pi.add_apply, hsum, hφ, hψ]
        rfl
      map_smul' := by
        intro c φ
        apply PParabolic.Sobolev.value_injective p hD
        apply Lp.ext
        filter_upwards [(PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD (c • φ)
            (c • φ).contDiff (c • φ).hasCompactSupport).1,
          (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass_ae p hD φ φ.contDiff φ.hasCompactSupport).1,
          Lp.coeFn_smul c (value φ).val.fst] with x hscalar hφ hsmul
        change (value (c • φ)).val.fst x = (c • (value φ).val.fst) x
        change (value (c • φ)).val.fst x = (c • φ) x at hscalar
        change (value φ).val.fst x = φ x at hφ
        rw [hsmul, Pi.smul_apply, hscalar, hφ]
        rfl }
  have hmem (φ : E) : MemLp (fun ξ : PParabolic.HilbertVec n => φ ξ.toVec)
      p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) :=
    (hestimate φ φ.contDiff φ.hasCompactSupport).1
  let boundaryValue : E → Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) := fun φ =>
    (hmem φ).toLp (fun ξ : PParabolic.HilbertVec n => φ ξ.toVec)
  let b : E →ₗ[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D) :=
    { toFun := boundaryValue
      map_add' := by
        intro φ ψ
        apply Lp.ext
        filter_upwards [(hmem (φ + ψ)).coeFn_toLp, (hmem φ).coeFn_toLp,
          (hmem ψ).coeFn_toLp, Lp.coeFn_add (boundaryValue φ) (boundaryValue ψ)]
          with ξ hsum hφ hψ hadd
        change boundaryValue (φ + ψ) ξ = (boundaryValue φ + boundaryValue ψ) ξ
        rw [hadd, Pi.add_apply, hsum, hφ, hψ]
        rfl
      map_smul' := by
        intro c φ
        apply Lp.ext
        filter_upwards [(hmem (c • φ)).coeFn_toLp, (hmem φ).coeFn_toLp,
          Lp.coeFn_smul c (boundaryValue φ)] with ξ hscalar hφ hsmul
        change boundaryValue (c • φ) ξ = (c • boundaryValue φ) ξ
        rw [hsmul, Pi.smul_apply, hscalar, hφ]
        rfl }
  have hbound (φ : E) : ‖b φ‖ ≤ C * ‖i φ‖ := by
    change ‖(hmem φ).toLp (fun ξ : PParabolic.HilbertVec n => φ ξ.toVec)‖ ≤
      C * ‖PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ φ.contDiff φ.hasCompactSupport‖
    rw [Lp.norm_toLp]
    exact (hestimate φ φ.contDiff φ.hasCompactSupport).2
  have hdense : DenseRange i := by
    intro z
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨φ, hφ, hc, hclose⟩ := hdensity z ε hε
    let ψ : E := ⟨φ, hφ, hc, subset_univ _⟩
    refine ⟨i ψ, ⟨ψ, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    change ‖z - PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hc‖ < ε
    rw [norm_sub_rev]
    exact hclose
  let T := b.extendOfNorm i
  have hagree : ∀ (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hc : HasCompactSupport φ),
      (T (PParabolic.FunctionSpaces.Internal.BoundaryTrace.globalSmoothClass p hD φ hφ hc) : PParabolic.HilbertVec n → ℝ)
        =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] (fun ξ : PParabolic.HilbertVec n => φ ξ.toVec) := by
    intro φ hφ hc
    let ψ : E := ⟨φ, hφ, hc, subset_univ _⟩
    have he : T (i ψ) = b ψ := LinearMap.extendOfNorm_eq hdense ⟨C, hbound⟩ ψ
    change (T (i ψ) : PParabolic.HilbertVec n → ℝ) =ᵐ[PParabolic.FunctionSpaces.Internal.BoundaryTrace.boundarySurfaceMeasure D] _
    rw [he]
    exact (hmem ψ).coeFn_toLp
  refine ⟨T, ⟨hagree, ⟨C, hC, ?_⟩⟩, ?_⟩
  · exact LinearMap.norm_extendOfNorm_apply_le hdense C hbound
  · intro S hS
    have he : S.toLinearMap.comp i = b := by
      apply LinearMap.ext
      intro φ
      apply Lp.ext
      exact (hS.1 φ φ.contDiff φ.hasCompactSupport).trans (hmem φ).coeFn_toLp.symm
    exact (LinearMap.extendOfNorm_unique hdense C hbound S he).symm

end Wiener.BoundaryTrace
end
