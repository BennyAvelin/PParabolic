/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
namespace SpherePolar
end SpherePolar

public section
noncomputable section
open Set Metric Module MeasureTheory
open scoped InnerProductSpace ContDiff ENNReal
open Set Metric Module
open scoped InnerProductSpace ContDiff
namespace SpherePolar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ} [Fact (finrank ℝ E = d+1)]
theorem _root_.PParabolic.Analysis.Internal.SpherePolar.contDiff_stereographic_inverse (v : sphere (0 : E) 1) :
    ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin d) =>
      ((stereographic' d v).symm x : E)) := by
  let U : (ℝ ∙ (v : E))ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (OrthonormalBasis.fromOrthogonalSpanSingleton d
    (ne_zero_of_mem_unit_sphere v)).repr
  have h := (contDiff_stereoInvFunAux (v := (v : E)) (m := 1)).comp
    ((ℝ ∙ (v : E))ᗮ.subtypeL.contDiff.comp U.symm.contDiff)
  convert h using 1
  ext x
  simp [stereographic'_symm_apply, stereoInvFunAux, U, smul_add, smul_smul]

theorem _root_.PParabolic.Analysis.Internal.SpherePolar.injective_stereographic_inverse (v : sphere (0 : E) 1) :
    Function.Injective (fun x : EuclideanSpace ℝ (Fin d) =>
      ((stereographic' d v).symm x : E)) := by
  intro x y h
  have h' : (stereographic' d v).symm x = (stereographic' d v).symm y := Subtype.ext h
  have hx : x ∈ (stereographic' d v).target := by simp
  have hy : y ∈ (stereographic' d v).target := by simp
  exact (stereographic' d v).symm.injOn hx hy h'

theorem _root_.PParabolic.Analysis.Internal.SpherePolar.two_stereographic_sources_cover (v : sphere (0 : E) 1) :
    (stereographic' d v).source ∪ (stereographic' d (-v)).source = univ := by
  rw [stereographic'_source, stereographic'_source]
  ext x
  simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
  by_cases h : x = v
  · right
    subst x
    exact ne_neg_of_mem_unit_sphere ℝ v
  · exact Or.inl h
end SpherePolar
namespace SpherePolar
open Set Metric Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ} [Fact (finrank ℝ E = d+1)]
/-- Two charts, with open full Euclidean domains, cover the sphere. -/
private theorem finite_sphere_atlas (v : sphere (0 : E) 1) :
    ∃ c : Bool → EuclideanSpace ℝ (Fin d) → E,
      (∀ i, ContDiff ℝ 1 (c i) ∧ Function.Injective (c i)) ∧
      (∀ i u, ‖c i u‖ = 1) ∧
      (∀ x : sphere (0 : E) 1, ∃ i u, c i u = (x : E)) := by
  let pole : Bool → sphere (0 : E) 1 := fun i => if i then v else -v
  refine ⟨fun i u => ((stereographic' d (pole i)).symm u : E), ?_, ?_, ?_⟩
  · intro i
    exact ⟨PParabolic.Analysis.Internal.SpherePolar.contDiff_stereographic_inverse (pole i), PParabolic.Analysis.Internal.SpherePolar.injective_stereographic_inverse (pole i)⟩
  · intro i u
    exact norm_eq_of_mem_sphere ((stereographic' d (pole i)).symm u)
  · intro x
    have hx : x ∈ (stereographic' d v).source ∪ (stereographic' d (-v)).source := by
      rw [PParabolic.Analysis.Internal.SpherePolar.two_stereographic_sources_cover v]
      exact mem_univ x
    rcases hx with hx | hx
    · refine ⟨true, stereographic' d v x, ?_⟩
      exact congrArg Subtype.val ((stereographic' d v).left_inv hx)
    · refine ⟨false, stereographic' d (-v) x, ?_⟩
      exact congrArg Subtype.val ((stereographic' d (-v)).left_inv hx)
end SpherePolar

namespace SpherePolar
/-- A finite atlas exists in every positive Euclidean dimension. -/
private theorem exists_finite_sphere_atlas (d : ℕ) :
    ∃ c : Bool → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d+1)),
      (∀ i, ContDiff ℝ 1 (c i) ∧ Function.Injective (c i)) ∧
      (∀ i u, ‖c i u‖ = 1) ∧
      (∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d+1))) 1,
        ∃ i u, c i u = (x : EuclideanSpace ℝ (Fin (d+1)))) := by
  let : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d+1))) = d+1) := ⟨by simp⟩
  obtain ⟨v, hv⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin (d+1))) (by norm_num : (0:ℝ) ≤ 1)
  exact finite_sphere_atlas ⟨v, by simpa using hv⟩
end SpherePolar
