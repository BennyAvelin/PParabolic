/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.CutoffTimeSection
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.ProductGradientLimit
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The actual fixed smooth cutoff and its spatial gradient are measurable,
bounded joint fields in every finite-cylinder Lp class. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_cutoff_joint_fields {n : ℕ} {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) (a b : ℝ) (r : ℝ≥0∞)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) :
    let B : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun z => φ (z.1,z.2.val)
    let K : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n := fun z => PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => φ (x,z.2.val)) z.1
    Measurable B ∧ MemLp B r (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
    MemLp B 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖B z‖ ≤ C) ∧
    MemLp K r (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := by
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let _ : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)))
  let B : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ := fun z => φ (z.1,z.2.val)
  let K : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n := fun z => PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => φ (x,z.2.val)) z.1
  have hmap : Continuous (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => (z.1,z.2.val)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hBm : Measurable B := (hφ.continuous.comp hmap).measurable
  obtain ⟨C,hC⟩ := hφ.continuous.norm.bddAbove_range_of_hasCompactSupport hcφ.norm
  have hBb : ∀ z, ‖B z‖ ≤ max C 0 := fun z => (hC ⟨(z.1,z.2.val),rfl⟩).trans (le_max_left _ _)
  have hBp : MemLp B r (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) :=
    MemLp.of_bound hBm.aestronglyMeasurable (max C 0) (Filter.Eventually.of_forall hBb)
  have hB2 : MemLp B 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) :=
    MemLp.of_bound hBm.aestronglyMeasurable (max C 0) (Filter.Eventually.of_forall hBb)
  let g : Fin n → PParabolic.Space n × ℝ → ℝ := fun i z => fderiv ℝ φ z (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hgc (i : Fin n) : Continuous (g i) := (hφ1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgcompact (i : Fin n) : HasCompactSupport (g i) := hcφ.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  have hgb (i : Fin n) : ∃ c : ℝ, 0 ≤ c ∧ ∀ z, ‖g i z‖ ≤ c := by
    obtain ⟨c,hc⟩ := (hgc i).norm.bddAbove_range_of_hasCompactSupport (hgcompact i).norm
    exact ⟨max c 0,le_max_right _ _,fun z => (hc ⟨z,rfl⟩).trans (le_max_left _ _)⟩
  choose c hc hcg using hgb
  let S := ∑ i : Fin n, c i
  have hS : 0 ≤ S := Finset.sum_nonneg (fun i _ => hc i)
  have hnorm (z : PParabolic.Space n × ℝ) : ‖fun i => g i z‖ ≤ S := by
    apply (pi_norm_le_iff_of_nonneg hS).2
    intro i
    exact (hcg i z).trans (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i))
  let kg : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => PParabolic.HilbertVec.ofVecL n (fun i => g i z)
  have hkgc : Continuous kg := (PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_pi hgc)
  have hkg : ∀ z, ‖kg z‖ ≤ ‖PParabolic.HilbertVec.ofVecL n‖ * S := fun z =>
    ((PParabolic.HilbertVec.ofVecL n).le_opNorm (fun i => g i z)).trans
      (mul_le_mul_of_nonneg_left (hnorm z) (norm_nonneg _))
  have hKeq : K = kg ∘ (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => (z.1,z.2.val)) := by
    funext z
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_spatial_gradient_time_section φ hφ z.2.val z.1
  have hKm : Measurable K := by rw [hKeq]; exact (hkgc.comp hmap).measurable
  have hKb : ∀ z, ‖K z‖ ≤ ‖PParabolic.HilbertVec.ofVecL n‖ * S := by intro z; rw [hKeq]; exact hkg _
  have hK : MemLp K r (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) :=
    MemLp.of_bound hKm.aestronglyMeasurable _ (Filter.Eventually.of_forall hKb)
  exact ⟨hBm,hBp,hB2,⟨max C 0,le_max_right _ _,hBb⟩,hK⟩
end Wiener.Resolutivity.Dirichlet
end
