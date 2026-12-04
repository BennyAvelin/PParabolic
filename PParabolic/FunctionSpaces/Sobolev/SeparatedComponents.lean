/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness

import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
import PParabolic.Analysis.SmoothCompactCutoff
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.NormNum

/-! Restriction and component tests for Sobolev functions on separated spatial sets. -/

public section
noncomputable section
section
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff
namespace PParabolic.FunctionSpaces.Internal
/-- Every zero-trace test on a
finite union of bounded open components restricts to one component with the
same value and physical gradient. The component approximants are the ambient
approximants multiplied by a cutoff that removes the other components. -/
private theorem component_w10p_restriction {n m : ℕ} (p : PParabolic.Exponent)
    (C : Fin m → Set (PParabolic.Space n))
    (hopen : ∀ j, IsOpen (C j))
    (hbounded : ∀ j, Bornology.IsBounded (C j))
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (closure (C i)) (closure (C j)))
    (w : PParabolic.FunctionSpaces.W10pFunction (⋃ j, C j) p.q) :
    ∀ j : Fin m, ∃ v : PParabolic.FunctionSpaces.W10pFunction (C j) p.q,
      v.toW1pFunction.toFun = w.toW1pFunction.toFun ∧
      v.toW1pFunction.grad = w.toW1pFunction.grad := by
  intro j
  let K : Set (PParabolic.Space n) := closure (C j)
  have hK : IsCompact K := (hbounded j).isCompact_closure
  let Kother : Set (PParabolic.Space n) :=
    ⋃ i : Fin m, if i = j then (∅ : Set (PParabolic.Space n)) else closure (C i)
  have hKotherClosed : IsClosed Kother := by
    dsimp [Kother]
    apply isClosed_iUnion_of_finite
    intro i
    split_ifs with hij
    · exact isClosed_empty
    · exact isClosed_closure
  have hKsubset : K ⊆ Kotherᶜ := by
    intro x hx hxother
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxother
    by_cases hij : i = j
    · simp [hij] at hi
    · have hnot : x ∉ closure (C i) :=
        (Set.disjoint_left.mp (hdisjoint j i (Ne.symm hij))) hx
      exact hnot (by simpa [hij] using hi)
  obtain ⟨χ, hχ, hχc, hχsupport, _, hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK
      hKotherClosed.isOpen_compl hKsubset
  have hχoneOn (x : PParabolic.Space n) (hx : x ∈ C j) : χ x = 1 :=
    subset_of_mem_nhdsSet hχone (subset_closure hx)
  have hχderiv (x : PParabolic.Space n) (hx : x ∈ C j) : fderiv ℝ χ x = 0 := by
    have he : χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
      eventually_nhdsSet_iff_forall.1 hχone x (subset_closure hx)
    exact he.fderiv_eq.trans (fderiv_const_apply _)
  have hCsubset : C j ⊆ ⋃ i, C i := Set.subset_iUnion C j
  let hbase : PParabolic.FunctionSpaces.W1pFunction (C j) p.q := {
    toFun := w.toW1pFunction.toFun
    grad := w.toW1pFunction.grad
    memLp := w.toW1pFunction.memLp.mono_measure
      (Measure.restrict_mono hCsubset le_rfl)
    gradMemLp := fun i => (w.toW1pFunction.gradMemLp i).mono_measure
      (Measure.restrict_mono hCsubset le_rfl)
    hasWeakGradient :=
      PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono hCsubset
        w.toW1pFunction.hasWeakGradient
  }
  have hproductGrad (k : ℕ) (x : PParabolic.Space n) (hx : x ∈ C j)
      (i : Fin n) :
      fderiv ℝ (fun y => χ y * w.approx k y) x
          (PParabolic.FunctionSpaces.Internal.basisVec i) =
        fderiv ℝ (w.approx k) x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    change fderiv ℝ (χ * w.approx k) x
        (PParabolic.FunctionSpaces.Internal.basisVec i) = _
    rw [fderiv_mul ((hχ.differentiable (by norm_num)).differentiableAt)
      ((w.approx_smooth k).differentiable (by norm_num)).differentiableAt]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [hχderiv x hx, hχoneOn x hx]
    simp
  have hproductSupport (k : ℕ) :
      tsupport (fun x => χ x * w.approx k x) ⊆ C j := by
    intro x hx
    have hxχ : x ∈ tsupport χ := tsupport_mul_subset_left hx
    have hxw : x ∈ tsupport (w.approx k) := tsupport_mul_subset_right hx
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (w.approx_support_subset k hxw)
    by_cases hij : i = j
    · simpa [hij] using hxi
    · have hxother : x ∈ Kother := by
        apply Set.mem_iUnion.mpr
        refine ⟨i, ?_⟩
        simp [hij, subset_closure hxi]
      exact False.elim ((hχsupport hxχ) hxother)
  let v : PParabolic.FunctionSpaces.W10pFunction (C j) p.q := {
    toW1pFunction := hbase
    approx := fun k x => χ x * w.approx k x
    approx_smooth := fun k => hχ.mul (w.approx_smooth k)
    approx_hasCompactSupport := fun k => hχc.mul_right
    approx_support_subset := hproductSupport
    tendsto_approx := by
      have hbound (k : ℕ) :
          MeasureTheory.eLpNorm
              (fun x => χ x * w.approx k x - hbase.toFun x)
              p.q (volume.restrict (C j)) ≤
            MeasureTheory.eLpNorm
              (fun x => w.approx k x - w.toW1pFunction.toFun x)
              p.q (volume.restrict (⋃ i, C i)) := by
        calc
          _ = MeasureTheory.eLpNorm
              (fun x => w.approx k x - w.toW1pFunction.toFun x)
              p.q (volume.restrict (C j)) := by
            apply eLpNorm_congr_ae
            filter_upwards [ae_restrict_mem (hopen j).measurableSet] with x hx
            dsimp [hbase]
            rw [hχoneOn x hx, one_mul]
          _ ≤ _ := eLpNorm_mono_measure _ (Measure.restrict_mono hCsubset le_rfl)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        w.tendsto_approx
      · intro k
        exact bot_le
      · exact hbound
    tendsto_approx_grad := by
      intro i
      have hbound (k : ℕ) :
          MeasureTheory.eLpNorm
              (fun x => fderiv ℝ (fun y => χ y * w.approx k y) x
                (PParabolic.FunctionSpaces.Internal.basisVec i) -
                  hbase.grad x i)
              p.q (volume.restrict (C j)) ≤
            MeasureTheory.eLpNorm
              (fun x => fderiv ℝ (w.approx k) x
                (PParabolic.FunctionSpaces.Internal.basisVec i) -
                  w.toW1pFunction.grad x i)
              p.q (volume.restrict (⋃ j, C j)) := by
        calc
          _ = MeasureTheory.eLpNorm
              (fun x => fderiv ℝ (w.approx k) x
                (PParabolic.FunctionSpaces.Internal.basisVec i) -
                  w.toW1pFunction.grad x i)
              p.q (volume.restrict (C j)) := by
            apply eLpNorm_congr_ae
            filter_upwards [ae_restrict_mem (hopen j).measurableSet] with x hx
            dsimp [hbase]
            rw [hproductGrad k x hx i]
          _ ≤ _ := eLpNorm_mono_measure _ (Measure.restrict_mono hCsubset le_rfl)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (w.tendsto_approx_grad i)
      · intro k
        exact bot_le
      · exact hbound
  }
  refine ⟨v, ?_, ?_⟩
  · change hbase.toFun = w.toFun
    dsimp [hbase]
  · change hbase.grad = w.toW1pFunction.grad
    dsimp [hbase]

end PParabolic.FunctionSpaces.Internal
end

section
open MeasureTheory Filter Set
open scoped ENNReal Topology ContDiff
namespace PParabolic.FunctionSpaces.Internal
/-- Restrict a zero-trace test on a finite union of bounded open components
with pairwise disjoint closures to every component, preserving its value and
gradient. This produces one family of component tests. -/
theorem exists_w10p_restrict_separated_components {n m : ℕ} (p : PParabolic.Exponent)
    (C : Fin m → Set (PParabolic.Space n))
    (hopen : ∀ j, IsOpen (C j))
    (hbounded : ∀ j, Bornology.IsBounded (C j))
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (closure (C i)) (closure (C j)))
    (w : PParabolic.FunctionSpaces.W10pFunction (⋃ j, C j) p.q) :
    ∃ ws : ∀ j, PParabolic.FunctionSpaces.W10pFunction (C j) p.q,
      ∀ j, (ws j).toW1pFunction.toFun = w.toW1pFunction.toFun ∧
        (ws j).toW1pFunction.grad = w.toW1pFunction.grad := by
  classical
  choose ws hws using
    PParabolic.FunctionSpaces.Internal.component_w10p_restriction p C hopen hbounded hdisjoint w
  exact ⟨ws, hws⟩

end PParabolic.FunctionSpaces.Internal
end
end
