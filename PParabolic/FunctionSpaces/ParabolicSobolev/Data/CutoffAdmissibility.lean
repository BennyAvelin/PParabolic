/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- First estimate for homogeneous truncations. -/
module

public import PParabolic.FunctionSpaces.ParabolicSobolev.Data.Graphs
import Mathlib.MeasureTheory.Integral.Bochner.Set
namespace Wiener
end Wiener


@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Wiener

/-- Local finite-exponent integrability and restriction of the graph equation. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.homtrunc_A1 {n : ℕ} (p : PParabolic.Exponent)
    (z : PParabolic.FunctionSpaces.Internal.WholeSpaceHomogeneousGraph (n := n) p)
    (D : Set (PParabolic.Space n)) (hD : Bornology.IsBounded D) (_hDo : IsOpen D) :
    let q : PParabolic.Exponent := ⟨min p.val 2, by
      exact (lt_min_iff).2 ⟨p.one_lt, by norm_num⟩⟩
    MemLp (z.val.fst : PParabolic.Space n → ℝ) q.q (volume.restrict D) ∧
    MemLp (fun x => z.val.snd x) q.q (volume.restrict D) ∧
    PParabolic.FunctionSpaces.HasWeakGradientOn D (z.val.fst : PParabolic.Space n → ℝ) (fun x i => z.val.snd x i) := by
  let q : PParabolic.Exponent := ⟨min p.val 2, by
    exact (lt_min_iff).2 ⟨p.one_lt, by norm_num⟩⟩
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  have hq2 : q.q ≤ (2 : ℝ≥0∞) := by
    change ENNReal.ofReal (min p.val 2) ≤ (2 : ℝ≥0∞)
    exact ENNReal.ofReal_le_natCast.mpr (min_le_right p.val 2)
  have hqp : q.q ≤ p.q := by
    change ENNReal.ofReal (min p.val 2) ≤ ENNReal.ofReal p.val
    exact ENNReal.ofReal_le_ofReal (min_le_left p.val 2)
  have hu2 : MemLp (z.val.fst : PParabolic.Space n → ℝ) 2 volume := Lp.memLp z.val.fst
  have huD := hu2.restrict D
  have huq := huD.mono_exponent hq2
  have hGp : MemLp (fun x => z.val.snd x) p.q volume := Lp.memLp z.val.snd
  have hGD := hGp.restrict D
  have hGq := hGD.mono_exponent hqp
  refine ⟨huq, hGq, ?_⟩
  intro i φ hφ hc hs
  have hglobal := z.property i φ hφ hc (hs.trans (subset_univ D))
  let f : PParabolic.Space n → ℝ := fun x => z.val.fst x * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)
  let g : PParabolic.Space n → ℝ := fun x => z.val.snd x i * φ x
  have hfout : ∀ x ∈ (Set.univ : Set (PParabolic.Space n)) \ D, f x = 0 := by
    intro x hx
    have hder : x ∉ tsupport (fun y => (fderiv ℝ φ y) (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
      intro hmem
      exact hx.2 ((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)).trans hs hmem)
    simp only [f, image_eq_zero_of_notMem_tsupport hder, mul_zero]
  have hgout : ∀ x ∈ (Set.univ : Set (PParabolic.Space n)) \ D, g x = 0 := by
    intro x hx
    have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hx.2 (hs hmem))
    simp only [g, hφx, mul_zero]
  have hleft : ∫ x in D, f x ∂volume = ∫ x, f x ∂volume := by
    have h := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (μ := volume) (s := D) (t := Set.univ) MeasurableSet.univ
      (subset_univ D) hfout
    simpa only [setIntegral_univ] using h.symm
  have hright : ∫ x in D, g x ∂volume = ∫ x, g x ∂volume := by
    have h := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (μ := volume) (s := D) (t := Set.univ) MeasurableSet.univ
      (subset_univ D) hgout
    simpa only [setIntegral_univ] using h.symm
  change ∫ x in D, f x ∂volume = -∫ x in D, g x ∂volume
  rw [hleft, hright]
  simpa only [f, g, setIntegral_univ] using hglobal

end Wiener
