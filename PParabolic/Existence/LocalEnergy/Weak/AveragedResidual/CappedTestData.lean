/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.LocalEnergy.Weak.AveragedResidual.CappedTests
import Mathlib.Tactic
public import PParabolic.Equation.Analysis.SmoothApproximation.FiniteSelectionRealization
public import PParabolic.Equation.Weak.ResidualSource
public import PParabolic.Analysis.SmoothApproximation.BoundedSpaceTimeL1
public import PParabolic.Equation.Weak.TruncatedEnergyOpen
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty


/-! Spatial and support data for the source interior-cutoff test.
The physical joint representatives are kept explicit, so no raw nested
Lp representative is silently asserted to be jointly measurable. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Evolution.Penalty

/-- An actual interior time cutoff, with a common compact support interval
strictly inside the original open interval. -/
private theorem exists_interior_majorant_time_cutoff (b a c T : ℝ)
    (hba : b < a) (hac : a < c) (hcT : c < T) :
    ∃ (a' c' : ℝ) (η : ℝ → ℝ), b < a' ∧ a' < c' ∧ c' < T ∧
      ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ Icc a' c' ∧
      (∀ t, 0 ≤ η t ∧ η t ≤ 1) ∧ (∀ t ∈ Icc a c, η t = 1) := by
  let a' : ℝ := (b+a)/2
  let c' : ℝ := (c+T)/2
  have hba' : b < a' := by dsimp only [a']; linarith only [hba]
  have ha'a : a' < a := by dsimp only [a']; linarith only [hba]
  have hcc' : c < c' := by dsimp only [c']; linarith only [hcT]
  have hc'T : c' < T := by dsimp only [c']; linarith only [hcT]
  have hsub : Icc a c ⊆ Ioo a' c' :=
    fun _ ht => ⟨ha'a.trans_le ht.1,ht.2.trans_lt hcc'⟩
  obtain ⟨η,hη,hcη,hsη,hη01,hη1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff isCompact_Icc isOpen_Ioo hsub
  exact ⟨a',c',η,hba',ha'a.trans (hac.trans hcc'),hc'T,hη,hcη,
    hsη.trans Ioo_subset_Icc_self,hη01,fun t ht => subset_of_mem_nhdsSet hη1 ht⟩

theorem _root_.PParabolic.Existence.Internal.Evolution.Penalty.capped_backward_test_spatial_data
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} (b T a c : ℝ)
    (hba : b < a) (hac : a < c) (hcT : c < T)
    (w : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (W : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hW : AEStronglyMeasurable W (volume.restrict (D ×ˢ Ioo b T)))
    (hH : MemLp H p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hsec : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => W (x,t)) ∧
      ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => H (x,t)))
    (η : ℝ → ℝ) (hη : Continuous η) (hη01 : ∀ t, 0 ≤ η t ∧ η t ≤ 1)
    (hsη : tsupport η ⊆ Icc a c) (k : ℝ) (hk : 0 ≤ k) :
    let f := fun z : PParabolic.Space n × ℝ => η z.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W z)
    let g := fun z : PParabolic.Space n × ℝ => η z.2 •
      (if 0 < W z ∧ W z ≤ k then H z else 0)
    MemLp f p.q (volume.restrict (D ×ˢ Ioo b T)) ∧
    MemLp g p.q (volume.restrict (D ×ˢ Ioo b T)) ∧
    (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), 0 ≤ f z ∧ |f z| ≤ k) ∧
    (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => f (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u.toFun ∧
      (fun x => g (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => PParabolic.HilbertVec.ofVec (u.grad x)) ∧
    (∃ a' c' : ℝ, b < a' ∧ a' < c' ∧ c' < T ∧
      ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), z.2 ∉ Icc a' c' → f z = 0) := by
  dsimp only
  let μ : Measure (PParabolic.Space n × ℝ) := volume.restrict (D ×ˢ Ioo b T)
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure (volume.restrict (D ×ˢ Ioo b T))
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    infer_instance
  have hηm : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => η z.2) μ :=
    (hη.comp continuous_snd).aestronglyMeasurable
  have hcapm := (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz k).continuous.comp_aestronglyMeasurable hW
  have hbound (z : PParabolic.Space n × ℝ) :
      0 ≤ η z.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W z) ∧
        η z.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W z) ≤ k := by
    have hc0 : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W z) := le_min hk (le_max_right _ _)
    exact ⟨mul_nonneg (hη01 z.2).1 hc0,
      (mul_le_mul_of_nonneg_right (hη01 z.2).2 hc0).trans
        (by simpa only [one_mul, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart] using (min_le_left k (max (W z) 0)))⟩
  have hf : MemLp (fun z : PParabolic.Space n × ℝ => η z.2*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart k (W z)) p.q μ := by
    apply MemLp.of_bound (hηm.mul hcapm) k
    exact Eventually.of_forall fun z => by
      rw [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (hbound z).1]
      exact (hbound z).2
  have hmaskm : AEStronglyMeasurable
      (fun z : PParabolic.Space n × ℝ => if 0 < W z ∧ W z ≤ k then H z else 0) μ := by
    have hm := hH.aestronglyMeasurable.indicator₀ (hW.aemeasurable.nullMeasurableSet_preimage
      (measurableSet_Ioc (a := 0) (b := k)))
    have he : ((W ⁻¹' Ioc 0 k).indicator H) =
        (fun z => if 0 < W z ∧ W z ≤ k then H z else 0) := by
      funext z
      by_cases hz : 0 < W z ∧ W z ≤ k
      · rw [Set.indicator_of_mem (s := W ⁻¹' Ioc 0 k) (a := z) hz,if_pos hz]
      · rw [Set.indicator_of_notMem (s := W ⁻¹' Ioc 0 k) (a := z) hz,if_neg hz]
    rwa [he] at hm
  have hg : MemLp (fun z : PParabolic.Space n × ℝ => η z.2 •
      (if 0 < W z ∧ W z ≤ k then H z else 0)) p.q μ := by
    have hgm : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => η z.2 •
        (if 0 < W z ∧ W z ≤ k then H z else 0)) μ := hηm.smul hmaskm
    apply MemLp.of_le hH hgm
    filter_upwards [] with z
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hη01 z.2).1]
    split_ifs
    · exact (mul_le_mul_of_nonneg_right (hη01 z.2).2 (norm_nonneg _)).trans_eq (one_mul _)
    · simp only [norm_zero,mul_zero,norm_nonneg]
  refine ⟨hf,hg,Eventually.of_forall (fun z => ⟨(hbound z).1,?bar⟩),?slices,?support⟩
  case bar => exact (abs_of_nonneg (hbound z).1).trans_le (hbound z).2
  case slices =>
    filter_upwards [hsec] with t ht
    obtain ⟨u,huv,hug,_hbnd⟩ := PParabolic.Existence.Internal.exists_w10p_timeCoefficient_cap (w t) k (η t)
      hk (hη01 t).1 (hη01 t).2
    refine ⟨u,?_,?_⟩
    · filter_upwards [ht.1,huv] with x hx hy
      rw [← hx]
      exact hy
    · filter_upwards [ht.1,ht.2,hug] with x hx hy hz
      rw [← hx,← hy]
      exact hz
  case support =>
    refine ⟨a,c,hba,hac,hcT,Eventually.of_forall ?_⟩
    intro z hz
    have hηzero : η z.2 = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hz (hsη ht))
    rw [hηzero,zero_mul]

end Wiener.Evolution.Penalty
