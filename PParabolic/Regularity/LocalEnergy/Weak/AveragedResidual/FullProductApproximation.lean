/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.OriginalFixedWidthResidual
import PParabolic.Regularity.LocalEnergy.Weak.AveragedResidual.MixedResidual
import PParabolic.Analysis.SmoothApproximation.MixedSupport
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Transfer the shifted-cylinder approximation output to the full product
measure used by the original fixed-width residual. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Weak.Testing
open LocalEnergy.Weak

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.bounded_smooth_zeroTrace_approximation_full_product
    {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (hDb : Bornology.IsBounded D) {b' T a' c' : ℝ}
    (hb'a : b' < a') (hc'T : c' < T)
    {f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hf : AEStronglyMeasurable f ((volume.restrict D).prod volume))
    {M : ℝ} (hfbound : ∀ y, |f y| ≤ M)
    (hG : MemLp G p.q ((volume.restrict D).prod volume))
    (hfzero : ∀ y, y ∉ (Set.univ ×ˢ Ioo b' T) → f y = 0)
    (hGzero : ∀ i y, y ∉ (Set.univ ×ˢ Ioo b' T) → G y i = 0)
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ HasCompactSupport (v j) ∧
      tsupport (v j) ⊆ D ×ˢ Icc a' c')
    (hvbound : ∀ j y, 0 ≤ v j y ∧ |v j y| ≤ M)
    (hvt : Tendsto (fun j => eLpNorm (fun y => v j y-f y) p.q
      (volume.restrict (D ×ˢ Ioo b' T))) atTop (𝓝 0))
    (hvg : ∀ i : Fin n, Tendsto (fun j => eLpNorm
      (fun y => fderiv ℝ (v j) y (PParabolic.FunctionSpaces.Internal.basisVec i,0)-G y i) p.q
      (volume.restrict (D ×ˢ Ioo b' T))) atTop (𝓝 0)) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    MemLp f p.q μ ∧ MemLp f p.dual.q μ ∧ MemLp G p.q μ ∧
      (∀ j, MemLp (v j) p.q μ ∧ MemLp (v j) p.dual.q μ ∧
        MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j)) p.q μ) ∧
      Tendsto (fun j => eLpNorm (fun y => v j y-f y) p.q μ) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun y => v j y-f y) p.dual.q μ) atTop (𝓝 0) ∧
      (∀ i : Fin n, Tendsto (fun j => eLpNorm
        (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) y i-G y i) p.q μ) atTop (𝓝 0)) := by
  dsimp only
  let μ : Measure (PParabolic.Space n × ℝ) := (volume.restrict D).prod volume
  let C : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo b' T
  let S : Set (PParabolic.Space n × ℝ) := Set.univ ×ˢ Ioo b' T
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioo
  have hmeasure : volume.restrict C = μ.restrict S := by
    dsimp only [C,S,μ]
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,← Measure.prod_restrict,
      Measure.restrict_univ]
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b' T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hCfinite : IsFiniteMeasure (volume.restrict C) := by
    change IsFiniteMeasure (volume.restrict (D ×ˢ Ioo b' T))
    rw [Measure.volume_eq_prod,← Measure.prod_restrict]
    infer_instance
  let : IsFiniteMeasure (volume.restrict C) := hCfinite
  have hleC : volume.restrict C ≤ μ := by
    rw [hmeasure]
    exact Measure.restrict_le_self
  have hleμvol : μ ≤ volume := by
    dsimp only [μ]
    rw [Measure.volume_eq_prod]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hfv (j : ℕ) : MemLp (v j) p.q volume :=
    (hv j).1.continuous.memLp_of_hasCompactSupport (hv j).2.1
  have hfd (j : ℕ) : MemLp (v j) p.dual.q volume :=
    (hv j).1.continuous.memLp_of_hasCompactSupport (hv j).2.1
  have hvmem (j : ℕ) : MemLp (v j) p.q μ := (hfv j).mono_measure hleμvol
  have hvdual (j : ℕ) : MemLp (v j) p.dual.q μ := (hfd j).mono_measure hleμvol
  have hgradmem (j : ℕ) : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j)) p.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient (hv j).1 (hv j).2.1 p.q μ
  have hfcyl : MemLp f p.q (volume.restrict C) := by
    apply MemLp.of_bound (hf.mono_measure hleC) M
    filter_upwards [] with y
    rw [Real.norm_eq_abs]
    exact hfbound y
  have hfdualcyl : MemLp f p.dual.q (volume.restrict C) := by
    apply MemLp.of_bound (hf.mono_measure hleC) M
    filter_upwards [] with y
    rw [Real.norm_eq_abs]
    exact hfbound y
  have hfrest : MemLp f p.q (μ.restrict S) := by
    rw [← hmeasure]
    exact hfcyl
  have hfdualrest : MemLp f p.dual.q (μ.restrict S) := by
    rw [← hmeasure]
    exact hfdualcyl
  have hfind : S.indicator f =ᵐ[μ] f := by
    filter_upwards [] with y
    by_cases hs : y ∈ S
    · simp [hs]
    · simp [hs,hfzero y hs]
  have hffull : MemLp f p.q μ :=
    ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hfrest).ae_eq hfind
  have hfdualfull : MemLp f p.dual.q μ :=
    ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2 hfdualrest).ae_eq hfind
  have hGfull : MemLp G p.q μ := hG
  have hzeroV (j : ℕ) (y : PParabolic.Space n × ℝ) (hy : y ∉ S) : v j y = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have ht := (hv j).2.2 hs
    exact hy ⟨mem_univ _,⟨hb'a.trans_le ht.2.1,
      ht.2.2.trans_lt hc'T⟩⟩
  have hvalZero (j : ℕ) : ∀ᵐ y ∂μ, y ∉ S → (v j y-f y) = 0 := by
    filter_upwards [] with y hy
    rw [hzeroV j y hy,hfzero y hy,sub_self]
  have hgradZero (j : ℕ) (i : Fin n) : ∀ᵐ y ∂μ,
      y ∉ S → fderiv ℝ (v j) y (PParabolic.FunctionSpaces.Internal.basisVec i,0)-G y i = 0 := by
    filter_upwards [] with y hy
    have hnot : y ∉ tsupport (v j) := fun hs => hy ⟨mem_univ _,
      ⟨hb'a.trans_le ((hv j).2.2 hs).2.1,
        ((hv j).2.2 hs).2.2.trans_lt hc'T⟩⟩
    have hd : fderiv ℝ (v j) y = 0 := fderiv_of_notMem_tsupport ℝ hnot
    rw [hd,zero_apply,hGzero i y hy,sub_self]
  have hvalEq (j : ℕ) : eLpNorm (fun y => v j y-f y) p.q μ =
      eLpNorm (fun y => v j y-f y) p.q (volume.restrict C) := by
    have he := PParabolic.Analysis.Internal.eLpNorm_restrict_eq_of_ae_zero_off (μ := μ) (U := Set.univ)
      (V := S) hS (Set.subset_univ S) p.q (by simpa only [Measure.restrict_univ] using hvalZero j)
    simpa only [Measure.restrict_univ,hmeasure] using he
  have hdualEq (j : ℕ) : eLpNorm (fun y => v j y-f y) p.dual.q μ =
      eLpNorm (fun y => v j y-f y) p.dual.q (volume.restrict C) := by
    have he := PParabolic.Analysis.Internal.eLpNorm_restrict_eq_of_ae_zero_off (μ := μ) (U := Set.univ)
      (V := S) hS (Set.subset_univ S) p.dual.q
      (by simpa only [Measure.restrict_univ] using hvalZero j)
    simpa only [Measure.restrict_univ,hmeasure] using he
  have hgradEq (j : ℕ) (i : Fin n) : eLpNorm
      (fun y => fderiv ℝ (v j) y (PParabolic.FunctionSpaces.Internal.basisVec i,0)-G y i) p.q μ =
      eLpNorm (fun y => fderiv ℝ (v j) y (PParabolic.FunctionSpaces.Internal.basisVec i,0)-G y i) p.q
        (volume.restrict C) := by
    have he := PParabolic.Analysis.Internal.eLpNorm_restrict_eq_of_ae_zero_off (μ := μ) (U := Set.univ)
      (V := S) hS (Set.subset_univ S) p.q (by
        simpa only [Measure.restrict_univ] using hgradZero j i)
    simpa only [Measure.restrict_univ,hmeasure] using he
  have hvalFull : Tendsto (fun j => eLpNorm (fun y => v j y-f y) p.q μ)
      atTop (𝓝 0) := by
    have he : (fun j => eLpNorm (fun y => v j y-f y) p.q μ) =
        fun j => eLpNorm (fun y => v j y-f y) p.q (volume.restrict C) :=
      funext hvalEq
    rw [he]
    exact hvt
  have hvdualCyl (j : ℕ) : MemLp (v j) p.q (volume.restrict C) :=
    (hvmem j).mono_measure hleC
  have hfboundCyl : ∀ᵐ y ∂volume.restrict C, |f y| ≤ M :=
    Eventually.of_forall hfbound
  have hvboundCyl (j : ℕ) : ∀ᵐ y ∂volume.restrict C, |v j y| ≤ M :=
    Eventually.of_forall fun y => (hvbound j y).2
  have hdualCyl := PParabolic.Regularity.Internal.LocalEnergy.Weak.Testing.tendsto_eLpNorm_capped_sub_dual p hfcyl hvdualCyl
    hfboundCyl hvboundCyl hvt
  have hdualFull : Tendsto (fun j => eLpNorm (fun y => v j y-f y) p.dual.q μ)
      atTop (𝓝 0) := by
    have he : (fun j => eLpNorm (fun y => v j y-f y) p.dual.q μ) =
        fun j => eLpNorm (fun y => v j y-f y) p.dual.q (volume.restrict C) :=
      funext hdualEq
    rw [he]
    exact hdualCyl
  have hgradFull (i : Fin n) : Tendsto (fun j => eLpNorm
      (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) y i-G y i) p.q μ) atTop (𝓝 0) := by
    have he : (fun j => eLpNorm
        (fun y => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (v j) y i-G y i) p.q μ) =
        fun j => eLpNorm
          (fun y => fderiv ℝ (v j) y (PParabolic.FunctionSpaces.Internal.basisVec i,0)-G y i) p.q
            (volume.restrict C) := by
      funext j
      apply hgradEq
    rw [he]
    exact hvg i
  refine ⟨hffull,hfdualfull,hGfull,?_,hvalFull,hdualFull,hgradFull⟩
  intro j
  refine ⟨hvmem j,hvdual j,hgradmem j⟩

end Wiener.LocalEnergy.Weak.Testing
end
