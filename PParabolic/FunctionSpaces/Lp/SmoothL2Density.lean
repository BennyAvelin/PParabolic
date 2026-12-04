/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
Portions adapted from CoarseGraining (https://github.com/scottnarmstrong/CoarseGraining)
by Scott Armstrong, Tuomo Kuusi et al., Apache-2.0; see licenses/CoarseGraining-APACHE-2.0.txt.
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.UniformIntegrable
namespace Wiener
end Wiener


/-! Smooth L² approximation with topological support inside the open domain.
The cutoff error is bounded by the L² tail outside a compact inner approximation. -/

public section

open MeasureTheory
open scoped Manifold ENNReal Topology

noncomputable section

namespace Wiener

/-- If a real scalar lies between zero and one, cutting a vector by that scalar
cannot increase the pointwise norm of the removed tail. -/
private theorem norm_sub_smul_le_norm_of_nonneg_of_le_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) (v : E) :
    ‖v - c • v‖ ≤ ‖v‖ := by
  have hnorm_factor : ‖(1 - c : ℝ)‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  calc
    ‖v - c • v‖ = ‖(1 - c) • v‖ := by
      congr 1
      simp [sub_smul]
    _ = ‖(1 - c : ℝ)‖ * ‖v‖ := norm_smul (1 - c) v
    _ ≤ 1 * ‖v‖ := by
      exact mul_le_mul_of_nonneg_right hnorm_factor (norm_nonneg v)
    _ = ‖v‖ := by simp

/-- Mathlib's global smooth compact-support density specialized to scalar
`L²` fields on a restricted Lebesgue domain. -/
private theorem dense_smoothCompact_valueLp {d : ℕ} {U : Set (PParabolic.Space d)} :
    Dense {f : PParabolic.FunctionSpaces.ValueLp U |
      ∃ g : PParabolic.Space d → ℝ,
      ∃ hgL2 : MemLp g 2 (PParabolic.FunctionSpaces.spatialMeasure U),
        f = hgL2.toLp g ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g} := by
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have hDenseAE :=
    MeasureTheory.Lp.dense_hasCompactSupport_contDiff
      (E := PParabolic.Space d) (F := ℝ) (μ := PParabolic.FunctionSpaces.spatialMeasure U)
      (p := (2 : ENNReal)) ENNReal.ofNat_ne_top
  refine hDenseAE.mono ?_
  intro f hf
  rcases hf with ⟨g, hfg, hg_compact, hg_cont⟩
  let hgL2 : MemLp g 2 (PParabolic.FunctionSpaces.spatialMeasure U) := (MeasureTheory.Lp.memLp f).ae_eq hfg
  refine ⟨g, hgL2, ?_, by simpa using hg_cont, hg_compact⟩
  calc
    f = (MeasureTheory.Lp.memLp f).toLp (fun x => f x) :=
      (MeasureTheory.Lp.toLp_coeFn f (MeasureTheory.Lp.memLp f)).symm
    _ = hgL2.toLp g :=
      MeasureTheory.MemLp.toLp_congr (MeasureTheory.Lp.memLp f) hgL2 hfg

/-- Localize a smooth scalar `L²` field to an open finite-measure set without
changing it much in `L²`.  This turns Mathlib's ambient compactly supported
smooth probes into probes whose topological support is contained in `U`. -/
private theorem exists_contDiff_valueLp_tsupport_subset_eLpNorm_sub_le
    {d : ℕ} {U : Set (PParabolic.Space d)} (hUopen : IsOpen U)
    (hUfinite : MeasureTheory.volume U ≠ ⊤)
    {g : PParabolic.Space d → ℝ} (hgL2 : MemLp g 2 (PParabolic.FunctionSpaces.spatialMeasure U))
    (hg_cont : ContDiff ℝ (⊤ : ℕ∞) g) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : PParabolic.Space d → ℝ,
      ∃ _hφL2 : MemLp φ 2 (PParabolic.FunctionSpaces.spatialMeasure U),
        MeasureTheory.eLpNorm (g - φ) 2 (PParabolic.FunctionSpaces.spatialMeasure U) ≤ ENNReal.ofReal ε ∧
        ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U := by
  obtain ⟨δ, hδpos, hδ⟩ :=
    hgL2.eLpNorm_indicator_le (p := (2 : ENNReal)) (by norm_num)
      ENNReal.ofNat_ne_top hε
  obtain ⟨K, hKU, hK_compact, hK_closed, hμK⟩ :=
    hUopen.measurableSet.exists_isCompact_isClosed_sdiff_lt (μ := MeasureTheory.volume)
      hUfinite ((ENNReal.ofReal_pos.mpr hδpos).ne')
  rcases exists_compact_closed_between hK_compact hUopen hKU with
    ⟨L, hL_compact, hL_closed, hKL, hLU⟩
  obtain ⟨η, hη_one, hη_zero, hη_range⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) (I := 𝓘(ℝ, PParabolic.Space d))
      hK_closed hKL
  let φ : PParabolic.Space d → ℝ := fun x => η x • g x
  have hη_cont : ContDiff ℝ (⊤ : ℕ∞) η := η.contMDiff.contDiff
  have hφ_cont : ContDiff ℝ (⊤ : ℕ∞) φ := by
    simpa [φ] using! hη_cont.smul hg_cont
  have hφ_support : Function.support φ ⊆ L := by
    intro x hx
    by_contra hxL
    have hz : η x = 0 := hη_zero x hxL
    exact hx (by simp [φ, hz])
  have hφ_compact : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact hL_compact hφ_support
  have hφ_tsupport : tsupport φ ⊆ U := by
    have hφ_tsupport_L : tsupport φ ⊆ L := by
      simpa [tsupport] using closure_minimal hφ_support hL_closed
    exact hφ_tsupport_L.trans hLU
  have hφL2 : MemLp φ 2 (PParabolic.FunctionSpaces.spatialMeasure U) :=
    (hφ_cont.continuous.memLp_of_hasCompactSupport hφ_compact).restrict U
  refine ⟨φ, hφL2, ?_, hφ_cont, hφ_compact, hφ_tsupport⟩
  have hμsmall : PParabolic.FunctionSpaces.spatialMeasure U (U \ K) ≤ ENNReal.ofReal δ := by
    unfold PParabolic.FunctionSpaces.spatialMeasure
    rw [MeasureTheory.Measure.restrict_apply (hUopen.measurableSet.diff hK_closed.measurableSet)]
    simpa [Set.inter_eq_self_of_subset_left (Set.sdiff_subset : U \ K ⊆ U)] using hμK.le
  have hindicator := hδ (U \ K) (hUopen.measurableSet.diff hK_closed.measurableSet) hμsmall
  calc
    MeasureTheory.eLpNorm (g - φ) 2 (PParabolic.FunctionSpaces.spatialMeasure U)
        ≤ MeasureTheory.eLpNorm ((U \ K).indicator g) 2 (PParabolic.FunctionSpaces.spatialMeasure U) := by
          refine MeasureTheory.eLpNorm_mono_ae ?_
          have hmem : ∀ᵐ x ∂ PParabolic.FunctionSpaces.spatialMeasure U, x ∈ U := by
            simpa [PParabolic.FunctionSpaces.spatialMeasure] using MeasureTheory.ae_restrict_mem hUopen.measurableSet
          filter_upwards [hmem] with x hxU
          by_cases hxK : x ∈ K
          · have hφx : φ x = g x := by
              have hηx : η x = 1 := hη_one.self_of_nhdsSet x hxK
              simp [φ, hηx]
            simp [hφx, hxK]
          · have hxDiff : x ∈ U \ K := ⟨hxU, hxK⟩
            rw [Set.indicator_of_mem hxDiff]
            have hη01 := hη_range x
            exact norm_sub_smul_le_norm_of_nonneg_of_le_one
              (η x) hη01.1 hη01.2 (g x)
    _ ≤ ENNReal.ofReal ε := hindicator

/-- Smooth compactly supported scalar probes with support contained in an open
finite-measure set are dense in `L²(U)`. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.dense_smoothCompactSupport_valueLp_tsupport_subset
    {d : ℕ} {U : Set (PParabolic.Space d)} (hUopen : IsOpen U)
    (hUfinite : MeasureTheory.volume U ≠ ⊤) :
    Dense {f : PParabolic.FunctionSpaces.ValueLp U |
      ∃ g : PParabolic.Space d → ℝ,
      ∃ hgL2 : MemLp g 2 (PParabolic.FunctionSpaces.spatialMeasure U),
        f = hgL2.toLp g ∧ ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
          tsupport g ⊆ U} := by
  have : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε hε => ?_
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨g, hg_compact, hg_cont, hg_err⟩ :=
    MeasureTheory.MemLp.exist_eLpNorm_sub_le
      (μ := PParabolic.FunctionSpaces.spatialMeasure U) (p := (2 : ENNReal))
      ENNReal.ofNat_ne_top (by norm_num : (1 : ENNReal) ≤ 2)
      (MeasureTheory.Lp.memLp f) hε2
  have hgL2 : MemLp g 2 (PParabolic.FunctionSpaces.spatialMeasure U) :=
    (hg_cont.continuous.memLp_of_hasCompactSupport hg_compact).restrict U
  obtain ⟨φ, hφL2, hφ_err, hφ_cont, hφ_compact, hφ_support⟩ :=
    Wiener.exists_contDiff_valueLp_tsupport_subset_eLpNorm_sub_le
      hUopen hUfinite hgL2 hg_cont hε2
  refine ⟨hφL2.toLp φ, ?_, ?_⟩
  · exact ⟨φ, hφL2, rfl, hφ_cont, hφ_compact, hφ_support⟩
  · have hnorm :
        MeasureTheory.eLpNorm (fun x => f x - hφL2.toLp φ x) 2 (PParabolic.FunctionSpaces.spatialMeasure U) ≤
          ENNReal.ofReal ε := by
      calc
        MeasureTheory.eLpNorm (fun x => f x - hφL2.toLp φ x) 2 (PParabolic.FunctionSpaces.spatialMeasure U)
            = MeasureTheory.eLpNorm ((fun x => f x) - φ) 2 (PParabolic.FunctionSpaces.spatialMeasure U) := by
              apply MeasureTheory.eLpNorm_congr_ae
              filter_upwards [hφL2.coeFn_toLp] with x hx
              simp [Pi.sub_apply, hx]
        _ = MeasureTheory.eLpNorm (((fun x => f x) - g) + (g - φ)) 2
              (PParabolic.FunctionSpaces.spatialMeasure U) := by
              congr 1
              funext x
              simp [Pi.sub_apply]
        _ ≤ MeasureTheory.eLpNorm ((fun x => f x) - g) 2 (PParabolic.FunctionSpaces.spatialMeasure U) +
              MeasureTheory.eLpNorm (g - φ) 2 (PParabolic.FunctionSpaces.spatialMeasure U) := by
              refine MeasureTheory.eLpNorm_add_le ?_ ?_ (by norm_num : (1 : ENNReal) ≤ 2)
              · exact (MeasureTheory.Lp.aestronglyMeasurable f).sub hgL2.aestronglyMeasurable
              · exact hgL2.aestronglyMeasurable.sub hφL2.aestronglyMeasurable
        _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hg_err hφ_err
        _ = ENNReal.ofReal ε := by
              rw [← ENNReal.ofReal_add hε2.le hε2.le, add_halves]
    rw [Metric.mem_closedBall, dist_comm, MeasureTheory.Lp.dist_def]
    exact ENNReal.toReal_le_of_le_ofReal
      (a := MeasureTheory.eLpNorm (fun x => f x - hφL2.toLp φ x) 2 (PParabolic.FunctionSpaces.spatialMeasure U))
      (b := ε) hε.le hnorm


end Wiener
end
