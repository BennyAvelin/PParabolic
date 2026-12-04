/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.TestFunctions.TestCarrier
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.CompactlySupported
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
namespace Wiener
end Wiener
namespace Wiener.PotentialTheory
end Wiener.PotentialTheory


/-! Topology, Borel transport and compact integral bounds on arbitrary open spacetime sets. -/

public section

open Set Function Filter MeasureTheory
open scoped Topology CompactlySupported BoundedContinuousFunction

namespace Wiener.PotentialTheory

variable {n : ℕ} {U : Set (PParabolic.Space n × ℝ)}

/-- All topological and Borel hypotheses used for RMK, including on the empty subtype. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.open_subtype_topology (hU : IsOpen U) :
    T2Space U ∧ LocallyCompactSpace U ∧ BorelSpace U ∧
      Measurable (Subtype.val : U → PParabolic.Space n × ℝ) :=
  ⟨inferInstance, hU.locallyCompactSpace, inferInstance, measurable_subtype_coe⟩

/-- The subtype Borel sigma algebra consists exactly of inverse images of ambient Borel sets. -/
private theorem measurableSet_subtype_iff (S : Set U) :
    MeasurableSet S ↔ ∃ B : Set (PParabolic.Space n × ℝ), MeasurableSet B ∧ Subtype.val ⁻¹' B = S :=
  MeasurableSpace.measurableSet_comap

private theorem compact_subtype_image {K : Set U} (hK : IsCompact K) :
    IsCompact (Subtype.val '' K : Set (PParabolic.Space n × ℝ)) ∧ Subtype.val '' K ⊆ U :=
  ⟨hK.image continuous_subtype_val, Subtype.coe_image_subset U K⟩

/-- Every compact subset has finite mass under any locally finite measure. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.compact_measure_lt_top (μ : Measure U) [IsLocallyFiniteMeasure μ]
    {K : Set U} (hK : IsCompact K) : μ K < ⊤ := hK.measure_lt_top

/-- Continuous real functions supported in a fixed compact subset are measurable and integrable. -/
private theorem continuous_integrable_of_tsupport_subset (μ : Measure U) [IsLocallyFiniteMeasure μ]
    {g : U → ℝ} (hg : Continuous g) {K : Set U} (hK : IsCompact K)
    (hgK : tsupport g ⊆ K) : Measurable g ∧ Integrable g μ :=
  ⟨hg.measurable,
    hg.integrable_of_hasCompactSupport (hK.of_isClosed_subset isClosed_closure hgK)⟩

/-- The precise compact mass bound, independent of the total mass of U. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.abs_integral_le_compact_mass (μ : Measure U) [IsLocallyFiniteMeasure μ]
    {K : Set U} (hK : IsCompact K) (f : C_c(U, ℝ)) (hfK : tsupport f ⊆ K) :
    |∫ z : U, f z ∂μ| ≤ μ.real K * ‖f.toBoundedContinuousFunction‖ := by
  rw [← Real.norm_eq_abs,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      (fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hfK h)))]
  rw [mul_comm]
  exact norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
    (fun x _ ↦ f.toBoundedContinuousFunction.norm_coe_le_norm x)

/-- Uniform convergence on one compact support passes through integration for every locally
finite measure; no finiteness of μ(U) is assumed. -/
theorem _root_.PParabolic.Analysis.Internal.PotentialTheory.tendsto_integral_of_common_support (μ : Measure U) [IsLocallyFiniteMeasure μ]
    {K : Set U} (hK : IsCompact K) (f : C_c(U, ℝ)) (hfK : tsupport f ⊆ K)
    (g : ℕ → C_c(U, ℝ)) (hgK : ∀ j, tsupport (g j) ⊆ K)
    (hg : Tendsto (fun j ↦ ‖(g j - f).toBoundedContinuousFunction‖) atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ z : U, g j z ∂μ) atTop (𝓝 (∫ z : U, f z ∂μ)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ dist_nonneg)
    (g := fun j ↦ μ.real K * ‖(g j - f).toBoundedContinuousFunction‖) ?_ ?_
  · intro j
    rw [Real.dist_eq, ← integral_sub (g j).integrable f.integrable]
    exact PParabolic.Analysis.Internal.PotentialTheory.abs_integral_le_compact_mass μ hK (g j - f)
      ((tsupport_sub _ _).trans (union_subset (hgK j) hfK))
  · simpa only [mul_zero] using (tendsto_const_nhds (x := μ.real K)).mul hg

end Wiener.PotentialTheory
