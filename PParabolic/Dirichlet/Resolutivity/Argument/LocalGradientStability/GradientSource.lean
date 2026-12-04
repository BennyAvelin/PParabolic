/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Source data for the gradient convergence estimate. -/
module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Dirichlet.BoxUnion.LocalGradientStability.LocalEnergy
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

public section
noncomputable section
open MeasureTheory Filter Topology Set Wiener Wiener.LocalEnergy.Weak Wiener.Resolutivity.Dirichlet

namespace Wiener.Resolutivity.Argument

private theorem dd51_memLp_of_bound_finite {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {p : ENNReal} {μ : Measure α}
    (hfinite : IsFiniteMeasure μ) {f : α → E}
    (hf : AEStronglyMeasurable f μ) (C : ℝ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : MemLp f p μ :=
  @MemLp.of_bound α E _ p μ inferInstance hfinite f hf C hbound

private theorem dd51_memLp_const_finite {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {p : ENNReal} {μ : Measure α}
    (hfinite : IsFiniteMeasure μ) (c : E) :
    MemLp (fun _ : α => c) p μ :=
  @MeasureTheory.memLp_const α E _ p μ inferInstance c hfinite

/-- Assuming `hu` gives weak solutions on `U` and `hbound` gives their uniform bound, the
selected gradients are coherent raw weak supersolutions with local energy bounds on the
fixed enclosing cylinder. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_fixed_source_gradient_family {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (M : ℝ) (hM : 0 ≤ M)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ j, PParabolic.IsWeakSolution p U (u j))
    (hbound : ∀ j, ∀ᵐ z ∂volume.restrict U, ‖u j z‖ ≤ M)
    {B : Set (PParabolic.Space n)} (hB : IsOpen B) (_hBb : Bornology.IsBounded B)
    {b T : ℝ} (hbt : b < T)
    (hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder B b T)))
    (hsubset : closure (PParabolic.spaceTimeCylinder B b T) ⊆ U) :
    ∃ G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      (∀ j, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (u j) (G j) ∧
        PParabolic.IsWeakSupersolutionWith p U (u j) (G j) ∧
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p B b T (u j) (G j)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ j,
        Integrable (fun z => ‖G j z‖ ^ p.val)
          (volume.restrict (closure (PParabolic.spaceTimeCylinder B b T))) ∧
        (∫ z in closure (PParabolic.spaceTimeCylinder B b T), ‖G j z‖ ^ p.val) ≤ C ∧
        Integrable (fun z => ‖PParabolic.Equation.pFlux p (G j z)‖ ^ (p.val / (p.val - 1)))
          (volume.restrict (closure (PParabolic.spaceTimeCylinder B b T))) ∧
        (∫ z in closure (PParabolic.spaceTimeCylinder B b T),
          ‖PParabolic.Equation.pFlux p (G j z)‖ ^ (p.val / (p.val - 1))) ≤ C := by
  obtain ⟨CDR, hCDR, hEnergy⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd51_local_energy p
  obtain ⟨G, hG, C, hC, hbounds, _hDR1⟩ :=
    hEnergy hn U hU M hM u hu hbound (closure (PParabolic.spaceTimeCylinder B b T)) hcompact
      hsubset
  have hfixed (j : ℕ) := (hG j).1.2 B hB b T hbt hcompact hsubset
  exact ⟨G, (fun j => ⟨(hG j).1, (hG j).2, hfixed j⟩), C, hC, hbounds⟩


/-- Bounded source solutions converging locally uniformly converge in both the
source Lᵖ and L² norms on a fixed compact set. The target is the actual given
limit function, with no continuity assumption on its representative. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Argument.dd51_values_local_convergence {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (M : ℝ) (_hM : 0 ≤ M)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ) (v : PParabolic.Space n × ℝ → ℝ)
    (hu : ∀ j, PParabolic.IsWeakSolution p U (u j))
    (hbound : ∀ j, ∀ᵐ z ∂volume.restrict U, ‖u j z‖ ≤ M)
    (huniform : ∀ K, IsCompact K → K ⊆ U →
      TendstoUniformlyOn u v atTop K)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    (∀ j, MemLp (u j) p.q (volume.restrict K) ∧
      MemLp (u j) 2 (volume.restrict K)) ∧
    MemLp v p.q (volume.restrict K) ∧
    MemLp v 2 (volume.restrict K) ∧
    Tendsto (fun j => eLpNorm (fun z => u j z - v z) p.q
      (volume.restrict K)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun z => u j z - v z) 2
      (volume.restrict K)) atTop (𝓝 0) := by
  let shifted : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => u j z + M
  let target : PParabolic.Space n × ℝ → ℝ := fun z => v z + M
  have hpoint (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      Tendsto (fun j => u j z) atTop (𝓝 (v z)) := by
    have hs : IsCompact ({z} : Set (PParabolic.Space n × ℝ)) := isCompact_singleton
    have hsu : ({z} : Set (PParabolic.Space n × ℝ)) ⊆ U := Set.singleton_subset_iff.mpr hz
    have hh := (Metric.tendstoUniformlyOn_iff.mp (huniform {z} hs hsu))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hh ε hε] with j hj
    have hj' : dist (u j z) (v z) < ε := by
      simpa only [dist_comm] using hj z (Set.mem_singleton z)
    exact hj' 
  have hlimU : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => u j z) atTop (𝓝 (v z)) := by
    apply (ae_restrict_iff' hU.measurableSet).2
    filter_upwards [] with z hz
    exact hpoint z hz
  have hshiftBound (j : ℕ) : ∀ᵐ z ∂volume.restrict U,
      0 ≤ shifted j z ∧ shifted j z ≤ 2 * M := by
    filter_upwards [hbound j] with z hz
    have habs : |u j z| ≤ M := by simpa only [Real.norm_eq_abs] using hz
    have ha := abs_le.mp habs
    constructor <;> dsimp [shifted] <;> linarith
  have hshiftAEM (j : ℕ) :
      AEStronglyMeasurable (shifted j) (volume.restrict U) := by
    exact (hu j).1.1.add aestronglyMeasurable_const
  have hshiftLim : ∀ᵐ z ∂volume.restrict U,
      Tendsto (fun j => shifted j z) atTop (𝓝 (target z)) := by
    filter_upwards [hlimU] with z hz
    simpa only [shifted, target] using hz.add_const M
  have hP := PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_values_tendsto_eLpNorm p U (2 * M) shifted target
    hshiftAEM hshiftBound hshiftLim K hK hKU
  let pTwo : PParabolic.Exponent := ⟨2, by norm_num⟩
  have hTwo := PParabolic.Regularity.Internal.LocalEnergy.Weak.bounded_values_tendsto_eLpNorm pTwo U (2 * M) shifted target
    hshiftAEM hshiftBound hshiftLim K hK hKU
  have hfinite : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have htargetP : MemLp target p.q (volume.restrict K) := hP.1
  have htargetTwo : MemLp target 2 (volume.restrict K) := by
    simpa [pTwo, PParabolic.Exponent.q] using hTwo.1
  have hconstP : MemLp (fun _ : PParabolic.Space n × ℝ => M) p.q
      (volume.restrict K) := Wiener.Resolutivity.Argument.dd51_memLp_const_finite hfinite M
  have hconstTwo : MemLp (fun _ : PParabolic.Space n × ℝ => M) 2
      (volume.restrict K) := Wiener.Resolutivity.Argument.dd51_memLp_const_finite hfinite M
  have hvP : MemLp v p.q (volume.restrict K) := by
    have hsub := htargetP.sub hconstP
    have heq : v =ᵐ[volume.restrict K] fun z => target z - M :=
      Filter.Eventually.of_forall fun z => by dsimp [target]; ring
    exact (memLp_congr_ae heq).2 hsub
  have hvTwo : MemLp v 2 (volume.restrict K) := by
    have hsub := htargetTwo.sub hconstTwo
    have heq : v =ᵐ[volume.restrict K] fun z => target z - M :=
      Filter.Eventually.of_forall fun z => by dsimp [target]; ring
    exact (memLp_congr_ae heq).2 hsub
  have huseq (j : ℕ) : (fun z => u j z - v z) =ᵐ[volume.restrict K]
      fun z => shifted j z - target z :=
    Filter.Eventually.of_forall fun z => by dsimp [shifted, target]; ring
  have hLp : Tendsto (fun j => eLpNorm (fun z => u j z - v z) p.q
      (volume.restrict K)) atTop (𝓝 0) := by
    have hEq : (fun j => eLpNorm (fun z => shifted j z - target z) p.q
        (volume.restrict K)) =ᶠ[atTop]
        (fun j => eLpNorm (fun z => u j z - v z) p.q
          (volume.restrict K)) := by
      filter_upwards [] with j
      exact eLpNorm_congr_ae (huseq j).symm
    exact Filter.Tendsto.congr' hEq hP.2
  have hTwoLimitRaw : Tendsto (fun j => eLpNorm (fun z => u j z - v z) 2
      (volume.restrict K)) atTop (𝓝 0) := by
    have htwo := hTwo.2
    have htwo' : Tendsto (fun j => eLpNorm (fun z => shifted j z - target z) 2
        (volume.restrict K)) atTop (𝓝 0) := by
      simpa [pTwo, PParabolic.Exponent.q] using htwo
    have hEq : (fun j => eLpNorm (fun z => shifted j z - target z) 2
        (volume.restrict K)) =ᶠ[atTop]
        (fun j => eLpNorm (fun z => u j z - v z) 2
          (volume.restrict K)) := by
      filter_upwards [] with j
      exact eLpNorm_congr_ae (huseq j).symm
    exact Filter.Tendsto.congr' hEq htwo' 
  have huLp (j : ℕ) : MemLp (u j) p.q (volume.restrict K) := by
    have hboundK : ∀ᵐ z ∂volume.restrict K, ‖u j z‖ ≤ M :=
      ae_mono (Measure.restrict_mono hKU le_rfl) (hbound j)
    exact Wiener.Resolutivity.Argument.dd51_memLp_of_bound_finite hfinite
      ((hu j).1.1.mono_measure (Measure.restrict_mono hKU le_rfl)) M hboundK
  have huTwo (j : ℕ) : MemLp (u j) 2 (volume.restrict K) := by
    have hboundK : ∀ᵐ z ∂volume.restrict K, ‖u j z‖ ≤ M :=
      ae_mono (Measure.restrict_mono hKU le_rfl) (hbound j)
    exact Wiener.Resolutivity.Argument.dd51_memLp_of_bound_finite hfinite
      ((hu j).1.1.mono_measure (Measure.restrict_mono hKU le_rfl)) M hboundK
  exact ⟨fun j => ⟨huLp j, huTwo j⟩, hvP, hvTwo, hLp, hTwoLimitRaw⟩

end Wiener.Resolutivity.Argument
