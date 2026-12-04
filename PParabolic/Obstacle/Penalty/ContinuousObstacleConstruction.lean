/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
Construction of continuous obstacles for the comparison argument.
-/
module
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
import PParabolic.Obstacle.Penalty.SmoothObstacle
import PParabolic.Equation.Weak.LocalSobolevCoherence
import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle
import PParabolic.Supersolutions.Properties
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.FunctionSpaces.Analysis.SmoothApproximation.ObstacleRange
import PParabolic.FunctionSpaces.TimeDependent.BochnerDirichlet
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.Obstacle.Penalty.SpatialTranslation
import PParabolic.Obstacle.Penalty.SmoothObstacleWeakLimit
import PParabolic.Obstacle.Penalty.LiteralPenaltyTransfer
import PParabolic.Existence.CauchyDirichlet.Uniqueness
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import Mathlib.Topology.TietzeExtension
public import PParabolic.Obstacle.Reduction.BoundedReduction
public import PParabolic.Analysis.Series.AdmissibleIncrementChoice
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
namespace Wiener.Comparison

open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology ENNReal ContDiff

private theorem energy_of_zero_trace_profile {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} {U : PParabolic.Space n × ℝ → ℝ}
    (hU : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) U)
    (w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD) (hw : MemLp w p.q (volume.restrict (Ioo b T)))
    (hshare : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => U (x,t)) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U G := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hUm : AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    rw [hμ]
    exact hU.1.1
  let z : ℝ → PParabolic.Sobolev p hD := fun t => PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD (w t)
  have hz : MemLp z p.q (volume.restrict (Ioo b T)) :=
    (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p hD).toContinuousLinearMap.comp_memLp' hw
  have hval : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => U (x,t) := by
    filter_upwards [hshare] with t ht
    exact ht
  exact (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy p hD hb b T U hUm).mp ⟨z,hz,hval⟩

private theorem energy_add_const {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} {U : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U G) (c : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (fun z => U z+c) G := by
  simpa only [Pi.zero_apply, add_zero] using
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_raw (hu := h) hD hb (PParabolic.Equation.Internal.Comparison.constant_energy p hb b T c))


private theorem least_energy_obstacle_stability {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (ψ₁ ψ₂ U₁ U₂ : PParabolic.Space n × ℝ → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hs₁ : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) U₁)
    (hs₂ : PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) U₂)
    (hE₁ : ∃ G, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U₁ G)
    (hE₂ : ∃ G, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U₂ G)
    (hc₁ : ContinuousOn U₁ (closure (PParabolic.spaceTimeCylinder D b T)))
    (hc₂ : ContinuousOn U₂ (closure (PParabolic.spaceTimeCylinder D b T)))
    (hb₁ : ∀ z ∈ PParabolic.spaceTimeCylinder D b T, 0 ≤ U₁ z ∧ ψ₁ z ≤ U₁ z)
    (hb₂ : ∀ z ∈ PParabolic.spaceTimeCylinder D b T, 0 ≤ U₂ z ∧ ψ₂ z ≤ U₂ z)
    (hψ : ∀ z ∈ PParabolic.spaceTimeCylinder D b T, |ψ₁ z-ψ₂ z| ≤ δ)
    (hl₁ : ∀ v : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v →
      (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), 0 ≤ v z ∧ ψ₁ z ≤ v z) →
      (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G) →
      ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), U₁ z ≤ v z)
    (hl₂ : ∀ v : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v →
      (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), 0 ≤ v z ∧ ψ₂ z ≤ v z) →
      (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G) →
      ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), U₂ z ≤ v z) :
    ∀ z ∈ closure (PParabolic.spaceTimeCylinder D b T), |U₁ z-U₂ z| ≤ δ := by
  let Q := PParabolic.spaceTimeCylinder D b T
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  obtain ⟨G₁,hG₁⟩ := hE₁
  obtain ⟨G₂,hG₂⟩ := hE₂
  have h12 : ∀ᵐ z ∂volume.restrict Q, U₁ z ≤ U₂ z+δ := by
    apply hl₁ (fun z => U₂ z+δ) (PParabolic.Dirichlet.Comparison.supersolution_add_const_on_cylinder hs₂ δ)
      _ ⟨G₂, energy_add_const p hD hb hG₂ δ⟩
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    have hdist := (abs_le.mp (hψ z hz)).2
    exact ⟨add_nonneg (hb₂ z hz).1 hδ, by linarith [(hb₂ z hz).2]⟩
  have h21 : ∀ᵐ z ∂volume.restrict Q, U₂ z ≤ U₁ z+δ := by
    apply hl₂ (fun z => U₁ z+δ) (PParabolic.Dirichlet.Comparison.supersolution_add_const_on_cylinder hs₁ δ)
      _ ⟨G₁, energy_add_const p hD hb hG₁ δ⟩
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    have hdist := (abs_le.mp (hψ z hz)).1
    exact ⟨add_nonneg (hb₁ z hz).1 hδ, by linarith [(hb₁ z hz).2]⟩
  have h12zero : (fun z => max (U₁ z-U₂ z-δ) 0) =ᵐ[volume.restrict Q]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [h12] with z hz
    exact max_eq_right (by linarith)
  have h21zero : (fun z => max (U₂ z-U₁ z-δ) 0) =ᵐ[volume.restrict Q]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [h21] with z hz
    exact max_eq_right (by linarith)
  have hc12 : ContinuousOn (fun z => max (U₁ z-U₂ z-δ) 0) Q := by
    have hp : ContinuousOn (fun z => (U₁ z-U₂ z-δ, (0 : ℝ))) (closure Q) :=
      ((hc₁.sub hc₂).sub (continuousOn_const :
        ContinuousOn (fun _ => δ) (closure Q))).prodMk continuousOn_const
    exact (continuous_max.comp_continuousOn hp).mono subset_closure
  have hc21 : ContinuousOn (fun z => max (U₂ z-U₁ z-δ) 0) Q := by
    have hp : ContinuousOn (fun z => (U₂ z-U₁ z-δ, (0 : ℝ))) (closure Q) :=
      ((hc₂.sub hc₁).sub (continuousOn_const :
        ContinuousOn (fun _ => δ) (closure Q))).prodMk continuousOn_const
    exact (continuous_max.comp_continuousOn hp).mono subset_closure
  have h12p := Measure.eqOn_open_of_ae_eq h12zero hQ hc12 continuousOn_const
  have h21p := Measure.eqOn_open_of_ae_eq h21zero hQ hc21 continuousOn_const
  have hbound : ∀ z ∈ Q, |U₁ z-U₂ z| ≤ δ := by
    intro z hz
    have h₁ := le_max_left (U₁ z-U₂ z-δ) 0
    have h₂ := le_max_left (U₂ z-U₁ z-δ) 0
    have he₁ : max (U₁ z-U₂ z-δ) 0 = 0 := h12p hz
    have he₂ : max (U₂ z-U₁ z-δ) 0 = 0 := h21p hz
    rw [he₁] at h₁
    rw [he₂] at h₂
    rw [abs_le]
    constructor <;> linarith
  intro z hz
  have : NeBot (𝓝[Q] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hlim : Tendsto (fun y => |U₁ y-U₂ y|) (𝓝[Q] z) (𝓝 |U₁ z-U₂ z|) :=
    (((hc₁.sub hc₂).abs) z hz).mono subset_closure
  exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall hbound)


private theorem least_energy_obstacle_uniform_limit {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbT : b < T)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (ψ₀ : PParabolic.Space n × ℝ → ℝ)
    (U : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψ : TendstoUniformly ψ ψ₀ atTop)
    (hs : ∀ j, PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) (U j))
    (hc : ∀ j, ContinuousOn (U j) (closure (PParabolic.spaceTimeCylinder D b T)))
    (hbU : ∀ j, ∀ z ∈ PParabolic.spaceTimeCylinder D b T, 0 ≤ U j z ∧ ψ j z ≤ U j z)
    (ht : ∀ j, ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      MemLp w p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => U j (x,t))
    (hl : ∀ j (v : PParabolic.Space n × ℝ → ℝ),
      PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v →
      (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), 0 ≤ v z ∧ ψ j z ≤ v z) →
      (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G) →
      ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), U j z ≤ v z) :
    ∃ V : PParabolic.Space n × ℝ → ℝ, Continuous V ∧
      TendstoUniformlyOn U V atTop (closure (PParabolic.spaceTimeCylinder D b T)) := by
  classical
  let Q := PParabolic.spaceTimeCylinder D b T
  let C := closure Q
  have hC : IsCompact C := by
    dsimp only [C, Q, PParabolic.spaceTimeCylinder]
    rw [closure_prod_eq, closure_Ioo (ne_of_lt hbT)]
    exact hb.isCompact_closure.prod isCompact_Icc
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  have hE (j : ℕ) : ∃ G, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T (U j) G := by
    obtain ⟨w,hw,hshare⟩ := ht j
    exact energy_of_zero_trace_profile p hD hb (hs j) w hw hshare
  have hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      ∀ z ∈ C, |U i z-U j z| < ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformly_iff.mp hψ) (ε/4) (by positivity))
    refine ⟨N, ?_⟩
    intro i hi j hj z hz
    have hdist : ∀ y ∈ Q, |ψ i y-ψ j y| ≤ ε/2 := by
      intro y _hy
      have hi' := hN i hi y
      have hj' := hN j hj y
      rw [Real.dist_eq] at hi' hj'
      rw [abs_sub_comm] at hi' hj'
      have hh := abs_sub_le (ψ i y) (ψ₀ y) (ψ j y)
      rw [abs_sub_comm (ψ₀ y) (ψ j y)] at hh
      linarith
    have hcmp := least_energy_obstacle_stability p hD hb (ψ i) (ψ j) (U i) (U j)
      (ε/2) (by positivity) (hs i) (hs j) (hE i) (hE j) (hc i) (hc j)
      (hbU i) (hbU j) hdist (hl i) (hl j) z hz
    linarith
  let f : ℕ → C(C, ℝ) := fun j =>
    ⟨fun z => U j z, (continuousOn_iff_continuous_domRestrict.mp (hc j))⟩
  have hcf : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := hcauchy (ε/2) (by positivity)
    refine ⟨N, ?_⟩
    intro i hi j hj
    rw [ContinuousMap.dist_lt_iff hε]
    intro z
    change dist (U i z) (U j z) < ε
    rw [Real.dist_eq]
    exact (hN i hi j hj z z.property).trans (by linarith)
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hcf
  have hgUniform : TendstoUniformly (fun j (z : C) => f j z) g atTop :=
    (ContinuousMap.tendsto_iff_tendstoUniformly).mp hg
  obtain ⟨V,hV⟩ := ContinuousMap.exists_extension hC.isClosed.isClosedEmbedding_subtypeVal g
  have hVeq (z : C) : V z = g z := by
    have h := congrArg (fun q : C(C, ℝ) => q z) hV
    simpa using h
  refine ⟨V, V.continuous, ?_⟩
  intro ε hε
  filter_upwards [hgUniform ε hε] with j hj
  intro z hz
  have h := hj ⟨z,hz⟩
  change (g ⟨z,hz⟩, U j z) ∈ ε at h
  change (V z, U j z) ∈ ε
  rw [hVeq ⟨z,hz⟩]
  exact h


private theorem uniform_limit_is_weak_supersolution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {b T a : ℝ}
    (U : ℕ → PParabolic.Space n × ℝ → ℝ) (V : PParabolic.Space n × ℝ → ℝ)
    (hs : ∀ j, PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) (U j))
    (hb : ∀ j, ∀ z ∈ PParabolic.spaceTimeCylinder D b T, 0 ≤ U j z ∧ U j z ≤ a)
    (hlim : TendstoUniformlyOn U V atTop (closure (PParabolic.spaceTimeCylinder D b T))) :
    PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) V := by
  let Q := PParabolic.spaceTimeCylinder D b T
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hex (j : ℕ) : ∃ G, PParabolic.IsWeakSupersolutionWith p Q (U j) G :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Q hQ (U j)).mp (hs j)
  choose G hG using hex
  have hbound (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, 0 ≤ U j z ∧ U j z ≤ a := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    exact hb j z hz
  have hpoint : ∀ᵐ z ∂volume.restrict Q, Tendsto (fun j => U j z) atTop (𝓝 (V z)) := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    exact hlim.tendsto_at (subset_closure hz)
  obtain ⟨H,hH,_hcompact,_μ,_ν,_hrest⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Q hQ a U G V hG hbound hpoint
  exact (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hH))

private theorem uniform_limit_is_energy_least {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (ψ₀ : PParabolic.Space n × ℝ → ℝ)
    (U : ℕ → PParabolic.Space n × ℝ → ℝ) (V : PParabolic.Space n × ℝ → ℝ)
    (hψ : TendstoUniformly ψ ψ₀ atTop)
    (hU : TendstoUniformlyOn U V atTop (closure (PParabolic.spaceTimeCylinder D b T)))
    (hl : ∀ j (v : PParabolic.Space n × ℝ → ℝ),
      PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v →
      (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), 0 ≤ v z ∧ ψ j z ≤ v z) →
      (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G) →
      ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), U j z ≤ v z) :
    ∀ v : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder D b T) v →
      (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), 0 ≤ v z ∧ ψ₀ z ≤ v z) →
      (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G) →
      ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), V z ≤ v z := by
  intro v hv hvb hve
  let Q := PParabolic.spaceTimeCylinder D b T
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  obtain ⟨G,hG⟩ := hve
  let δ : ℕ → ℝ := fun m => 1 / ((m : ℝ)+1)
  have hδpos (m : ℕ) : 0 < δ m := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ] using tendsto_one_div_add_atTop_nhds_zero_nat
  have hcmp (m : ℕ) : ∀ᵐ z ∂volume.restrict Q, V z ≤ v z+δ m := by
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendstoUniformly_iff.mp hψ) (δ m) (hδpos m))
    have hj (j : ℕ) (hjN : N ≤ j) : ∀ᵐ z ∂volume.restrict Q,
        U j z ≤ v z+δ m := by
      apply hl j (fun z => v z+δ m) (PParabolic.Dirichlet.Comparison.supersolution_add_const_on_cylinder hv (δ m))
        _ ⟨G,energy_add_const p hD hb hG (δ m)⟩
      filter_upwards [hvb] with z hz
      have hdist := hN j hjN z
      rw [Real.dist_eq, abs_sub_lt_iff] at hdist
      exact ⟨add_nonneg hz.1 (hδpos m).le, by linarith [hz.2, hdist.1]⟩
    have hall : ∀ᵐ z ∂volume.restrict Q, ∀ j, N ≤ j → U j z ≤ v z+δ m := by
      apply ae_all_iff.mpr
      intro j
      by_cases hjN : N ≤ j
      · exact (hj j hjN).mono fun _ hz _ => hz
      · exact Eventually.of_forall (fun _ h => (hjN h).elim)
    filter_upwards [hall,ae_restrict_mem hQ.measurableSet] with z hz hzQ
    exact le_of_tendsto (hU.tendsto_at (subset_closure hzQ))
      (eventually_atTop.2 ⟨N, fun j hjN => hz j hjN⟩)
  filter_upwards [ae_all_iff.mpr hcmp] with z hz
  have hlim : Tendsto (fun m => v z+δ m) atTop (𝓝 (v z)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hδlim
  exact ge_of_tendsto hlim (Eventually.of_forall hz)


private abbrev SmoothPenaltyRepresentation {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (R b T : ℝ) (hbT : b < T)
    (ψ U : PParabolic.Space n × ℝ → ℝ) : Prop :=
  let C := closure (PParabolic.euclideanBall R) ×ˢ Icc b T
  ∃ (u : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
    (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (u j)) ∧
    (∀ j, ContinuousOn (v j) C ∧ ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), v j (x,t.val) = u j t x) ∧
    TendstoUniformlyOn v U atTop C

private abbrev SmoothPotentialData {n : ℕ} (p : PParabolic.Exponent) (R b T a : ℝ)
    (ψ U : PParabolic.Space n × ℝ → ℝ) : Prop :=
  let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let C := closure (PParabolic.euclideanBall R) ×ˢ Icc b T
  ContinuousOn U C ∧ PParabolic.IsWeakSupersolution p Q U ∧
    (∀ z ∈ C, 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
    (∀ x ∈ closure (PParabolic.euclideanBall R), U (x,b) = 0) ∧
    (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b T, U (x,t) = 0) ∧
    (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
      MemLp w p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
          fun x => U (x,t)) ∧
    PParabolic.IsWeakSolution p (Q ∩ {z | ψ z < U z}) U ∧
    PParabolic.IsWeakSolution p (Q \ tsupport ψ) U ∧
    (∀ v : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSupersolution p Q v →
      (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψ z ≤ v z) →
      (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T v G) →
      ∀ᵐ z ∂volume.restrict Q, U z ≤ v z)

private theorem continuous_obstacle_approximation_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (R b T a : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    let C := closure (PParabolic.euclideanBall R) ×ˢ Icc b T
    ∃ (K : Set (PParabolic.Space n × ℝ)) (ψj Uj : ℕ → PParabolic.Space n × ℝ → ℝ)
      (V : PParabolic.Space n × ℝ → ℝ),
      IsCompact K ∧ K ⊆ Q ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψj j) ∧ HasCompactSupport (ψj j) ∧
        tsupport (ψj j) ⊆ K ∧ ∀ z, 0 ≤ ψj j z ∧ ψj j z ≤ a) ∧
      TendstoUniformly ψj ψ atTop ∧
      (∀ W : Set (PParabolic.Space n × ℝ), IsOpen W → tsupport ψ ⊆ W →
        ∀ᶠ j in atTop, tsupport (ψj j) ⊆ W) ∧
      (∀ j, SmoothPotentialData p R b T a (ψj j) (Uj j) ∧
        SmoothPenaltyRepresentation hn p hp R b T hbT (ψj j) (Uj j)) ∧
      Continuous V ∧ TendstoUniformlyOn Uj V atTop C ∧
      PParabolic.IsWeakSupersolution p Q V ∧
      (∀ z ∈ C, 0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall R), V (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b T, V (x,t) = 0) ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSupersolution p Q v →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψ z ≤ v z) →
        (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T v G) →
        ∀ᵐ z ∂volume.restrict Q, V z ≤ v z) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q := PParabolic.spaceTimeCylinder D b T
  let C := closure D ×ˢ Icc b T
  have hD : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall R
  have hDb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall R
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hCQ : closure Q = C := by
    dsimp only [Q,C,PParabolic.spaceTimeCylinder]
    rw [closure_prod_eq, closure_Ioo (ne_of_lt hbT)]
  have hQC : Q ⊆ C := hCQ ▸ subset_closure
  obtain ⟨K,ψj,hK,hKQ,hψj,hψlim,hnear⟩ :=
    PParabolic.FunctionSpaces.Internal.exists_range_preserving_smooth_compact_approximation hQ ψ hψ hcψ hsψ a ha hbψ
  have hpot (j : ℕ) : ∃ U, SmoothPotentialData p R b T a (ψj j) U ∧
      SmoothPenaltyRepresentation hn p hp R b T hbT (ψj j) U := by
    obtain ⟨u,v,U,hu,hrep,_,hunif,hc,hs,hbU,hbot,hlat,ht,hnon,hoff,hl⟩ :=
      PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_energy_obstacle_source hn p hp R b T a hR hbT ha
        (ψj j) (hψj j).1 (hψj j).2.1 ((hψj j).2.2.1.trans hKQ) (hψj j).2.2.2
    exact ⟨U,⟨hc,hs,hbU,hbot,hlat,ht,hnon,hoff,hl⟩,u,v,hu,hrep,hunif⟩
  choose Uj hUj using hpot
  have hs (j : ℕ) : PParabolic.IsWeakSupersolution p Q (Uj j) := (hUj j).1.2.1
  have hc (j : ℕ) : ContinuousOn (Uj j) (closure Q) := by
    rw [hCQ]
    exact (hUj j).1.1
  have hbU (j : ℕ) : ∀ z ∈ Q, 0 ≤ Uj j z ∧ ψj j z ≤ Uj j z := by
    intro z hz
    have hh := (hUj j).1.2.2.1 z (hQC hz)
    exact ⟨hh.1,hh.2.2⟩
  have hbUa (j : ℕ) : ∀ z ∈ Q, 0 ≤ Uj j z ∧ Uj j z ≤ a := by
    intro z hz
    have hh := (hUj j).1.2.2.1 z (hQC hz)
    exact ⟨hh.1,hh.2.1⟩
  have ht (j : ℕ) : ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      MemLp w p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => Uj j (x,t) := by
    rcases (hUj j).1 with ⟨_,_,_,_,_,ht,_,_,_⟩
    exact ht
  have hl (j : ℕ) : ∀ v : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSupersolution p Q v →
      (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψj j z ≤ v z) →
      (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G) → ∀ᵐ z ∂volume.restrict Q, Uj j z ≤ v z := by
    rcases (hUj j).1 with ⟨_,_,_,_,_,_,_,_,hl⟩
    exact hl
  obtain ⟨V,hVc,hVlim⟩ := least_energy_obstacle_uniform_limit p hD hDb hbT ψj ψ Uj
    hψlim hs hc hbU ht hl
  have hVs : PParabolic.IsWeakSupersolution p Q V :=
    uniform_limit_is_weak_supersolution hn p hD Uj V hs hbUa hVlim
  have hVl : ∀ v : PParabolic.Space n × ℝ → ℝ, PParabolic.IsWeakSupersolution p Q v →
      (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψ z ≤ v z) →
      (∃ G, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v G) → ∀ᵐ z ∂volume.restrict Q, V z ≤ v z :=
    uniform_limit_is_energy_least p hD hDb ψj ψ Uj V hψlim hVlim hl
  have hVC : TendstoUniformlyOn Uj V atTop C := hCQ ▸ hVlim
  have hVbounds : ∀ z ∈ C, 0 ≤ V z ∧ V z ≤ a ∧ ψ z ≤ V z := by
    intro z hz
    have hlim := hVC.tendsto_at hz
    have hψat := hψlim.tendsto_at z
    have hall (j : ℕ) := (hUj j).1.2.2.1 z hz
    exact ⟨ge_of_tendsto hlim (Eventually.of_forall fun j => (hall j).1),
      le_of_tendsto hlim (Eventually.of_forall fun j => (hall j).2.1),
      le_of_tendsto_of_tendsto hψat hlim (Eventually.of_forall fun j => (hall j).2.2)⟩
  have hVbottom : ∀ x ∈ closure D, V (x,b) = 0 := by
    intro x hx
    have hlim := hVC.tendsto_at (show (x,b) ∈ C from ⟨hx,le_rfl,hbT.le⟩)
    have heq : (fun j => Uj j (x,b)) = fun _ => 0 := by
      funext j
      exact (hUj j).1.2.2.2.1 x hx
    rw [heq] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hVlateral : ∀ x ∈ frontier D, ∀ t ∈ Icc b T, V (x,t) = 0 := by
    intro x hx t ht'
    have hlim := hVC.tendsto_at (show (x,t) ∈ C from ⟨frontier_subset_closure hx,ht'⟩)
    have heq : (fun j => Uj j (x,t)) = fun _ => 0 := by
      funext j
      exact (hUj j).1.2.2.2.2.1 x hx t ht'
    rw [heq] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  exact ⟨K,ψj,Uj,V,hK,hKQ,hψj,hψlim,hnear,hUj,hVc,hVC,hVs,
    hVbounds,hVbottom,hVlateral,hVl⟩


private theorem uniform_limit_local_weak_solution {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (Q O : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) (hOQ : O ⊆ Q) (a : ℝ)
    (U : ℕ → PParabolic.Space n × ℝ → ℝ) (V : PParabolic.Space n × ℝ → ℝ)
    (hs : ∀ j, PParabolic.IsWeakSupersolution p Q (U j))
    (hb : ∀ j, ∀ᵐ z ∂volume.restrict Q, 0 ≤ U j z ∧ U j z ≤ a)
    (hlim : ∀ᵐ z ∂volume.restrict Q, Tendsto (fun j => U j z) atTop (𝓝 (V z)))
    (hlocal : ∀ φ : PParabolic.Analysis.smoothTestSubmodule O, ∀ᶠ j in atTop,
      ∃ W : Set (PParabolic.Space n × ℝ), IsOpen W ∧ W ⊆ Q ∧ tsupport φ.val ⊆ W ∧
        PParabolic.IsWeakSolution p W (U j)) : PParabolic.IsWeakSolution p O V := by
  classical
  have hex (j : ℕ) : ∃ G, PParabolic.IsWeakSupersolutionWith p Q (U j) G :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p Q hQ (U j)).mp (hs j)
  choose G hG using hex
  obtain ⟨H,hH,_hK,μ,ν,_hμloc,_hμreg,_hνreg,hμrep,hνrep,hνlim,_hνsupp⟩ :=
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p Q hQ a U G V hG hb hlim
  have hEV : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p O V H :=
    ⟨hH.1.1.mono_measure (Measure.restrict_mono hOQ le_rfl),
      hH.1.2.1.mono_measure (Measure.restrict_mono hOQ le_rfl),
      fun D hD hDc s t hst hDO => hH.1.2.2 D hD hDc s t hst (hDO.trans hOQ)⟩
  refine ⟨hEV.hasLocalBochnerSobolev,H,hEV.hasCoherentSpatialGradient,?_⟩
  intro φ
  let Φ : PParabolic.Analysis.smoothTestSubmodule Q :=
    ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hOQ⟩
  have hev : ∀ᶠ j in atTop, (∫ z : Q, Φ.val z.val ∂ν j) = 0 := by
    filter_upwards [hlocal φ] with j hj
    obtain ⟨W,hW,hWQ,hφW,hsol⟩ := hj
    let φW : PParabolic.Analysis.smoothTestSubmodule W := ⟨φ.val,φ.property.1,φ.property.2.1,hφW⟩
    have hcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p W (U j) (G j) := by
      have hGcoh := (hG j).1.hasCoherentSpatialGradient
      exact ⟨hGcoh.1.mono_measure (Measure.restrict_mono hWQ le_rfl),
        fun D hD b T hbT hc hDW => hGcoh.2 D hD b T hbT hc (hDW.trans hWQ)⟩
    obtain ⟨A,_hAm,_hAE,_hAi,huniq⟩ :=
      PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hW (U j) hsol.1
    obtain ⟨Hj,hHj,hEq⟩ := hsol.2
    have hAG := (huniq (G j) hcoh.1 hcoh.2).2 φ.val
      φ.property.1 φ.property.2.1 hφW
    have hAH := (huniq Hj hHj.1 hHj.2).2 φ.val
      φ.property.1 φ.property.2.1 hφW
    have hzeroW : (∫ z in W, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z) = 0 := by
      rw [← hAG.2.2, hAH.2.2]
      exact hEq φW
    have hzW (z) (hz : z ∉ W) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p (U j) (G j) φ.val (fun hm => hz (hφW hm))
    have hzQ (z) (hz : z ∉ Q) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) Φ.val z = 0 :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p (U j) (G j) Φ.val
        (fun hm => hz (Φ.property.2.2 hm))
    rw [← (hνrep j Φ).2.2]
    calc
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z ∂volume :=
        setIntegral_eq_integral_of_forall_compl_eq_zero hzQ
      _ = ∫ z in W, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U j) (G j) φ.val z :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzW).symm
      _ = 0 := hzeroW
  have hμzero : (∫ z : Q, Φ.val z.val ∂μ) = 0 :=
    tendsto_nhds_unique (hνlim Φ) (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have hzO (z) (hz : z ∉ O) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H φ.val z = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p V H φ.val (fun hm => hz (φ.property.2.2 hm))
  have hzQ (z) (hz : z ∉ Q) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H Φ.val z = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p V H Φ.val (fun hm => hz (Φ.property.2.2 hm))
  calc
    _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H φ.val z ∂volume :=
      setIntegral_eq_integral_of_forall_compl_eq_zero hzO
    _ = ∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V H Φ.val z :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzQ).symm
    _ = ∫ z : Q, Φ.val z.val ∂μ := (hμrep Φ).2.2
    _ = 0 := hμzero


private theorem continuous_obstacle_limit_equations {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (R b T a : ℝ) (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (ψj Uj : ℕ → PParabolic.Space n × ℝ → ℝ) (V : PParabolic.Space n × ℝ → ℝ)
    (hψj : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψj j))
    (hψlim : TendstoUniformly ψj ψ atTop)
    (hnear : ∀ W : Set (PParabolic.Space n × ℝ), IsOpen W → tsupport ψ ⊆ W →
      ∀ᶠ j in atTop, tsupport (ψj j) ⊆ W)
    (hUj : ∀ j, SmoothPotentialData p R b T a (ψj j) (Uj j))
    (hVc : Continuous V)
    (hVlim : TendstoUniformlyOn Uj V atTop (closure (PParabolic.euclideanBall R) ×ˢ Icc b T)) :
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    PParabolic.IsWeakSolution p (Q ∩ {z | ψ z < V z}) V ∧
      PParabolic.IsWeakSolution p (Q \ tsupport ψ) V := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let C : Set (PParabolic.Space n × ℝ) := closure (PParabolic.euclideanBall R) ×ˢ Icc b T
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQC : Q ⊆ C := fun z hz => ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have hs (j) : PParabolic.IsWeakSupersolution p Q (Uj j) := (hUj j).2.1
  have hb (j) : ∀ᵐ z ∂volume.restrict Q, 0 ≤ Uj j z ∧ Uj j z ≤ a := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    have hh := (hUj j).2.2.1 z (hQC hz)
    exact ⟨hh.1,hh.2.1⟩
  have hlim : ∀ᵐ z ∂volume.restrict Q, Tendsto (fun j => Uj j z) atTop (𝓝 (V z)) := by
    filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
    exact hVlim.tendsto_at (hQC hz)
  let W : ℕ → Set (PParabolic.Space n × ℝ) := fun j => Q ∩ {z | ψj j z < Uj j z}
  have hWopen (j : ℕ) : IsOpen (W j) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hUat : ContinuousAt (Uj j) z :=
      (((hUj j).1).mono hQC).continuousAt (hQ.mem_nhds hz.1)
    have hlt : ∀ᶠ y in 𝓝 z, ψj j y < Uj j y :=
      (hψj j).continuous.continuousAt.eventually_lt hUat hz.2
    exact inter_mem (hQ.mem_nhds hz.1) hlt
  have hnon (j : ℕ) : PParabolic.IsWeakSolution p (W j) (Uj j) := by
    rcases hUj j with ⟨_,_,_,_,_,_,hnon,_,_⟩
    exact hnon
  have hoff (j : ℕ) : PParabolic.IsWeakSolution p (Q \ tsupport (ψj j)) (Uj j) := by
    rcases hUj j with ⟨_,_,_,_,_,_,_,hoff,_⟩
    exact hoff
  constructor
  · apply uniform_limit_local_weak_solution hn p Q (Q ∩ {z | ψ z < V z}) hQ
      inter_subset_left a Uj V hs hb hlim
    intro φ
    by_cases hne : (tsupport φ.val).Nonempty
    · obtain ⟨z₀,hz₀,hmin⟩ := φ.property.2.1.exists_isMinOn hne
        (hVc.sub hψ).continuousOn
      have hgap : 0 < V z₀-ψ z₀ := sub_pos.mpr (φ.property.2.2 hz₀).2
      have hu := (Metric.tendstoUniformlyOn_iff.mp hVlim) ((V z₀-ψ z₀)/4) (by positivity)
      have hp := (Metric.tendstoUniformly_iff.mp hψlim) ((V z₀-ψ z₀)/4) (by positivity)
      filter_upwards [hu,hp] with j huj hpj
      refine ⟨W j,hWopen j,inter_subset_left,?_,hnon j⟩
      intro z hz
      have hzQ := (φ.property.2.2 hz).1
      have huclose := huj z (hQC hzQ)
      have hpclose := hpj z
      rw [Real.dist_eq] at huclose hpclose
      have hminz := hmin hz
      change V z₀-ψ z₀ ≤ V z-ψ z at hminz
      have huupper := (abs_lt.mp huclose).2
      have hplower := (abs_lt.mp hpclose).1
      refine ⟨hzQ,?_⟩
      change ψj j z < Uj j z
      linarith
    · exact Eventually.of_forall fun j =>
        ⟨W j,hWopen j,inter_subset_left,
          (fun z hz => (hne ⟨z,hz⟩).elim),hnon j⟩
  · apply uniform_limit_local_weak_solution hn p Q (Q \ tsupport ψ) hQ
      sdiff_subset a Uj V hs hb hlim
    intro φ
    let Z : Set (PParabolic.Space n × ℝ) := (tsupport φ.val)ᶜ
    have hZ : IsOpen Z := (isClosed_tsupport φ.val).isOpen_compl
    have hψZ : tsupport ψ ⊆ Z := by
      intro z hz hφz
      exact (φ.property.2.2 hφz).2 hz
    filter_upwards [hnear Z hZ hψZ] with j hj
    refine ⟨Q \ tsupport (ψj j), hQ.sdiff (isClosed_tsupport (ψj j)), sdiff_subset, ?_, hoff j⟩
    intro z hz
    exact ⟨(φ.property.2.2 hz).1, fun hs => hj hs hz⟩


private theorem uniform_mass_from_common_support {n : ℕ} (p : PParabolic.Exponent)
    (Q K : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) (hK : IsCompact K) (hKQ : K ⊆ Q)
    (a : ℝ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (μ : Measure Q) (S : Set (PParabolic.Space n × ℝ)),
        PParabolic.IsWeakSupersolutionWith p Q u G →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
        (∀ᵐ z ∂volume.restrict Q, u z ≤ a) →
        IsLocallyFiniteMeasure μ → Measure.Regular μ →
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume) =
            ∫ z : Q, φ.val z.val ∂μ) →
        S ⊆ K → μ (Subtype.val ⁻¹' S) ≤ ENNReal.ofReal B := by
  obtain ⟨B,hB,hall⟩ := PParabolic.IsWeakSupersolutionWith.Internal.uniform_original_gradient_source_mass_compact
    (p := p) hQ a hK hKQ
  refine ⟨B,hB,?_⟩
  intro u G μ S hu hu0 hua hμloc hμreg hrepr hSK
  obtain ⟨μ',hμ'loc,hμ'reg,hrepr',hmass⟩ := hall hu hu0 hua
  have hint := ((PParabolic.IsWeakSupersolutionWith.Internal.exists_measure_original_gradient (hu := hu) hQ)).1
  obtain ⟨ρ,_hρ,huniq⟩ := PParabolic.existsUnique_rieszMeasure p Q hQ u (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hu))
  have hμprop : IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∃ H, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q u H ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ) (volume.restrict Q) ∧
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z) = ∫ z : Q, φ.val z.val ∂μ := by
    exact ⟨hμloc,hμreg,G,hu.1.hasCoherentSpatialGradient,fun φ => ⟨hint φ,hrepr φ⟩⟩
  have hμ'prop : IsLocallyFiniteMeasure μ' ∧ Measure.Regular μ' ∧
      ∃ H, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q u H ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ) (volume.restrict Q) ∧
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z) = ∫ z : Q, φ.val z.val ∂μ' := by
    exact ⟨hμ'loc,hμ'reg,G,hu.1.hasCoherentSpatialGradient,fun φ => ⟨hint φ,hrepr' φ⟩⟩
  have heq : μ = μ' := (huniq μ hμprop).trans (huniq μ' hμ'prop).symm
  rw [heq]
  exact (measure_mono (Set.preimage_mono hSK)).trans hmass


private theorem zero_trace_of_uniform_energy_and_value_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (z : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb)
    (hz : ∀ j, MemLp (z j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (B : ℝ) (hbudget : ∀ j, (∫ t, ‖z j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B)
    (F : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (A : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hF : ∀ j, MemLp (F j) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hA : MemLp A p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hconv : Tendsto (fun j => eLpNorm (F j-A) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
      atTop (𝓝 0))
    (hrep : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (z j t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F j (x,t))
    (V : PParabolic.Space n × ℝ → ℝ) (hAvalue : ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      A y = V (y.1,y.2.val)) :
    ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      MemLp w p.q (volume.restrict (Ioo b T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => V (x,t)) ∧
      (∫ t, ‖(w t).val.snd‖ ^ p.val ∂volume.restrict (Ioo b T)) ≤ B := by
  classical
  have hB := hbudget
  have hB0 : 0 ≤ B := (integral_nonneg fun t =>
    Real.rpow_nonneg (norm_nonneg (z 0 t)) _).trans (hB 0)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hconvLp : Tendsto (fun j => (hF j).toLp (F j)) atTop (𝓝 (hA.toLp A)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' F hF A hA).mpr hconv
  let : NeZero n := ⟨by omega⟩
  obtain ⟨C,_hC,hCbound⟩ := PParabolic.FunctionSpaces.ZeroTraceClass.exists_value_poincare_constant p hD hb
  let S : PParabolic.FunctionSpaces.DirichletSpace hn p hD hb →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    PParabolic.FunctionSpaces.DirichletSpace.scalarLpLinear.mkContinuous C (fun q => hCbound q.toClass)
  let J : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p hD hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    S.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  obtain ⟨e,he,_heInv⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T (E := ℝ) p
  have hJ (j) : J ((hz j).toLp (z j)) = e ((hF j).toLp (F j)) := by
    apply Lp.ext
    filter_upwards [S.coeFn_compLpL ((hz j).toLp (z j)), (hz j).coeFn_toLp,
      he ((hF j).toLp (F j)),
      PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections (hF j).coeFn_toLp,hrep j]
      with t ht hzj heF hFs hs
    change (S.compLpL p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ((hz j).toLp (z j))) t = _
    rw [ht,hzj]
    apply Lp.ext
    exact hs.trans (heF.trans hFs).symm
  obtain ⟨W,σ,hσ,hW⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_timeDirichlet_weak_subsequence_of_integral_bound b T z hz ⟨B,hB⟩
  have hWnorm : ‖W‖ ≤ B ^ p.val⁻¹ := by
    apply NormedSpace.norm_le_dual_bound (𝕜 := ℝ) W (Real.rpow_nonneg hB0 _)
    intro L
    apply le_of_tendsto (hW L).norm
    apply Eventually.of_forall
    intro j
    calc
      ‖L ((hz (σ j)).toLp (z (σ j)))‖ ≤
          ‖L‖ * ‖(hz (σ j)).toLp (z (σ j))‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (B ^ p.val⁻¹) := mul_le_mul_of_nonneg_left
        (PParabolic.FunctionSpaces.Internal.Evolution.norm_toLp_timeDirichlet_le_of_integral_bound b T (z (σ j)) (hz (σ j)) B (hB (σ j)))
        (norm_nonneg _)
      _ = B ^ p.val⁻¹ * ‖L‖ := mul_comm _ _
  have hWenergy : (∫ t, ‖W t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ B := by
    rw [← PParabolic.Analysis.Internal.lp_norm_rpow_integral p]
    calc
      _ ≤ (B ^ p.val⁻¹) ^ p.val := Real.rpow_le_rpow (norm_nonneg _) hWnorm p.pos.le
      _ = B := Real.rpow_inv_rpow hB0 p.pos.ne'
  have hJW : J W = e (hA.toLp A) := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr
    intro L
    have hw := hW (L.comp J)
    have hstrong := (L.continuous.tendsto (e (hA.toLp A))).comp
      (((e.continuous.tendsto (hA.toLp A)).comp hconvLp).comp hσ.tendsto_atTop)
    change Tendsto (fun j => L (J ((hz (σ j)).toLp (z (σ j))))) atTop (𝓝 (L (J W))) at hw
    simp only [hJ] at hw
    exact tendsto_nhds_unique hw hstrong
  have hsect : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (W t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t.val) := by
    have hS := S.coeFn_compLpL W
    change ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, J W t = S (W t) at hS
    rw [hJW] at hS
    filter_upwards [hS,he (hA.toLp A),PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hA.coeFn_toLp]
      with t ht heA hAt
    rw [ht] at heA
    exact (heA.trans hAt).trans (Eventually.of_forall fun x => hAvalue (x,t))
  let E := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := hD) (hb := hb)
  let wT : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.ZeroTraceClass p hD := fun t => E (W t)
  have hwT : MemLp wT p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := E.toContinuousLinearMap.comp_memLp' (Lp.memLp W)
  let w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD := Function.extend (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) wT (fun _ => 0)
  have hwe (t : PParabolic.FunctionSpaces.Evolution.Time b T) : w t.val = wT t := Subtype.val_injective.extend_apply _ _ t
  have hwm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => w t.val) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (memLp_congr_ae (Eventually.of_forall hwe)).mpr hwT
  have htraceEnergy : (∫ t, ‖(w t).val.snd‖ ^ p.val ∂volume.restrict (Ioo b T)) ≤ B := by
    rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (fun t => ‖(w t).val.snd‖ ^ p.val)]
    calc
      _ = ∫ t, ‖W t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards [] with t
        rw [hwe t]
        change ‖(W t).gradientLp‖ ^ p.val = ‖W t‖ ^ p.val
        rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient]
      _ ≤ B := hWenergy
  refine ⟨w,PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mp hwm,?_,htraceEnergy⟩
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
  filter_upwards [hsect] with t ht
  rw [hwe t]
  exact ht


private theorem compact_support_has_inner_radius {n : ℕ} (R b T : ℝ) (hR : 0 < R)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ K ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T := by
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  obtain ⟨χ,_hχ,hcχ,hsχ,_hχ01,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hK hQ hKQ
  have hKχ : K ⊆ tsupport χ := by
    intro z hz
    apply subset_closure
    change χ z ≠ 0
    rw [hχone.self_of_nhdsSet z hz]
    norm_num
  obtain ⟨r,hr,hrR,hsr⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_obstacle_inner_support_radius R b T hR χ hcχ hsχ
  refine ⟨r,hr,hrR,?_⟩
  intro z hz
  exact ⟨(hsr (hKχ hz)).1, (hKQ hz).2⟩


private theorem uniform_real_mass_from_common_support {n : ℕ} (p : PParabolic.Exponent)
    (Q K : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) (hK : IsCompact K) (hKQ : K ⊆ Q)
    (a : ℝ) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (μ : Measure Q) (S : Set (PParabolic.Space n × ℝ)) (I : ℝ),
        PParabolic.IsWeakSupersolutionWith p Q u G →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ u z) →
        (∀ᵐ z ∂volume.restrict Q, u z ≤ a) →
        IsLocallyFiniteMeasure μ → Measure.Regular μ →
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume) =
            ∫ z : Q, φ.val z.val ∂μ) →
        S ⊆ K → ENNReal.ofReal I = μ (Subtype.val ⁻¹' S) → I ≤ B := by
  obtain ⟨B,hB,hall⟩ := uniform_mass_from_common_support p Q K hQ hK hKQ a
  refine ⟨B,hB,?_⟩
  intro u G μ S I hu hu0 hua hμloc hμreg hrepr hSK hI
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [hI]
  exact hall u G μ S hu hu0 hua hμloc hμreg hrepr hSK

private theorem profile_budget_of_source_mass {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (a B : ℝ) (ha : 0 ≤ a)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (z t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => G (x,t))
    (F W : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hF : Integrable F (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hFW : Integrable (fun y => F y * W y) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hF0 : ∀ y, 0 ≤ F y)
    (hWa : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, W y ≤ a)
    (hMass : (∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ B)
    (hEnergy : (∫ t, ∫ x, ‖G (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      ∫ y, F y * W y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :
    (∫ t, ‖z t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a*B := by
  have hprof : (∫ t, ‖z t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, ∫ x, ‖G (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [hrep] with t ht
    rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient,PParabolic.Analysis.Internal.lp_norm_rpow_integral p]
    exact integral_congr_ae (ht.mono fun x hx =>
      congrArg (fun q : PParabolic.HilbertVec n => ‖q‖ ^ p.val) hx)
  have hwork : (∫ y, F y * W y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ a*B := by
    calc
      _ ≤ ∫ y, a*F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
        integral_mono_ae hFW (hF.const_mul a) (hWa.mono fun y hy => by
          nlinarith [hF0 y])
      _ = a*(∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := integral_const_mul _ _
      _ ≤ a*B := mul_le_mul_of_nonneg_left hMass ha
  rw [hprof]
  exact hEnergy.trans hwork


private theorem literal_and_clipped_penalty_representatives_equal {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (R b T a : ℝ) (hbT : b < T) (ha : 0 ≤ a) (N : ℕ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu₁ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hbT 0 (fun x t s => (N : ℝ)*max (ψ (x,t.val)-s) 0) u₁)
    (hu₂ : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u₂)
    (v₁ v₂ : PParabolic.Space n × ℝ → ℝ)
    (hc₁ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ContinuousOn (fun x => v₁ (x,t.val)) (PParabolic.euclideanBall R))
    (hc₂ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ContinuousOn (fun x => v₂ (x,t.val)) (PParabolic.euclideanBall R))
    (hr₁ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), v₁ (x,t.val) = u₁ t x)
    (hr₂ : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), v₂ (x,t.val) = u₂ t x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x ∈ PParabolic.euclideanBall R, v₁ (x,t.val) = v₂ (x,t.val) := by
  have hclip := (PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p
    (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
    hp b T hbT N ψ u₁ hu₁).2
  have hg := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction
    (D := PParabolic.euclideanBall R) (b := b) (T := T) N a ha ψ hψ hbψ
  have hpath : u₁ = u₂ := PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hp hbT hg hclip hu₂
  intro t x hx
  have hae : (fun y => v₁ (y,t.val)-v₂ (y,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hr₁ t,hr₂ t] with y hy₁ hy₂
    rw [hy₁,hy₂,hpath,sub_self]
  have hpoint := Measure.eqOn_open_of_ae_eq hae (PParabolic.Analysis.isOpen_euclideanBall R)
    ((hc₁ t).sub (hc₂ t)) continuousOn_const hx
  exact sub_eq_zero.mp hpoint


private theorem smooth_penalty_profiles_with_common_budget {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (R b T a : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ ψ : PParabolic.Space n × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ K → (∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) →
        ∃ (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
          (U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
          (z : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.Time b T →
            PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
          (L : {y : PParabolic.Space n × ℝ // y ∈ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)} → ℝ),
          (∀ i, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            hp hbT 0 (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) (u i)) ∧
          (∀ i, ContinuousOn (U i) ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
              U i (x,t.val) = u i t x) ∧
            (∀ t ∈ Icc b T, ∀ x, 0 ≤ U i (x,t) ∧ U i (x,t) ≤ a)) ∧
          (∀ i, MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) p.q
            (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T)) ∧
          (∀ i, MemLp (z i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
          (∀ i, (∫ t, ‖z i t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a*B) ∧
          (∀ i, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (z i t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => U i (x,t.val)) ∧
          Continuous L ∧ TendstoUniformly (fun j y => U ⟨j+1,by omega⟩ y.1) L atTop := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let Kc : Set (PParabolic.Space n × ℝ) := {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  obtain ⟨r,hr,hrR,hKr⟩ := compact_support_has_inner_radius R b T hR K hK hKQ
  obtain ⟨B,hB,hBmass⟩ := uniform_real_mass_from_common_support p Q K hQ hK hKQ a
  refine ⟨B,hB,?_⟩
  intro ψ hψ hcψ hsψK hbψ
  have hsψr : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T := hsψK.trans hKr
  obtain ⟨u,U,_CS,z,G,μ,hOriginal,_hCS,hData,_hMassOld,hEnergy,hTail⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_obstacle_weak_limit_complete_original hn p R a r b T hR ha hr hrR hbT hp
      ψ hψ hcψ hsψr hbψ
  obtain ⟨hsol,_huniq,_hbounds,_hcap,hprops,_horder,_hcontact,_hlimit⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactOriginalResult_unpack hn p R a r b T hbT hp ψ u U hOriginal
  obtain ⟨L,_H,hLc,hLlim,hraw,_hrest⟩ := hTail
  have hprofile (i : {N : ℕ // 1 ≤ N}) :
      MemLp (z i) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∫ t, ‖z i t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a*B ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (z i t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => U i (x,t.val)) := by
    rcases hData i with ⟨hjoint,hshare,hμloc,hμreg,hrepr,hmass⟩
    rcases hEnergy i with ⟨hz,hFi,hFWi,hFmass,_hWorkEq,_hMassCS,hEnergyI,_hWorkCS⟩
    rcases hprops i with ⟨_hc,_hrep,_hzero,_hbottom,hbounds,_hlip⟩
    let uraw : PParabolic.Space n × ℝ → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val))
    let graw : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i)
    have hu0 : ∀ᵐ y ∂volume.restrict Q, 0 ≤ uraw y := by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with y hy
      simpa only [uraw,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,dif_pos hy.2] using
        (hbounds y.2 ⟨hy.2.1.le,hy.2.2.le⟩ y.1).1
    have hua : ∀ᵐ y ∂volume.restrict Q, uraw y ≤ a := by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with y hy
      simpa only [uraw,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,dif_pos hy.2] using
        (hbounds y.2 ⟨hy.2.1.le,hy.2.2.le⟩ y.1).2
    have hrepr' (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
        (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p uraw graw φ.val y ∂volume) =
          ∫ y : Q, φ.val y.val ∂(μ i) := by
      calc
        _ = ∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i) graw φ.val y ∂volume := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem hQ.measurableSet] with y hy
          simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,uraw,PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension,hy.2]
        _ = _ := hrepr φ
    have hI : (∫ y, (i.val:ℝ)*max (ψ y-U i y) 0 ∂volume.restrict Q) ≤ B :=
      hBmass uraw graw (μ i) (tsupport ψ) _ (hraw i) hu0 hua hμloc hμreg
        hrepr' hsψK hmass
    let F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y =>
      (i.val:ℝ)*max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0
    let W : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => U i (y.1,y.2.val)
    have hWa : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T, W y ≤ a :=
      Eventually.of_forall fun y => (hbounds y.2.val ⟨y.2.property.1.le,y.2.property.2.le⟩ y.1).2
    have hGrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (z i t).gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => G i (x,t) := by
      filter_upwards [hjoint.2.2] with t ht
      exact ht.2.symm
    have hFbound : (∫ y, F y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) ≤ B := by
      rw [hFmass]
      exact hI
    have hbudget : (∫ t, ‖z i t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a*B :=
      profile_budget_of_source_mass hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        a B ha (z i) (G i) hGrep F W hFi hFWi
        (fun y => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) hWa hFbound hEnergyI
    have hscalar : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (z i t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => U i (x,t.val) := by
      filter_upwards [hshare,hjoint.2.2] with t ht hr
      exact ((z i t).toValueLp_ae hp).symm.trans (by rw [ht]; exact hr.1.symm)
    exact ⟨hz,hbudget,hscalar⟩
  have hmem (i : {N : ℕ // 1 ≤ N}) :
      MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) p.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T) := by
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) R) b T) := inferInstanceAs
      (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    apply MemLp.of_bound (hData i).1.1 a
    apply Eventually.of_forall
    intro y
    rcases hprops i with ⟨_,_,_,_,hbounds,_⟩
    have hv := hbounds y.2.val ⟨y.2.property.1.le,y.2.property.2.le⟩ y.1
    rw [Real.norm_eq_abs,abs_of_nonneg hv.1]
    exact hv.2
  refine ⟨u,U,z,L,hsol,?_,hmem,(fun i => (hprofile i).1),
    (fun i => (hprofile i).2.1),(fun i => (hprofile i).2.2),hLc,hLlim⟩
  intro i
  rcases hprops i with ⟨hc,hrep,_hzero,_hbottom,hbounds,_hlip⟩
  exact ⟨hc,hrep,hbounds⟩


private theorem smooth_and_literal_penalty_limits_equal {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (R b T a : ℝ) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (U : PParabolic.Space n × ℝ → ℝ) (hS : SmoothPenaltyRepresentation hn p hp R b T hbT ψ U)
    (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (v : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
    (L : {y : PParabolic.Space n × ℝ // y ∈ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)} → ℝ)
    (hsol : ∀ i, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hbT 0 (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) (u i))
    (hprops : ∀ i, ContinuousOn (v i) ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        v i (x,t.val) = u i t x))
    (hL : TendstoUniformly (fun j y => v ⟨j+1,by omega⟩ y.1) L atTop) :
    ∀ (y : PParabolic.Space n × ℝ) (_hy : y ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (hyK : y ∈ ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)), L ⟨y,hyK⟩ = U y := by
  obtain ⟨uS,vS,hsolS,hrepS,hlimS⟩ := hS
  have heq (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (x : PParabolic.Space n) (hx : x ∈ PParabolic.euclideanBall R) :
      v ⟨j+1,by omega⟩ (x,t.val) = vS j (x,t.val) := by
    let i : {N : ℕ // 1 ≤ N} := ⟨j+1,by omega⟩
    have hc₁ (t' : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
        ContinuousOn (fun x => v i (x,t'.val)) (PParabolic.euclideanBall R) := by
      let f : PParabolic.Space n → PParabolic.Space n × ℝ := fun x => (x,t'.val)
      have hf : Continuous f := continuous_id.prodMk continuous_const
      change ContinuousOn (v i ∘ f) (PParabolic.euclideanBall R)
      apply (hprops i).1.comp hf.continuousOn
      intro x hx
      exact ⟨le_of_lt (show PParabolic.spatialLength x < R from hx),t'.property⟩
    have hc₂ (t' : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
        ContinuousOn (fun x => vS j (x,t'.val)) (PParabolic.euclideanBall R) := by
      let f : PParabolic.Space n → PParabolic.Space n × ℝ := fun x => (x,t'.val)
      have hf : Continuous f := continuous_id.prodMk continuous_const
      change ContinuousOn (vS j ∘ f) (PParabolic.euclideanBall R)
      apply (hrepS j).1.comp hf.continuousOn
      intro x hx
      exact ⟨subset_closure hx,t'.property⟩
    exact literal_and_clipped_penalty_representatives_equal hn p hp R b T a hbT ha (j+1)
      ψ hψ hbψ (u i) (uS j) (hsol i) (hsolS j) (v i) (vS j)
      hc₁ hc₂
      (hprops i).2 (hrepS j).2 t x hx
  intro y hy hyK
  let t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T := ⟨y.2,⟨hy.2.1.le,hy.2.2.le⟩⟩
  have hP := hL.tendsto_at ⟨y,hyK⟩
  have hU := hlimS.tendsto_at (show y ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T from
    ⟨subset_closure hy.1,⟨hy.2.1.le,hy.2.2.le⟩⟩)
  have hseq : (fun j => v ⟨j+1,by omega⟩ y) = fun j => vS j y := by
    funext j
    simpa only [t] using heq j t y.1 hy.1
  rw [hseq] at hP
  exact tendsto_nhds_unique hP hU

end Wiener.Comparison
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Comparison

/-- Construction of a weak supersolution above a continuous obstacle;
superparabolic minimality follows from the open-set comparison principle. -/
theorem _root_.PParabolic.Obstacle.Internal.Comparison.continuous_ball_obstacle_construction_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (R b T a : ℝ)
    (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
    ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
      PParabolic.IsWeakSupersolution p Q U ∧
      (∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T, 0 ≤ U z ∧ U z ≤ a ∧ ψ z ≤ U z) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall R), U (x,b) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b T, U (x,t) = 0) ∧
      (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
        MemLp w p.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
            fun x => U (x,t)) ∧
      PParabolic.IsWeakSolution p (Q ∩ {z | ψ z < U z}) U ∧
      PParabolic.IsWeakSolution p (Q \ tsupport ψ) U ∧
      (∀ v : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p Q v →
        (∀ᵐ z ∂volume.restrict Q, 0 ≤ v z ∧ ψ z ≤ v z) →
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T v G) →
        ∀ᵐ z ∂volume.restrict Q, U z ≤ v z)
    := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D b T
  let C : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc b T
  let Kc : Set (PParabolic.Space n × ℝ) := {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T
  have hD : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall R
  have hDb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall R
  have hQ : IsOpen Q := hD.prod isOpen_Ioo
  have hQC : Q ⊆ C := fun y hy => ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
  have hQK : Q ⊆ Kc := fun y hy =>
    ⟨le_of_lt (show PParabolic.spatialLength y.1 < R from hy.1),⟨hy.2.1.le,hy.2.2.le⟩⟩
  obtain ⟨K,ψj,Uj,V,hK,hKQ,hψj,hψlim,hnear,hUj,hVc,hVlim,hVs,
      hVbounds,hVbottom,hVlateral,hVleast⟩ :=
    Wiener.Comparison.continuous_obstacle_approximation_limit hn p hp R b T a hR hbT ha ψ hψ hcψ hsψ hbψ
  have hEq := Wiener.Comparison.continuous_obstacle_limit_equations hn p R b T a ψ hψ ψj Uj V
    (fun j => (hψj j).1) hψlim hnear (fun j => (hUj j).1) hVc hVlim
  obtain ⟨B,_hB,hfamily⟩ :=
    Wiener.Comparison.smooth_penalty_profiles_with_common_budget hn p hp R b T a hR hbT ha K hK hKQ
  have hex (j : ℕ) := hfamily (ψj j) (hψj j).1 (hψj j).2.1
    (hψj j).2.2.1 (hψj j).2.2.2
  choose uP vP zP LP hsolP hpropsP hmemP hzmP hbudgetP hrepP hLcP hLlimP using hex
  have hident (j : ℕ) (y : PParabolic.Space n × ℝ) (hy : y ∈ Q) (hyK : y ∈ Kc) :
      LP j ⟨y,hyK⟩ = Uj j y := by
    exact Wiener.Comparison.smooth_and_literal_penalty_limits_equal hn p hp R b T a hbT ha (ψj j)
      (hψj j).1.continuous (hψj j).2.2.2 (Uj j) (hUj j).2
      (uP j) (vP j) (LP j) (hsolP j)
      (fun i => ⟨(hpropsP j i).1,(hpropsP j i).2.1⟩) (hLlimP j) y hy hyK
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hmemD : ∀ᵐ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, y.1 ∈ D := by
    apply (Measure.ae_prod_iff_ae_ae (hD.measurableSet.preimage measurable_fst)).mpr
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact Eventually.of_forall fun _ => hx
  have hSmoothTrace (j : ℕ) : ∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p hD,
      MemLp w p.q (volume.restrict (Ioo b T)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => Uj j (x,t)) ∧
      (∫ t, ‖(w t).val.snd‖ ^ p.val ∂volume.restrict (Ioo b T)) ≤ a*B := by
    rcases (hUj j).1 with ⟨_,hsj,_,_,_,htj,_,_,_⟩
    obtain ⟨w,hw,hrep⟩ := htj
    obtain ⟨G,hG⟩ := Wiener.Comparison.energy_of_zero_trace_profile p hD hDb hsj w hw hrep
    let F' : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun k y =>
      vP j ⟨k+1,by omega⟩ (y.1,y.2.val)
    let A' : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => Uj j (y.1,y.2.val)
    let Z' : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb := fun k => zP j ⟨k+1,by omega⟩
    have hFm' (k : ℕ) : MemLp (F' k) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
      hmemP j ⟨k+1,by omega⟩
    have hAm' : MemLp A' p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
      have hvalue := hG.value_memLp
      rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T] at hvalue
      exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).memLp_map_measure_iff.mp hvalue
    have hpoint' : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
        Tendsto (fun k => F' k y) atTop (𝓝 (A' y)) := by
      filter_upwards [hmemD] with y hy
      have hyQ : (y.1,y.2.val) ∈ Q := ⟨hy,y.2.property⟩
      have hh := (hLlimP j).tendsto_at ⟨(y.1,y.2.val),hQK hyQ⟩
      rw [hident j (y.1,y.2.val) hyQ (hQK hyQ)] at hh
      exact hh
    have hdom' (k : ℕ) : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ‖F' k y‖ ≤ ‖(a : ℝ)‖ := by
      apply Eventually.of_forall
      intro y
      have hh := (hpropsP j ⟨k+1,by omega⟩).2.2 y.2.val
        ⟨y.2.property.1.le,y.2.property.2.le⟩ y.1
      change ‖vP j ⟨k+1,by omega⟩ (y.1,y.2.val)‖ ≤ ‖(a : ℝ)‖
      rw [Real.norm_eq_abs,abs_of_nonneg hh.1,Real.norm_eq_abs,abs_of_nonneg ha]
      exact hh.2
    have hconv' : Tendsto (fun k => eLpNorm (F' k-A') p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
        atTop (𝓝 0) :=
      PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
        (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
        (fun k => (hFm' k).aestronglyMeasurable) hAm' (memLp_const a) hdom' hpoint'
    exact Wiener.Comparison.zero_trace_of_uniform_energy_and_value_limit hn p hD hDb b T Z'
      (fun k => hzmP j ⟨k+1,by omega⟩) (a*B)
      (fun k => hbudgetP j ⟨k+1,by omega⟩) F' A' hFm' hAm' hconv'
      (fun k => hrepP j ⟨k+1,by omega⟩) (Uj j) (fun _ => rfl)
  choose wS hwmS hrepS henergyS using hSmoothTrace
  let E := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := hD) (hb := hDb)
  let Z : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb := fun j t => E.symm (wS j t.val)
  let F : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun j y => Uj j (y.1,y.2.val)
  let A : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => V (y.1,y.2.val)
  have hZm (j : ℕ) : MemLp (Z j) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    exact E.symm.toContinuousLinearMap.comp_memLp' ((PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).mpr (hwmS j))
  have hZbudget (j : ℕ) : (∫ t, ‖Z j t‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ a*B := by
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ‖(wS j t.val).val.snd‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards [] with t
        change ‖PParabolic.FunctionSpaces.DirichletSpace.fromClass (hn := hn) (hb := hDb) (wS j t.val)‖ ^ p.val = _
        rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient]
        rfl
      _ = ∫ t, ‖(wS j t).val.snd‖ ^ p.val ∂volume.restrict (Ioo b T) :=
        PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := b) (T := T) (fun t => ‖(wS j t).val.snd‖ ^ p.val)
      _ ≤ a*B := henergyS j
  have hZrep (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (Z j t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F j (x,t) := by
    have h := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff).mpr (hrepS j)
    filter_upwards [h] with t ht
    exact ht
  have hFm (j : ℕ) : MemLp (F j) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have hs := (hUj j).1.2.1
    obtain ⟨G,hG⟩ := Wiener.Comparison.energy_of_zero_trace_profile p hD hDb hs (wS j) (hwmS j) (hrepS j)
    have hvalue := hG.value_memLp
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T] at hvalue
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).memLp_map_measure_iff.mp hvalue
  have hAm : MemLp A p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply MemLp.of_bound (hVc.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable a
    filter_upwards [hmemD] with y hy
    have hh := hVbounds (y.1,y.2.val) (show (y.1,y.2.val) ∈ C from
      ⟨subset_closure hy,⟨y.2.property.1.le,y.2.property.2.le⟩⟩)
    change ‖V (y.1,y.2.val)‖ ≤ a
    rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
    exact hh.2.1
  have hpoint : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      Tendsto (fun j => F j y) atTop (𝓝 (A y)) := by
    filter_upwards [hmemD] with y hy
    exact hVlim.tendsto_at (hQC (show (y.1,y.2.val) ∈ Q from ⟨hy,y.2.property⟩))
  have hdom (j : ℕ) : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ‖F j y‖ ≤ ‖(a : ℝ)‖ := by
    filter_upwards [hmemD] with y hy
    have hh := (hUj j).1.2.2.1 (y.1,y.2.val) (show (y.1,y.2.val) ∈ C from
      ⟨subset_closure hy,⟨y.2.property.1.le,y.2.property.2.le⟩⟩)
    change ‖Uj j (y.1,y.2.val)‖ ≤ ‖(a : ℝ)‖
    rw [Real.norm_eq_abs,abs_of_nonneg hh.1,Real.norm_eq_abs,abs_of_nonneg ha]
    exact hh.2.1
  have hconv : Tendsto (fun j => eLpNorm (F j-A) p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun j => (hFm j).aestronglyMeasurable) hAm (memLp_const a) hdom hpoint
  obtain ⟨w,hwm,hwrep,_htraceBudget⟩ := Wiener.Comparison.zero_trace_of_uniform_energy_and_value_limit hn p hD hDb b T Z
    hZm (a*B) hZbudget F A hFm hAm hconv hZrep V (fun _ => rfl)
  exact ⟨V,hVc.continuousOn,hVs,hVbounds,hVbottom,hVlateral,
    ⟨w,hwm,hwrep⟩,hEq.1,hEq.2,hVleast⟩

end Wiener.Comparison
end
