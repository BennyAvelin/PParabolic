/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Boundary.Coefficient.Selection.IntrinsicWitness
public import PParabolic.Coefficient.Penalty.Definitions
public import PParabolic.Coefficient.Capacity.CompactPotential
public import PParabolic.Coefficient.Capacity.ParabolicCapacity
import PParabolic.Coefficient.Capacity.Reference
import PParabolic.Coefficient.Penalty.Basic
import PParabolic.Coefficient.Penalty.Limit
import PParabolic.Coefficient.Regularity.FamilyModulus
import PParabolic.Coefficient.Reception.OuterObstacles
import PParabolic.Coefficient.Regularity.LocalEstimates
import all PParabolic.Equation.Coefficient.Weak
import PParabolic.Coefficient.Capacity.CompactPotentialCharacterization
import PParabolic.Coefficient.Capacity.ParabolicCapacityCharacterization

import PParabolic.Regularity.Singular.Mass.Cutoffs
public import PParabolic.Analysis.StrongDualNormedSpace
public import PParabolic.Coefficient.Resolutivity.Corrections
public import PParabolic.FunctionSpaces.ParabolicSobolev.TimeSpace
import all PParabolic.FunctionSpaces.Sobolev.Multiplier.PowerCutoff
import all PParabolic.Regularity.LocalEnergy.Nonlinear.Spatial.LocalizedConvexChainRule
public import PParabolic.Supersolutions.API.HasInitialTraceAtLeast
import PParabolic.Coefficient.Equation.SourceRestriction
import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Resolutivity.Dirichlet.OrderedLiftComparison.EnergyCore
import PParabolic.Coefficient.Equation.Evolution
import PParabolic.Regularity.Continuity.Representatives.ContinuousRepresentativeEqHilbertPathEverySlice.Proof

/-! Penalized approximation and outer-obstacle convergence in `lem:reception`. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology InnerProductSpace

namespace PParabolic.Coefficient.Internal

open Analysis.Internal.PotentialTheory
  (common_compact_support_mass_limit restrictSmoothTest)

/-- The measure of any set containing the support is the total mass. -/
private theorem mass_eq_univ_of_support {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (ρ : Measure X) [ρ.Regular]
    {S : Set X} (hS : ρ.support ⊆ S) : ρ S = ρ univ := by
  apply measure_congr
  filter_upwards [ρ.support_mem_ae_of_regular] with z hz
  exact iff_of_true (hS hz) (mem_univ z)

/-- Shrinking the outer obstacles recovers the compact potential and its
capacity through convergence of their Riesz masses. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionCompactMass {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : PParabolic.Coefficient.CapacityDatum n)
    (ψ : ℕ → ObstacleDatum d.domain d.bottom) (N : ℕ → Set (Space n × ℝ))
    (hψ : IsOuterObstacleFamily d ψ N) (hcontinuous : ∀ l, Continuous (ψ l).function)
    (v : ℕ → Space n × ℝ → ℝ) (μ : ℕ → Measure (continuation d.domain d.bottom))
    (hv : ∀ l, IsObstaclePotential p A d.toReferenceCylinder (ψ l) (v l) ∧
      IsRieszMeasure p A _ (v l) (μ l)) :
    ∃ (w : Space n × ℝ → ℝ) (m : Measure (continuation d.domain d.bottom)),
      (∀ z : continuation d.domain d.bottom,
        w z.val = PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A (d) z) ∧
      IsRieszMeasure p A _ w m ∧ m.support ⊆ Subtype.val ⁻¹' d.compactSet ∧
      (∀ᵐ z ∂volume.restrict (continuation d.domain d.bottom),
        Tendsto (fun l => v l z) atTop (𝓝 (w z))) ∧ ConvergesOnCompactTests atTop μ m ∧
      Tendsto (fun l => ((μ l) (Subtype.val ⁻¹' cylinder d.toReferenceCylinder)).toReal) atTop
        (𝓝 (PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A (d))) ∧
      (m (Subtype.val ⁻¹' d.compactSet)).toReal =
        PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A (d) := by
  let U := continuation d.domain d.bottom
  have hU : IsOpen U := isOpen_continuation _ _
  have hNQ (j : ℕ) : N j ⊆ cylinder d.toReferenceCylinder := (hψ.2.2.1 j).2.2.1
  have hsupport (j : ℕ) : (μ j).support ⊆ Subtype.val ⁻¹' N j := by
    have hψN := (hψ.2.2.1 j).2.2.2.1
    obtain ⟨P⟩ := Internal.exists_capacityObstacleApproximation hn p hp ν Λ ν₁ A
      d.toReferenceCylinder d.height d.height_pos (ψ j) (hcontinuous j)
      (fun z => ((hψ.2.2.1 j).2.2.2.2 z).1) (hψN.trans (hNQ j))
    have hEq : EqOn P.potential (v j) U := fun z hz =>
      EReal.coe_injective ((P.identifies ⟨z, hz⟩).trans ((hv j).1 ⟨z, hz⟩).symm)
    obtain ⟨G, hG⟩ := (hv j).2
    obtain ⟨H, hH⟩ := P.riesz.congr_on hEq
    rw [hG.measure_eq hH]
    exact P.support.trans (preimage_mono hψN)
  obtain ⟨w, m, hw, hm, hlim, hconv⟩ :=
    outerObstacleConvergence hn p hp ν Λ ν₁ A d ψ N hψ hcontinuous v μ hv
  let c := PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d
  obtain ⟨hc, _, η, u, hu, hη, _, hηsupport, hηmass⟩ :=
    (parabolicCapacity_characterization hn p hp ν Λ ν₁ A d c).mpr rfl
  have hwu : EqOn w u U := fun z hz =>
    EReal.coe_injective ((hw ⟨z, hz⟩).trans (hu ⟨z, hz⟩).1.symm)
  have hvalue : (fun z : U => u z.val) = compactPotential hn p hp ν Λ ν₁ A d :=
    (compactPotential_characterization hn p hp ν Λ ν₁ A d _).mp hu
  have hme : m = η := by
    obtain ⟨G, hG⟩ := hm.congr_on hwu
    obtain ⟨H, hH⟩ := hη
    exact hG.measure_eq hH
  have hms : m.support ⊆ Subtype.val ⁻¹' d.compactSet := hme.symm ▸ hηsupport
  have hcompactMass : (m (Subtype.val ⁻¹' d.compactSet)).toReal = c := by
    rw [hme, ← hηmass, ENNReal.toReal_ofReal hc.1]
  let : ∀ j, IsLocallyFiniteMeasure (μ j) := fun j => by
    obtain ⟨_, h⟩ := (hv j).2
    exact h.2.1
  let : ∀ j, (μ j).Regular := fun j => by
    obtain ⟨_, h⟩ := (hv j).2
    exact h.2.2.1
  let : IsLocallyFiniteMeasure m := by
    obtain ⟨_, h⟩ := hm
    exact h.2.1
  let : m.Regular := by
    obtain ⟨_, h⟩ := hm
    exact h.2.2.1
  let S : Set U := Subtype.val ⁻¹' N 0
  have hS : IsCompact S :=
    Topology.IsEmbedding.subtypeVal.isCompact_preimage' (hψ.2.2.1 0).1
      (by simpa only [Subtype.range_coe] using
        (hNQ 0).trans (cylinder_subset_continuation d.toReferenceCylinder))
  obtain ⟨_, _, _, hfinite, htotal, _⟩ :=
    common_compact_support_mass_limit U hU μ m S hS
      (fun j => (hsupport j).trans (preimage_mono (hψ.1 (Nat.zero_le j))))
      (fun φ => hconv (restrictSmoothTest φ) (restrictSmoothTest φ).continuous
        (restrictSmoothTest φ).hasCompactSupport)
  have hmass := (ENNReal.tendsto_toReal hfinite.ne).comp htotal
  have hm_univ := mass_eq_univ_of_support m hms
  have hμ_univ (j : ℕ) :
      μ j (Subtype.val ⁻¹' cylinder d.toReferenceCylinder) = μ j univ :=
    mass_eq_univ_of_support (μ j) ((hsupport j).trans (preimage_mono (hNQ j)))
  simp only [Function.comp_def, ← hμ_univ, ← hm_univ, hcompactMass] at hmass
  exact ⟨w, m, fun z => (hwu z.property).trans (congrFun hvalue z), hm, hms, hlim, hconv,
    hmass, hcompactMass⟩

set_option linter.unusedVariables false in
/-- In dimension at least two and the Wiener exponent range, for a structural field and a reception
datum with a smooth outer-obstacle family supported in the prescribed source box, each outer
obstacle and positive penalty index admit a bounded penalty solution that vanishes on an initial
source-free strip. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionApproximation {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1/4) (L r q : ℝ) (hL : 4 < L) (hr : 0 < r)
    (hq : 0 < q) (d : PParabolic.Coefficient.CapacityDatum n) (hd : IsReceptionDatum p L r q d)
    (ψ : ℕ → ObstacleDatum d.domain d.bottom) (N : ℕ → Set (Space n × ℝ))
    (hψ : IsOuterObstacleFamily d ψ N) (hsmooth : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (ψ l).function)
    (hN : ∀ l, N l ⊆ outerSourceBox (n := n) r (receptionTime p r q) ε) (l : ℕ)
    (k : PositiveIndex) :
    ∃ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      HasPenaltyRay p A d.toReferenceCylinder (ψ l) k u G ∧
      (∀ T, d.bottom < T → HasClosedZeroValues d.domain d.bottom T u) ∧
      (∀ z ∈ continuation d.domain d.bottom, 0 ≤ u z ∧ u z ≤ d.height) ∧
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation d.domain d.bottom) u G (penaltySource k (ψ l).function u) ∧
      (∀ z ∈ continuation d.domain d.bottom, 0 ≤ penaltySource k (ψ l).function u z) ∧
      (∀ T, d.bottom < T → MemLp (penaltySource k (ψ l).function u) ∞
        (volume.restrict (spaceTimeCylinder d.domain.carrier d.bottom T))) ∧
      tsupport (penaltySource k (ψ l).function u) ⊆ tsupport (ψ l).function ∧
      ∀ z ∈ continuation d.domain d.bottom, z.2 < (-4 - ε) * (receptionTime p r q) → u z = 0 := by
  let Q := d.toReferenceCylinder
  let U := continuation d.domain d.bottom
  have hU : IsOpen U := isOpen_continuation _ _
  have hψc := (hsmooth l).continuous
  have hψa (z) : (ψ l).function z ≤ d.height := ((hψ.2.2.1 l).2.2.2.2 z).1
  have hψN : tsupport (ψ l).function ⊆ N l := (hψ.2.2.1 l).2.2.2.1
  have hψQ : tsupport (ψ l).function ⊆ cylinder Q :=
    hψN.trans (hψ.2.2.1 l).2.2.1
  obtain ⟨v₀, G, hv₀, _⟩ :=
    penaltyContinuation hn p hp ν Λ ν₁ A Q d.height d.height_pos.le
      (ψ l) hψc hψa hψQ k
  obtain ⟨v, hv, hclosed, hvc, hvb⟩ :=
    Internal.penalty_continuous_ray hn p hp ν Λ ν₁ A Q d.height d.height_pos.le
      (ψ l) hψc hψa hψQ k v₀ G hv₀
  -- Keep the ambient reaction supported on the obstacle, including outside the ray.
  let u (z : Space n × ℝ) := max (v z) 0
  have heu : EqOn u v U := fun z hz => max_eq_left (hvb z hz).1
  have huc : ContinuousOn u U := hvc.sup continuousOn_const
  have huray : HasPenaltyRay p A Q (ψ l) k u G := by
    intro T hT
    have hae : v =ᵐ[volume.restrict (spaceTimeCylinder d.domain.carrier d.bottom T)] u :=
      (ae_restrict_mem (d.domain.isOpen.prod isOpen_Ioo).measurableSet).mono fun _ hz =>
        (heu ⟨hz.1, hz.2.1⟩).symm
    exact Internal.penalty_slab_congr (ν := ν) (Λ := Λ) (hv T hT) hae .rfl
      (hae.mono fun z hz => by rw [penaltySource, penaltySource, hz])
  let f := penaltySource k (ψ l).function u
  have hf₀ (z : Space n × ℝ) : 0 ≤ f z :=
    mul_nonneg (Nat.cast_nonneg k.val) (le_max_right _ _)
  have hfc : ContinuousOn f U :=
    continuousOn_const.mul ((hψc.continuousOn.sub huc).sup continuousOn_const)
  have hf : MemLp f ∞ (volume.restrict U) := by
    apply memLp_top_of_bound (hfc.aestronglyMeasurable hU.measurableSet) ((k.val : ℝ) * d.height)
    exact Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (hf₀ z)]
      exact mul_le_mul_of_nonneg_left
        (max_le ((sub_le_self _ (le_max_right _ _)).trans (hψa z)) d.height_pos.le)
        (Nat.cast_nonneg k.val)
  have hRiesz := Internal.penaltyRayRieszMeasureWith p (ν := ν) (Λ := Λ) A Q d.height
    d.height_pos.le (ψ l) hψc hψa k u G huray huc (fun _ _ => le_max_right _ _)
  refine ⟨u, G, huray, ?_, fun z hz => heu hz ▸ hvb z hz, ?_, fun z _ => hf₀ z,
    fun T hT => (huray T hT).1.1.source_memLp, ?_, ?_⟩
  · intro T hT
    obtain ⟨hc, hb, hs⟩ := hclosed T hT
    refine ⟨hc.sup continuousOn_const, fun x hx => ?_, fun x hx t ht => ?_⟩
    · change max (v (x, Q.bottom)) 0 = 0
      rw [hb x hx, max_self]
    · change max (v (x, t)) 0 = 0
      rw [hs x hx t ht, max_self]
  · refine ⟨{ hRiesz.1 with source_memLp := hf }, fun φ => ?_⟩
    rw [hRiesz.2.2.2 φ]
    let ρ : Measure U := volume.comap Subtype.val
    have hfcont : Continuous fun z : U => f z.val := hfc.domRestrict
    change (∫ z : U, φ.val z.val ∂(ρ.withDensity fun z => ENNReal.ofReal (f z.val))) =
      ∫ z in U, f z * φ.val z
    rw [integral_withDensity_eq_integral_toReal_smul hfcont.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hf₀ _), smul_eq_mul]
    exact integral_subtype_comap hU.measurableSet (fun z => f z * φ.val z)
  · apply closure_minimal _ isClosed_closure
    intro z hz
    by_contra hzs
    apply hz
    change (k.val : ℝ) * max ((ψ l).function z - u z) 0 = 0
    rw [image_eq_zero_of_notMem_tsupport hzs,
      max_eq_right (sub_nonpos.mpr (le_max_right _ _)), mul_zero]
  · let τ := (-4 - ε) * receptionTime p r q
    have hτ : d.bottom < τ := by
      rcases hd with ⟨_, hbottom, _, _⟩
      have hs : 0 < receptionTime p r q :=
        mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
      rw [hbottom]
      exact mul_lt_mul_of_pos_right (by linarith only [hε₁]) hs
    have hstart : ∀ z ∈ tsupport (ψ l).function, τ ≤ z.2 :=
      fun z hz => (hN l (hψN hz)).2.1
    have hzero := Internal.penalty_zero_on_source_free_start hn p hp ν Λ ν₁ A Q d.height
      d.height_pos.le (ψ l) hψc hψa hψQ hτ hstart k u G huray huc
    exact fun z hz hzt => hzero ⟨hz.1, hz.2, hzt⟩

set_option linter.unusedVariables false in
/-- The common source-free modulus upgrades the almost-everywhere outer limit
to locally uniform convergence. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionSourceFreeCompactness {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : PParabolic.Coefficient.CapacityDatum n)
    (ψ : ℕ → ObstacleDatum d.domain d.bottom) (N : ℕ → Set (Space n × ℝ))
    (hψ : IsOuterObstacleFamily d ψ N) (v : ℕ → Space n × ℝ → ℝ)
    (μ : ℕ → Measure (continuation d.domain d.bottom))
    (hv : ∀ l, IsObstaclePotential p A d.toReferenceCylinder (ψ l) (v l) ∧
      IsRieszMeasure p A _ (v l) (μ l))
    (V : Set (Space n × ℝ)) (hV : IsOpen V ∧ V ⊆ continuation d.domain d.bottom \ N 0)
    (w : Space n × ℝ → ℝ)
    (hw : ∀ z : continuation d.domain d.bottom,
      w z.val = PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A (d) z)
    (hvC : ∀ l, ContinuousOn (v l) V)
    (hb : ∀ l z, z ∈ V → v l z ∈ Icc 0 d.height)
    (hhom : ∀ l, _root_.PParabolic.Coefficient.IsWeakSolution p A V (v l))
    (hlim : ∀ᵐ z ∂volume.restrict V, Tendsto (fun l => v l z) atTop (𝓝 (w z))) :
    TendstoLocallyUniformlyOn v w atTop V := by
  have hKN : d.compactSet ⊆ N 0 := (hψ.2.2.1 0).2.1.trans interior_subset
  have hVK : V ⊆ continuation d.domain d.bottom \ d.compactSet :=
    hV.2.trans (sdiff_subset_sdiff_right hKN)
  obtain ⟨u, _, hu, _, _, _, huc⟩ := Internal.compactBalayageOffSupport hn p hp ν Λ ν₁ A d
  have hueq := (compactPotential_characterization hn p hp ν Λ ν₁ A d _).mp hu
  have hwc : ContinuousOn w V :=
    (huc.mono hVK).congr fun z hz =>
      (hw ⟨z, (hVK hz).1⟩).trans (congrFun hueq ⟨z, (hVK hz).1⟩).symm
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε x hx
  let e := ε / 4
  have he : 0 < e := by dsimp [e]; positivity
  have hnear : V ∩ w ⁻¹' Metric.ball (w x) e ∈ 𝓝 x :=
    inter_mem (hV.1.mem_nhds hx)
      (((hwc x hx).continuousAt (hV.1.mem_nhds hx)).preimage_mem_nhds
        (Metric.ball_mem_nhds _ he))
  obtain ⟨R, hR, hnearR⟩ := Metric.mem_nhds_iff.mp hnear
  let K := Metric.closedBall x (R / 2)
  have hKR : K ⊆ Metric.ball x R := Metric.closedBall_subset_ball (half_lt_self hR)
  have hKV : K ⊆ V := fun z hz => (hnearR (hKR hz)).1
  obtain ⟨δ, hδ, hmod⟩ := sourceFreeFamilyModulus hn p hp ν Λ ν₁ d.height V K
    hV.1 (isCompact_closedBall _ _) hKV e he
  have hlmod (l : ℕ) {y z} (hy : y ∈ K) (hz : z ∈ K) (hdist : dist y z < δ) :
      dist (v l y) (v l z) ≤ e := by
    obtain ⟨v', hv'c, hv'eq, hv'mod⟩ := hmod A (v l) (hhom l)
      ((ae_restrict_mem hV.1.measurableSet).mono (hb l))
    have heq := Measure.eqOn_open_of_ae_eq hv'eq hV.1 hv'c (hvC l)
    rw [← heq (hKV hy), ← heq (hKV hz)]
    exact hv'mod y hy z hz hdist
  let B := Metric.ball x (min (R / 2) (δ / 2))
  have hB : B ∈ 𝓝 x := Metric.ball_mem_nhds _ (lt_min (half_pos hR) (half_pos hδ))
  have hBK : B ⊆ K :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans Metric.ball_subset_closedBall
  obtain ⟨y, hy, hyl⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (Metric.isOpen_ball.measure_ne_zero volume ⟨x, mem_of_mem_nhds hB⟩)
    (ae_restrict_of_ae_restrict_of_subset (hBK.trans hKV) hlim)
  refine ⟨B, nhdsWithin_le_nhds hB, ?_⟩
  filter_upwards [hyl.eventually (Metric.ball_mem_nhds _ he)] with l hl z hz
  have hdist : dist y z < δ := by
    have hyx := (Metric.mem_ball.mp hy).trans_le (min_le_right (R / 2) (δ / 2))
    have hzx := (Metric.mem_ball.mp hz).trans_le (min_le_right (R / 2) (δ / 2))
    linarith only [hyx, hzx, dist_triangle_right y z x]
  have hwz := Metric.mem_ball.mp (hnearR (hKR (hBK hz))).2
  have hwy := Metric.mem_ball.mp (hnearR (hKR (hBK hy))).2
  have hww := dist_triangle_right (w z) (w y) (w x)
  have hvv := hlmod l (hBK hy) (hBK hz) hdist
  have htriangle := dist_triangle4 (w z) (w y) (v l y) (v l z)
  have hly := Metric.mem_ball.mp hl
  rw [dist_comm (w y) (v l y)] at htriangle
  dsimp only [e] at hwz hwy hvv hly
  linarith only [htriangle, hww, hwz, hwy, hvv, hly]

open FunctionSpaces FunctionSpaces.Evolution FunctionSpaces.Internal

set_option linter.unusedVariables false in
/-- Smooth cutoffs with the quantitative spatial and time margins of the source box. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionSourceCutoffs {n : ℕ} (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1/4)
    : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ < ε ∧ ∀ r s : ℝ, 0 < r → 0 < s → ∃ (φ : Space n → ℝ) (ζ : ℝ → ℝ), ContDiff
    ℝ (⊤ : ℕ∞) φ ∧ ContDiff ℝ (⊤ : ℕ∞) ζ ∧ (∀ x, φ x ∈ Icc 0 1) ∧ (∀ t, ζ t ∈ Icc 0 1) ∧ tsupport φ ⊆
    euclideanBall (2*r) ∧ HasCompactSupport φ ∧ (∀ x ∈ euclideanBall (3*r/2), φ x = 1) ∧ (∀ x,
    ‖smoothSpatialGradient φ x‖ ≤ C / r) ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ interior (donorTimes s ε) ∧ (∀ t
    ∈ Icc ((-4-ε)*s) ((-2+ε)*s), ζ t = 1) ∧ (∀ t, |deriv ζ t| ≤ C / s) ∧ tsupport (smoothSpatialGradient φ) ⊆
    {x | 3*r/2 ≤ spatialLength x ∧ spatialLength x ≤ (2-δ)*r} ∧ tsupport ζ ⊆ Icc ((-4-2*ε+δ)*s) ((-2+2*ε-δ)*s)
    ∧ (∀ z ∈ outerSourceBox (n := n) r s ε, φ z.1 * ζ z.2 = 1) ∧ (∀ z ∈ (tsupport (smoothSpatialGradient φ) ×ˢ
    tsupport ζ), ∀ w ∈ outerSourceBox r s ε, δ * r ≤ spatialLength (z.1 - w.1) ∨ δ * s ≤ |z.2 - w.2|) := by
  obtain ⟨K, hK, hcut⟩ := Propagation.exists_nested_ball_cutoffs
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε₀
  have hδε : δ < ε := by dsimp [δ]; linarith
  have hδ₁ : δ < 1 / 4 := hδε.trans hε₁
  let a := -4 - 2 * ε + δ
  let b := -2 + 2 * ε - δ
  obtain ⟨η, hη, hcη, hsη, hη01, hηone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff
      (isCompact_Icc (a := -4 - ε) (b := -2 + ε))
      (isOpen_Ioo (a := a) (b := b))
      (show Icc (-4 - ε) (-2 + ε) ⊆ Ioo a b from
        fun _ hx => ⟨(show a < -4 - ε by dsimp [a]; linarith).trans_le hx.1,
          hx.2.trans_lt (show -2 + ε < b by dsimp [b]; linarith)⟩)
  obtain ⟨M, hM⟩ := (hcη.deriv).exists_bound_of_continuous (hη.continuous_deriv (by simp))
  refine ⟨4 * K + |M|, δ, by positivity, hδ, hδε, ?_⟩
  intro r s hr hs
  have hgap : r / 4 ≤ (2 - δ) * r - 3 * r / 2 := by nlinarith [mul_pos (sub_pos.mpr hδ₁) hr]
  have houter : (2 - δ) * r < 2 * r := by nlinarith [mul_pos hδ hr]
  obtain ⟨φ, hφ, hcφ, hsφ, hφ01, hφone, hgφ⟩ :=
    hcut (0 : Space n) (show 0 < 3 * r / 2 by positivity)
      (show 3 * r / 2 < (2 - δ) * r by linarith)
  have hball (R : ℝ) : quantitativePhysicalBall (0 : Space n) R = euclideanBall R := by
    ext x
    simp [quantitativePhysicalBall, euclideanBall]
  rw [hball] at hsφ hφone
  let e : ℝ ≃ₜ ℝ := (Homeomorph.mulLeft₀ s hs.ne').symm
  have he (t : ℝ) : e t = t / s := by
    change s⁻¹ * t = t / s
    ring
  let ζ := η ∘ e
  have hζd : ContDiff ℝ (⊤ : ℕ∞) ζ := by
    have he' : (e : ℝ → ℝ) = fun t => t / s := funext he
    exact hη.comp (he' ▸ contDiff_id.div_const s)
  have hsζ : tsupport ζ ⊆ Icc (a * s) (b * s) := by
    change tsupport (η ∘ e) ⊆ _
    rw [tsupport_comp_eq_preimage]
    intro t ht
    have hh := hsη ht
    rw [mem_Ioo, he, lt_div_iff₀ hs, div_lt_iff₀ hs] at hh
    exact ⟨hh.1.le, hh.2.le⟩
  have hζone (t : ℝ) (ht : t ∈ Icc ((-4 - ε) * s) ((-2 + ε) * s)) : ζ t = 1 := by
    apply subset_of_mem_nhdsSet hηone
    rw [mem_Icc, he, le_div_iff₀ hs, div_le_iff₀ hs]
    exact ht
  have hgrad : tsupport (smoothSpatialGradient φ) ⊆
      {x | 3 * r / 2 ≤ spatialLength x ∧ spatialLength x ≤ (2 - δ) * r} := by
    refine closure_minimal ?_ ((isClosed_le continuous_const Analysis.continuous_spatialLength).inter
      (isClosed_le Analysis.continuous_spatialLength continuous_const))
    intro x hx
    refine ⟨?_, ?_⟩
    · by_contra! h
      have hnear : ∀ᶠ y in 𝓝 x, y ∈ euclideanBall (3 * r / 2) :=
        (Analysis.isOpen_euclideanBall _).mem_nhds h
      exact hx (Regularity.Internal.LocalEnergy.Singular.smoothSpatialGradient_eq_zero_of_eventually_const
        (hnear.mono (hφone · ·)))
    · by_contra! h
      have hout : x ∉ tsupport φ := fun hx' => (not_lt_of_ge h.le) (hsφ hx')
      have hnear : ∀ᶠ y in 𝓝 x, y ∉ tsupport φ :=
        (isClosed_tsupport (f := φ)).isOpen_compl.mem_nhds hout
      exact hx (Regularity.Internal.LocalEnergy.Singular.smoothSpatialGradient_eq_zero_of_eventually_const
        (hnear.mono (fun _ hy => image_eq_zero_of_notMem_tsupport hy)))
  refine ⟨φ, ζ, hφ, hζd, hφ01, fun t => hη01 (e t), ?_, hcφ, hφone,
    ?_, hcη.comp_homeomorph e, ?_, hζone, ?_, hgrad, hsζ, ?_, ?_⟩
  · exact fun x hx => (show spatialLength x < (2 - δ) * r from hsφ hx).trans houter
  · intro x
    exact (hgφ x).trans (calc
      K / ((2 - δ) * r - 3 * r / 2) ≤ K / (r / 4) :=
        div_le_div_of_nonneg_left hK.le (by positivity) hgap
      _ = (4 * K) / r := by ring
      _ ≤ (4 * K + |M|) / r := div_le_div_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _)) hr.le)
  · intro t ht
    rw [donorTimes, interior_Icc]
    exact ⟨(mul_lt_mul_of_pos_right (show -4 - 2 * ε < a by dsimp [a]; linarith) hs).trans_le (hsζ ht).1,
      (hsζ ht).2.trans_lt (mul_lt_mul_of_pos_right (show b < -2 + 2 * ε by dsimp [b]; linarith) hs)⟩
  · intro t
    have he' : (e : ℝ → ℝ) = fun t => t / s := funext he
    have hd : deriv (η ∘ fun x => x / s) t = deriv η (t / s) * (1 / s) :=
      ((hη.differentiable (by simp) (t / s)).hasDerivAt.comp t
        ((hasDerivAt_id t).div_const s)).deriv
    change |deriv (η ∘ e) t| ≤ _
    rw [he', hd, abs_mul, one_div, abs_of_nonneg (inv_nonneg.mpr hs.le), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      ((show |deriv η (t / s)| ≤ M from by simpa only [Real.norm_eq_abs] using hM (t / s)).trans
        (by linarith [le_abs_self M])) hs.le
  · intro z hz
    have hz' : spatialLength z.1 ≤ (1 + ε) * r :=
      closure_minimal (fun _ hx => (show spatialLength _ < _ from hx).le)
        (isClosed_le Analysis.continuous_spatialLength continuous_const) hz.1
    have hrad : (1 + ε) * r < 3 * r / 2 := by nlinarith [mul_pos (sub_pos.mpr hε₁) hr]
    rw [hφone _ (hz'.trans_lt hrad), hζone _ hz.2, one_mul]
  · intro z hz w hw
    left
    have hw' : spatialLength w.1 ≤ (1 + ε) * r :=
      closure_minimal (fun _ hx => (show spatialLength _ < _ from hx).le)
        (isClosed_le Analysis.continuous_spatialLength continuous_const) hw.1
    have hz' := (hgrad hz.1).1
    have htri : spatialLength z.1 ≤ spatialLength (z.1 - w.1) + spatialLength w.1 := by
      simp only [Analysis.spatialLength_eq_norm]
      change ‖HilbertVec.ofVecL n z.1‖ ≤ ‖HilbertVec.ofVecL n (z.1 - w.1)‖ + ‖HilbertVec.ofVecL n w.1‖
      rw [map_sub]
      exact norm_le_norm_sub_add _ _
    nlinarith [mul_pos (sub_pos.mpr hδ₁) hr, mul_pos (sub_pos.mpr hε₁) hr]

set_option linter.unusedVariables false in
/-- At fixed outer obstacle, convergence on compact tests gives convergence of reaction masses. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionFixedOuterMass {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp :
    IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ
    (wienerMonotonicityConstant p ν₁) A] (d : PParabolic.Coefficient.CapacityDatum n) (ψ : ℕ → ObstacleDatum
    d.domain d.bottom) (N : ℕ → Set (Space n × ℝ)) (hψ : IsOuterObstacleFamily d ψ N) (l : ℕ) (u :
    PositiveIndex → Space n × ℝ → ℝ) (G : PositiveIndex → Space n × ℝ → HilbertVec n) (v : Space n × ℝ → ℝ) (μ
    : Measure (continuation d.domain d.bottom)) (hv : IsObstaclePotential p A d.toReferenceCylinder (ψ l) v ∧
    IsRieszMeasure p A _ v μ) (hu : ∀ k, HasPenaltyRay p A d.toReferenceCylinder (ψ l) k (u k) (G k)) (hconv :
    ConvergesOnCompactTests atTop (fun k => penaltyMeasure d.toReferenceCylinder (penaltySource k (ψ
    l).function (u k))) μ) (hcommon : ∀ k, (penaltyMeasure d.toReferenceCylinder (penaltySource k (ψ
    l).function (u k))).support ⊆ Subtype.val ⁻¹' N l) : Tendsto (fun k => ∫ z in continuation d.domain
    d.bottom, penaltySource k (ψ l).function (u k) z) atTop (𝓝 ((μ (Subtype.val ⁻¹' cylinder
    d.toReferenceCylinder)).toReal)) ∧ μ.support ⊆ Subtype.val ⁻¹' N l := by
  let Q := d.toReferenceCylinder
  let U := continuation d.domain d.bottom
  have hU : IsOpen U := isOpen_continuation _ _
  let f (k : PositiveIndex) := penaltySource k (ψ l).function (u k)
  let m (k : PositiveIndex) := penaltyMeasure Q (f k)
  have h₀ (k : PositiveIndex) (z : Space n × ℝ) : 0 ≤ f k z :=
    mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  have hm_apply (k : PositiveIndex) (K : Set U) (hK : MeasurableSet K) :
      m k K = ∫⁻ z in Subtype.val '' K, ENNReal.ofReal (f k z) := by
    change ((volume.comap Subtype.val).withDensity (fun z : U => ENNReal.ofReal (f k z.val))) K = _
    rw [withDensity_apply _ hK]
    exact setLIntegral_subtype hU.measurableSet K (fun z => ENNReal.ofReal (f k z))
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let hlocal (k : PositiveIndex) : IsFiniteMeasureOnCompacts (m k) := by
    constructor
    intro K hK
    obtain ⟨M, hM⟩ := (hK.image (continuous_snd.comp continuous_subtype_val)).bddAbove
    let T := max d.bottom M + 1
    have hT : d.bottom < T := (le_max_left _ _).trans_lt (lt_add_one _)
    let S := spaceTimeCylinder d.domain.carrier d.bottom T
    have hKS : Subtype.val '' K ⊆ S := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z.property.1, z.property.2,
        (hM ⟨z, hz, rfl⟩).trans_lt ((le_max_right _ _).trans_lt (lt_add_one _))⟩
    let : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr
      (d.domain.isBounded.prod (Metric.isBounded_Ioo _ _)).measure_lt_top.ne
    have hf : MemLp (f k) ∞ (volume.restrict S) := (hu k T hT).1.1.source_memLp
    rw [hm_apply k K hK.measurableSet]
    refine (lintegral_mono' (Measure.restrict_mono_set _ hKS) le_rfl).trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrable le_top) (ae_of_all _ (h₀ k))]
    exact ENNReal.ofReal_lt_top
  let : ∀ j, IsLocallyFiniteMeasure (m (Internal.positiveIndexIso j)) := fun j => by
    let := hlocal (Internal.positiveIndexIso j)
    infer_instance
  let : ∀ j, (m (Internal.positiveIndexIso j)).Regular := fun j => inferInstance
  obtain ⟨H, hμ⟩ := hv.2
  let : IsLocallyFiniteMeasure μ := hμ.2.1
  let : μ.Regular := hμ.2.2.1
  have hNQ : N l ⊆ cylinder Q := (hψ.2.2.1 l).2.2.1
  let S : Set U := Subtype.val ⁻¹' N l
  have hS : IsCompact S :=
    Topology.IsEmbedding.subtypeVal.isCompact_preimage' (hψ.2.2.1 l).1
      (by simpa only [Subtype.range_coe] using hNQ.trans (cylinder_subset_continuation Q))
  obtain ⟨hsupp, _, _, hfinite, htotal, _⟩ :=
    common_compact_support_mass_limit U hU (fun j => m (Internal.positiveIndexIso j)) μ S hS
      (fun j => hcommon (Internal.positiveIndexIso j))
      (fun φ => (hconv (restrictSmoothTest φ) (restrictSmoothTest φ).continuous
        (restrictSmoothTest φ).hasCompactSupport).comp Internal.positiveIndexIso.tendsto_atTop)
  have hm_univ (k : PositiveIndex) :
      (m k univ).toReal = ∫ z in U, f k z := by
    rw [hm_apply k univ MeasurableSet.univ, Set.image_univ, Subtype.range_coe]
    have hfm : AEStronglyMeasurable (f k) (volume.restrict U) := by
      rw [show U = continuation d.domain d.bottom from rfl, ← Internal.penalty_slab_cover,
        aestronglyMeasurable_iUnion_iff]
      exact fun j => (hu k (d.bottom + (j : ℝ) + 1)
        (by linarith [Nat.cast_nonneg (α := ℝ) j])).1.1.source_memLp.aestronglyMeasurable
    exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (h₀ k)) hfm).symm
  have hμ_univ := mass_eq_univ_of_support μ (hsupp.trans (preimage_mono hNQ))
  have hmass := ((ENNReal.tendsto_toReal hfinite.ne).comp htotal).comp
    Internal.positiveIndexIso.symm.tendsto_atTop
  refine ⟨?_, hsupp⟩
  simpa only [Function.comp_def, OrderIso.apply_symm_apply, hm_univ, ← hμ_univ] using hmass

set_option maxHeartbeats 800000 in
/-- Combine the two integrable slice pairings into the signed slice balance. -/
private theorem reception_slab_signed_balance {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A] (D : ReferenceDomain n) {t T : ℝ}
    {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier t T) u G f)
    (htrace : HasZeroLateralProfile p D (Ioo t T) u G)
    (P : HPath D.carrier t T) (hP : ∀ᵐ τ ∂timeMeasure t T, IsIdentifiedSlice u P (Time.toClosed τ)) :
    ∃ d : Time t T → StrongDual ℝ (MixedGraph p D.isOpen),
      MemLp d p.dual.q (timeMeasure t T) ∧ HasPivotDerivative (sourceMixedInclusion p D.isOpen) P d ∧
        ∀ᵐ τ ∂timeMeasure t T, ∀ w : MixedGraph p D.isOpen,
          d τ w = ∫ x in D.carrier, f (x,τ.val) * w.val.snd x -
            inner ℝ (A (x,τ.val) (G (x,τ.val))) (w.val.fst.val.snd x) := by
  obtain ⟨d, hd, hder, heq⟩ :=
    @Internal.carrier_reaction_derivative n p ν Λ A ‹IsPStructure p ν Λ A› D
      t T u f G hu htrace P hP
  refine ⟨d, hd, hder, ?_⟩
  filter_upwards [heq] with τ haτ w
  obtain ⟨hiG, hif, he⟩ := haτ w
  exact he.trans (integral_sub hif hiG).symm

/-- Truncating a nonnegative initial slice to a subset gives ordered data. -/
private theorem reception_indicator_initial_order {n : ℕ} {D E : Set (Space n)} {t T : ℝ}
    (ht : t < T) (P V : HPath D t T)
    (hP : ∀ᵐ x ∂spatialMeasure D, 0 ≤ P (initialTime ht) x)
    (hV : ∀ᵐ x ∂spatialMeasure D,
      V (initialTime ht) x = E.indicator (P (initialTime ht) : Space n → ℝ) x) :
    Lp.posPart (V (initialTime ht) - P (initialTime ht)) = 0 := by
  apply Lp.ext
  filter_upwards [hP, hV, Lp.coeFn_posPart (V (initialTime ht) - P (initialTime ht)),
    Lp.coeFn_sub (V (initialTime ht)) (P (initialTime ht)),
    Lp.coeFn_zero ℝ 2 (spatialMeasure D)] with x hPx hx hpos hsub hzero
  rw [hpos, hsub, Pi.sub_apply, hzero, Pi.zero_apply, hx]
  by_cases hE : x ∈ E
  · rw [indicator_of_mem hE, sub_self, max_self]
  · rw [indicator_of_notMem hE, zero_sub, max_eq_right (neg_nonpos.mpr hPx)]

set_option maxHeartbeats 800000 in
set_option linter.unusedVariables false in
/-- The restricted donor and the homogeneous restart have ordered initial data and admissible comparison tests. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionSingularComparisonCarrier {n : ℕ} (hn : 2 ≤ n) (p :
    Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A :
    StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (ε : ℝ) (hε₀ : 0 < ε)
    (hε₁ : ε < 1/4) (L r q : ℝ) (hL : L = 9 * Real.sqrt n) (hr : 0 < r) (hq : 0 < q) (d :
    PParabolic.Coefficient.CapacityDatum n) (hd : IsReceptionDatum p L r q d) (u : Space n × ℝ → ℝ) (G : Space
    n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ) (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation d.domain d.bottom)
    u G (f)) (hb : ∀ z ∈ continuation d.domain d.bottom, u z ∈ Icc 0 d.height) (hf : ∀ᵐ z ∂volume.restrict
    (continuation d.domain d.bottom), 0 ≤ f z) (hsupp : tsupport f ⊆ outerSourceBox (n := n) r (receptionTime
    p r q) ε) (hc : ∀ T, d.bottom < T → HasClosedZeroValues d.domain d.bottom T u) (t T : ℝ) (ht : t ∈
    donorTimes (receptionTime p r q) ε) (hT : t < T) (hfb : MemLp f ∞ (volume.restrict (spaceTimeCylinder
    d.domain.carrier t T))) (huTrace : HasZeroLateralProfile p d.domain (Ioo t T) u G) (v : Space n × ℝ → ℝ)
    (J : Space n × ℝ → HilbertVec n) (hv : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation d.domain t) v J (0) ∧
    ContinuousOn v (continuation d.domain t) ∧ (∀ z ∈ continuation d.domain t, v z ∈ Icc 0 d.height) ∧ (∀ T, t
    < T → HasZeroLateralProfile p d.domain (Ioo t T) v J) ∧ (∀ T (hT : t < T), ∃ W :
    PParabolic.Coefficient.Internal.CorrectionSlab p d.domain.isOpen t T, W.Solves A 0 0 ∧ (∀ᵐ z
    ∂volume.restrict (spaceTimeCylinder d.domain.carrier t T), W.gradient z = J z) ∧ (∀ τ : ClosedTime t T,
    IsIdentifiedSlice v W.path τ) ∧ (∀ᵐ x ∂spatialMeasure d.domain.carrier, W.path (initialTime hT) x =
    (euclideanBall (2*r)).indicator (fun y => u (y,t)) x))) (P V : HPath d.domain.carrier t T) (hP : ∀ᵐ τ
    ∂timeMeasure t T, IsIdentifiedSlice u P (Time.toClosed τ)) (hV : ∀ᵐ τ ∂timeMeasure t T, IsIdentifiedSlice
    v V (Time.toClosed τ)) (hPt : IsIdentifiedSlice u P (initialTime hT)) : (∃ derivP : Time t T → StrongDual
    ℝ (MixedGraph p d.domain.isOpen), MemLp derivP p.dual.q (timeMeasure t T) ∧ HasPivotDerivative
    (_root_.PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p d.domain.isOpen) P derivP ∧ (∀ᵐ τ
    ∂timeMeasure t T, ∀ (w : MixedGraph p d.domain.isOpen), derivP τ w = ∫ x in d.domain.carrier, (f)
    (x,τ.val) * w.val.snd x - inner ℝ (A (x,τ.val) (G (x,τ.val))) (w.val.fst.val.snd x))) ∧ (∃ derivP : Time t
    T → StrongDual ℝ (MixedGraph p d.domain.isOpen), MemLp derivP p.dual.q (timeMeasure t T) ∧
    HasPivotDerivative (_root_.PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p d.domain.isOpen) V
    derivP ∧ (∀ᵐ τ ∂timeMeasure t T, ∀ (w : MixedGraph p d.domain.isOpen), derivP τ w = ∫ x in
    d.domain.carrier, ((0 : Space n × ℝ → ℝ)) (x,τ.val) * w.val.snd x - inner ℝ (A (x,τ.val) (J (x,τ.val)))
    (w.val.fst.val.snd x))) ∧ (∀ᵐ x ∂spatialMeasure d.domain.carrier, V (initialTime hT) x = (euclideanBall
    (2*r)).indicator (P (initialTime hT) : Space n → ℝ) x) ∧ Lp.posPart (V (initialTime hT) - P (initialTime
    hT)) = 0 ∧ ∃ w : Time t T → MixedGraph p d.domain.isOpen, MemLp w p.q (timeMeasure t T) ∧ (∀ᵐ τ
    ∂timeMeasure t T, FunctionSpaces.Internal.sourceMixedInclusion p d.domain.isOpen (w τ) = Lp.posPart (V
    (Time.toClosed τ) - P (Time.toClosed τ))) ∧ ∀ᵐ τ ∂timeMeasure t T, ∫ x in d.domain.carrier, -f (x,τ.val) *
    (w τ).val.snd x ≤ 0 := by
  have hs : 0 < receptionTime p r q :=
    mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  have hbt : d.bottom < t := by
    have htime : (-4 - 2 * ε) * receptionTime p r q ≤ t := ht.1
    rw [hd.2.1]
    exact (mul_lt_mul_of_pos_right (by linarith only [hε₁] : -5 < -4 - 2 * ε) hs).trans_le htime
  let D := d.domain
  let S := spaceTimeCylinder D.carrier t T
  have hS : IsOpen S := D.isOpen.prod isOpen_Ioo
  have hSu : S ⊆ continuation D d.bottom :=
    fun _ hz => ⟨hz.1, hbt.trans hz.2.1⟩
  have hSv : S ⊆ continuation D t := fun _ hz => ⟨hz.1, hz.2.1⟩
  have huS : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A S u G f := hu.restrict hS hSu
  have hvS : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A S v J 0 := hv.1.restrict hS hSv
  have hvTrace : HasZeroLateralProfile p D (Ioo t T) v J := hv.2.2.2.1 T hT
  refine ⟨reception_slab_signed_balance p (ν := ν) (Λ := Λ) A D huS huTrace P hP,
    reception_slab_signed_balance p (ν := ν) (Λ := Λ) A D hvS hvTrace V hV, ?_⟩
  obtain ⟨W, _, _, hW, hWinit⟩ := hv.2.2.2.2 T hT
  have hVW : V = W.path :=
    Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw hT V W.path
      (hV.mono fun _ h => h.symm) (ae_of_all _ fun τ => (hW (Time.toClosed τ)).symm)
  have hinit : ∀ᵐ x ∂spatialMeasure D.carrier,
      V (initialTime hT) x = (euclideanBall (2*r)).indicator (P (initialTime hT) : Space n → ℝ) x := by
    rw [hVW]
    filter_upwards [hWinit, hPt] with x hx hPx
    rw [hx]
    by_cases hball : x ∈ euclideanBall (2*r)
    · rw [indicator_of_mem hball, indicator_of_mem hball]
      exact hPx
    · rw [indicator_of_notMem hball, indicator_of_notMem hball]
  have hP₀ : ∀ᵐ x ∂spatialMeasure D.carrier, 0 ≤ P (initialTime hT) x := by
    filter_upwards [hPt, ae_restrict_mem D.isOpen.measurableSet] with x hx hxD
    exact hx ▸ (hb (x,t) ⟨hxD, hbt⟩).1
  obtain ⟨Zu, hZu, hZuP, _⟩ := Internal.carrier_mixed_profile p D (P := P) huTrace hP
  obtain ⟨Zv, hZv, hZvV, _⟩ := Internal.carrier_mixed_profile p D (P := V) hvTrace hV
  obtain ⟨w, hw, hwEq⟩ := Internal.carrier_ordered_part p D (P := V) (V := P) hZv hZu hZvV hZuP
  have hfs : ∀ᵐ τ ∂timeMeasure t T, ∀ᵐ x ∂spatialMeasure D.carrier, 0 ≤ f (x, τ.val) := by
    have hf' := ae_mono (Measure.restrict_mono_set volume hSu) hf
    rw [← Internal.carrier_slab_measure] at hf'
    exact Internal.ae_time_space_of_prod (Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hf')
  refine ⟨hinit, reception_indicator_initial_order hT P V hP₀ hinit, w, hw, hwEq, ?_⟩
  filter_upwards [hwEq, hfs] with τ hwτ hfτ
  apply integral_nonpos_of_ae
  change (w τ).val.snd = _ at hwτ
  filter_upwards [hfτ, Lp.coeFn_posPart (V (Time.toClosed τ) - P (Time.toClosed τ))]
    with x hfx hx
  rw [hwτ, hx]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hfx) (le_max_right _ _)

/-- Local weak gradients on compactly contained cylinders give the full slab
gradient when the value and gradient already have the full slab integrability. -/
private theorem reception_full_slab_energy {n : ℕ} (p : Exponent) (D : ReferenceDomain n)
    (b T : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hG : Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (spaceTimeCylinder D.carrier b T) u G)
    (hu : MemLp u p.q (volume.restrict (spaceTimeCylinder D.carrier b T)))
    (hg : MemLp G p.q (volume.restrict (spaceTimeCylinder D.carrier b T))) :
    Equation.LocalEnergy.Weak.HasEnergyOn p D.carrier b T u G := by
  let : LocallyCompactSpace D.carrier := D.isOpen.locallyCompactSpace
  let K := CompactExhaustion.choice D.carrier
  let E (j : ℕ) : Set (Space n) := Subtype.val '' interior (K j)
  have hopen (j : ℕ) : IsOpen (E j) := D.isOpen.isOpenMap_subtype_val _ isOpen_interior
  have hK (j : ℕ) : IsCompact ((Subtype.val : D.carrier → Space n) '' K j) :=
    (K.isCompact j).image continuous_subtype_val
  have hcl (j : ℕ) : closure (E j) ⊆ Subtype.val '' K j :=
    closure_minimal (image_mono interior_subset) (hK j).isClosed
  have hEc (j : ℕ) : IsCompact (closure (E j)) :=
    (hK j).of_isClosed_subset isClosed_closure (hcl j)
  have hED (j : ℕ) : closure (E j) ⊆ D.carrier := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := hcl j hx
    exact y.property
  have hgrad (j : ℕ) (a c : ℚ) :
      ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ioo (a : ℝ) (c : ℝ) →
        b < (a : ℝ) → (c : ℝ) < T →
          HasWeakGradientOn (E j) (fun x => u (x,τ)) (fun x i => G (x,τ) i) := by
    by_cases h : b < (a : ℝ) ∧ (a : ℝ) < (c : ℝ) ∧ (c : ℝ) < T
    · have hclosure :
          closure (spaceTimeCylinder (E j) (a : ℝ) (c : ℝ)) = closure (E j) ×ˢ Icc (a : ℝ) (c : ℝ) := by
        rw [spaceTimeCylinder, closure_prod_eq, closure_Ioo h.2.1.ne]
      have henergy := hG.2 (E j) (hopen j) (a : ℝ) (c : ℝ) h.2.1
        (hclosure ▸ (hEc j).prod isCompact_Icc)
        (hclosure ▸ fun _ hz => ⟨hED j hz.1, h.1.trans_le hz.2.1, hz.2.2.trans_lt h.2.2⟩)
      exact ((ae_restrict_iff' measurableSet_Ioo).mp henergy.weakGradient).mono
        (fun _ hτ hmem _ _ => hτ hmem)
    · exact ae_of_all _ fun _ hτ ha hc => (h ⟨ha, hτ.1.trans hτ.2, hc⟩).elim
  have hall : ∀ᵐ τ ∂(volume : Measure ℝ), ∀ (j : ℕ) (a c : ℚ),
      τ ∈ Ioo (a : ℝ) (c : ℝ) → b < (a : ℝ) → (c : ℝ) < T →
        HasWeakGradientOn (E j) (fun x => u (x,τ)) (fun x i => G (x,τ) i) :=
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun a => ae_all_iff.mpr fun c => hgrad j a c
  rw [← Internal.carrier_slab_measure] at hu hg
  refine ⟨hu, hg, ?_⟩
  filter_upwards [ae_mono Measure.restrict_le_self hall, ae_restrict_mem measurableSet_Ioo]
    with τ hτ hmem
  obtain ⟨a, ha, haτ⟩ := exists_rat_btwn hmem.1
  obtain ⟨c, hτc, hc⟩ := exists_rat_btwn hmem.2
  intro i ψ hψ hcψ hsψ
  have hpre : IsCompact ((Subtype.val : D.carrier → Space n) ⁻¹' tsupport ψ) :=
    Topology.IsEmbedding.subtypeVal.isCompact_preimage' hcψ
      (by simpa only [Subtype.range_coe] using hsψ)
  obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact hpre
  have hsE : tsupport ψ ⊆ E (j + 1) := by
    intro x hx
    exact ⟨⟨x, hsψ hx⟩, K.subset_interior_succ j (hj hx), rfl⟩
  have hEL : E (j + 1) ⊆ D.carrier := subset_closure.trans (hED _)
  have hL : ∫ x in D.carrier, u (x,τ) * fderiv ℝ ψ x (basisVec i) =
      ∫ x in E (j + 1), u (x,τ) * fderiv ℝ ψ x (basisVec i) := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero D.isOpen.measurableSet hEL
    intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx.2 (hsE h)), zero_apply, mul_zero]
  have hR : ∫ x in D.carrier, G (x,τ) i * ψ x =
      ∫ x in E (j + 1), G (x,τ) i * ψ x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero D.isOpen.measurableSet hEL
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hsE h)), mul_zero]
  rw [hL, hR]
  exact hτ (j + 1) a c ⟨haτ, hτc⟩ ha hc i ψ hψ hcψ hsE

set_option maxHeartbeats 800000 in
set_option linter.unusedVariables false in
/-- The localized square test on the annular slab has the weighted time primitive. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionAnnularEnergyTest {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp :
    IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n) [IsWienerStructure p ν Λ
    (wienerMonotonicityConstant p ν₁) A] (D : ReferenceDomain n) (b T : ℝ) (hbt : b < T) (u : Space n × ℝ → ℝ)
    (G : Space n × ℝ → HilbertVec n) (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G (0))
    (P : HPath D.carrier b T) (hP : ∀ᵐ τ ∂timeMeasure b T, IsIdentifiedSlice u P (Time.toClosed τ)) (d : Time
    b T → StrongDual ℝ (MixedGraph p D.isOpen)) (hd : MemLp d p.dual.q (timeMeasure b T)) (hder :
    HasPivotDerivative (FunctionSpaces.Internal.sourceMixedInclusion p D.isOpen) P d) (hLp : MemLp u p.q
    (volume.restrict (spaceTimeCylinder D.carrier b T)) ∧ MemLp G p.q (volume.restrict (spaceTimeCylinder
    D.carrier b T))) (φ : Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) (hsφ :
    tsupport φ ⊆ D.carrier) (hφ₀ : ∀ x, φ x ∈ Icc 0 1) (ζ : ℝ → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hcζ :
    HasCompactSupport ζ) (hsζ : tsupport ζ ⊆ Ioo b T) : ∃ w : Time b T → MixedGraph p D.isOpen, MemLp w p.q
    (timeMeasure b T) ∧ (∀ᵐ τ ∂timeMeasure b T, ((w τ).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D.carrier]
    (fun x => φ x ^ p.val * P (Time.toClosed τ) x) ∧ ((w τ).val.fst.val.snd : Space n → HilbertVec n)
    =ᵐ[spatialMeasure D.carrier] (fun x => φ x ^ p.val • G (x,τ.val) + (P (Time.toClosed τ) x * p.val * φ x ^
    (p.val - 1)) • smoothSpatialGradient φ x)) ∧ (∫ τ, ζ τ.val * d τ (w τ) ∂timeMeasure b T) = -(1 / 2 : ℝ) *
    ∫ τ, deriv ζ τ.val * (∫ x in D.carrier, φ x ^ p.val * (P (Time.toClosed τ) x)^2) ∂timeMeasure b T := by
  obtain ⟨z, hz, hzs⟩ := Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile
    D.isOpen D.isBounded
    (reception_full_slab_energy p D b T u G hu.1.coherent hLp.1 hLp.2)
  let Z : Time b T → Sobolev p D.isOpen := fun τ => z τ.val
  have hZ : MemLp Z p.q (timeMeasure b T) :=
    Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff.mpr hz
  have hZs : ∀ᵐ τ ∂timeMeasure b T,
      ((Z τ).val.fst : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] P (Time.toClosed τ) ∧
      ((Z τ).val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier] fun x => G (x,τ.val) := by
    filter_upwards [Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hzs, hP]
      with τ hτ hPτ
    exact ⟨hτ.1.trans hPτ, hτ.2⟩
  let V := DirichletSpace hn p D.isOpen D.isBounded
  have hpE := IsWienerExponent.isEnergyExponent hn p hp
  let J := Legacy.DirichletSpace.toValueContinuousLinearMap
    (hn := hn) (ho := D.isOpen) (hb := D.isBounded) hpE
  let Incl : FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p D.isOpen D.isBounded :=
    ⟨J, fun v => DirichletSpace.toValueLp_ae hpE v⟩
  let F : V →L[ℝ] SobolevZero p D.isOpen := DirichletSpace.classContinuousLinearEquiv.toContinuousLinearMap
  let B : V →L[ℝ] MixedGraph p D.isOpen :=
    ((WithLp.prodContinuousLinearEquiv 1 ℝ _ _).symm.toContinuousLinearMap.comp (F.prod J)).codRestrict
      (MixedGraph p D.isOpen) (fun v => (Incl.value_ae v).symm)
  let de (τ : Time b T) := (d τ).comp B
  have hde : MemLp de p.dual.q (timeMeasure b T) := Internal.memLp_precomposeDual B hd
  have hweak : HasPivotDerivative J P de := by
    intro v θ hθ hcθ hsθ
    exact hder (B v) θ hθ hcθ hsθ
  let q := FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff p φ
  have hqC := FunctionSpaces.Internal.LocalEnergy.Spatial.contDiff_powerCutoff p hφ
  let wV (τ : Time b T) :=
    FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoffMultiplier hn p D.isOpen D.isBounded
      φ hφ hcφ hsφ (fun x => (hφ₀ x).1) (fun x => (hφ₀ x).2) (Z τ)
  have hwV : MemLp wV p.q (timeMeasure b T) :=
    (FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoffMultiplier hn p D.isOpen D.isBounded
      φ hφ hcφ hsφ (fun x => (hφ₀ x).1) (fun x => (hφ₀ x).2)).comp_memLp' hZ
  let w (τ : Time b T) := B (wV τ)
  have hwValue : ∀ᵐ τ ∂timeMeasure b T, ((w τ).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D.carrier]
      fun x => q x * P (Time.toClosed τ) x := by
    filter_upwards [hZs] with τ hτ
    refine (Incl.value_ae (wV τ)).trans ?_
    exact (Wiener.LocalEnergy.Spatial.powerCutoffMultiplier_value_ae (Z τ)).trans
      (hτ.1.mono fun x hx => congrArg (fun y : ℝ => q x * y) hx)
  have hwGrad : ∀ᵐ τ ∂timeMeasure b T,
      ((w τ).val.fst.val.snd : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier]
        fun x => φ x ^ p.val • G (x,τ.val) +
          (P (Time.toClosed τ) x * p.val * φ x ^ (p.val - 1)) • smoothSpatialGradient φ x := by
    filter_upwards [hZs] with τ hτ
    change ((wV τ).gradientLp : Space n → HilbertVec n) =ᵐ[_] _
    refine (Wiener.LocalEnergy.Spatial.powerCutoffMultiplier_gradient_ae (Z τ)).trans ?_
    filter_upwards [hτ.1, hτ.2] with x hx hGx
    rw [hx, hGx]
  let primitive : ℝ → ℝ := fun x => x ^ 2 / 2
  have hprim (x : ℝ) : HasDerivAt primitive x x := by
    have he : (2 : ℝ) * x / 2 = x := by ring
    have hd' : HasDerivAt primitive ((2 : ℝ) * x / 2) x := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (hasDerivAt_pow 2 x).div_const 2
    rwa [he] at hd'
  obtain ⟨E, _, _, hEac, hEae, hEder, _, hEend⟩ :=
    Wiener.LocalEnergy.Nonlinear.Time.source_primitiveEnergy_time_identity
      (G := fun x : ℝ => x) hbt Incl P hprim LipschitzWith.id monotone_id
      q hqC.continuous.measurable (fun x => Real.rpow_nonneg (hφ₀ x).1 _)
      (fun x => Real.rpow_le_one (hφ₀ x).1 (hφ₀ x).2 p.pos.le)
      hde hwV hweak hwValue
  let En (τ : ClosedTime b T) :=
    Regularity.Internal.LocalEnergy.Nonlinear.Time.primitiveEnergy q primitive (P τ)
  have hζac : AbsolutelyContinuousOnInterval ζ b T :=
    ((hζ.of_le (by simp) : ContDiff ℝ 1 ζ).contDiffOn).absolutelyContinuousOnInterval
  have htime := Wiener.LocalEnergy.Nonlinear.Time.source_AC_weighted_interval_product_rule
    hbt E En (fun τ => de τ (wV τ)) hEac hEae hEder hEend ζ hζac
    (initialTime hbt) (terminalTime hbt) hbt.le
  rw [timeSliceMeasure_initialTime_terminalTime] at htime
  have hζb : ζ b = 0 := image_eq_zero_of_notMem_tsupport (fun hb => (lt_irrefl b) (hsζ hb).1)
  have hζT : ζ T = 0 := image_eq_zero_of_notMem_tsupport (fun hT => (lt_irrefl T) (hsζ hT).2)
  have hprimEq (τ : ClosedTime b T) : En τ =
      (1 / 2 : ℝ) * ∫ x in D.carrier, φ x ^ p.val * (P τ x) ^ 2 := by
    change (∫ x in D.carrier, q x * primitive (P τ x)) = _
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by dsimp [primitive, q, FunctionSpaces.Internal.LocalEnergy.Spatial.powerCutoff]; ring
  have htimeRight :
      (∫ τ, deriv ζ τ.val * En (Time.toClosed τ) ∂timeMeasure b T) =
      (1 / 2 : ℝ) * ∫ τ, deriv ζ τ.val *
        (∫ x in D.carrier, φ x ^ p.val * (P (Time.toClosed τ) x) ^ 2) ∂timeMeasure b T := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro τ
    change deriv ζ τ.val * En (Time.toClosed τ) = _
    rw [hprimEq]
    ring
  refine ⟨w, B.comp_memLp' hwV, hwValue.and hwGrad, ?_⟩
  change (∫ τ, ζ τ.val * de τ (wV τ) ∂timeMeasure b T) = _
  rw [htime]
  change ζ T * En (terminalTime hbt) - ζ b * En (initialTime hbt) - _ = _
  rw [hζb, hζT, zero_mul, zero_mul, sub_self, zero_sub, htimeRight, neg_mul]

open FunctionSpaces (quantitativePhysicalBall)
open FunctionSpaces.Internal (isOpen_quantitativePhysicalBall isBounded_quantitativePhysicalBall)

/-- Spatial length varies by at most the physical distance from the center. -/
private theorem reception_spatial_distance {n : ℕ} (x y : Space n) :
    spatialLength x ≤ spatialLength y + spatialLength (x - y) ∧
    spatialLength y ≤ spatialLength x + spatialLength (x - y) := by
  have hx := dist_triangle (HilbertVec.ofVec x) (HilbertVec.ofVec y)
    (HilbertVec.ofVec (0 : Space n))
  have hy := dist_triangle (HilbertVec.ofVec y) (HilbertVec.ofVec x)
    (HilbertVec.ofVec (0 : Space n))
  rw [dist_comm (HilbertVec.ofVec y) (HilbertVec.ofVec x)] at hy
  simp only [Analysis.dist_ofVec_eq_spatialLength, sub_zero] at hx hy
  exact ⟨by linarith only [hx], by linarith only [hy]⟩

private theorem reception_mem_ball_center {n : ℕ} (x : Space n) {R : ℝ} (hR : 0 < R) :
    x ∈ quantitativePhysicalBall x R := by
  change spatialLength (x - x) < R
  rw [sub_self, Analysis.spatialLength_eq_norm]
  change ‖HilbertVec.ofVec (fun _ : Fin n => 0)‖ < R
  rwa [HilbertVec.ofVec_zero, norm_zero]

/-- On a fitted source-free open set, restriction preserves the designated gradient. -/
private theorem reception_restrict_source_free {n : ℕ} {p : Exponent} {A : StructureOperator n}
    {U W : Set (Space n × ℝ)} {u f : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U u G f) (hW : IsOpen W) (hWU : W ⊆ U \ tsupport f) :
    _root_.PParabolic.Coefficient.IsWeakSolutionWith p A W u G 0 := by
  have hv := hu.restrict hW (hWU.trans sdiff_subset)
  refine ⟨⟨hW, hv.1.localBochnerSobolev, hv.1.coherent, hv.1.integrableTests, MemLp.zero⟩, ?_⟩
  intro ψ
  rw [hv.2 ψ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hW.measurableSet] with z hz
  rw [image_eq_zero_of_notMem_tsupport (hWU hz).2]
  rfl

/-- Continuity of the actual representative on a bounded slab gives its strong L¹ trace. -/
private theorem reception_l1_trace {n : ℕ} {D : Set (Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) {u : Space n × ℝ → ℝ} {b c a : ℝ}
    (hbc : b ≤ c) (hu : ContinuousOn u (D ×ˢ Icc b c))
    (hb : ∀ z ∈ D ×ˢ Icc b c, u z ∈ Icc 0 a) :
    Tendsto (fun t => eLpNorm (fun x => u (x,t) - u (x,b)) 1 (volume.restrict D))
      (𝓝[Ioo b c] b) (𝓝 0) := by
  let μ := (volume : Measure (Space n)).restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  have hslice {t : ℝ} (ht : t ∈ Icc b c) :
      ContinuousOn (fun x => u (x,t)) D :=
    hu.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx, ht⟩)
  have hmeasure : ∀ᵐ x ∂μ, x ∈ D := ae_restrict_mem hD.measurableSet
  have hnorm {t : ℝ} (ht : t ∈ Icc b c) :
      ∀ᵐ x ∂μ, ‖u (x,t) - u (x,b)‖ ≤ a := by
    filter_upwards [hmeasure] with x hx
    have h₁ := hb (x,t) ⟨hx, ht⟩
    have h₂ := hb (x,b) ⟨hx, left_mem_Icc.mpr hbc⟩
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith only [h₁.1, h₂.2], by linarith only [h₁.2, h₂.1]⟩
  have hm {t : ℝ} (ht : t ∈ Icc b c) :
      AEStronglyMeasurable (fun x => u (x,t) - u (x,b)) μ :=
    ((hslice ht).sub (hslice (left_mem_Icc.mpr hbc))).aestronglyMeasurable hD.measurableSet
  have hI : Tendsto (fun t => ∫ x, ‖u (x,t) - u (x,b)‖ ∂μ) (𝓝[Ioo b c] b) (𝓝 0) := by
    rw [← integral_zero (α := Space n) (G := ℝ) (μ := μ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => a) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hm (Ioo_subset_Icc_self ht)).norm
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [hnorm (Ioo_subset_Icc_self ht)] with x hx
      simpa only [norm_norm] using hx
    · filter_upwards [hmeasure] with x hx
      have hy : Tendsto (fun t => u (x,t)) (𝓝[Ioo b c] b) (𝓝 (u (x,b))) :=
        (hu (x,b) ⟨hx, left_mem_Icc.mpr hbc⟩).comp
          ((continuous_const.prodMk continuous_id).continuousWithinAt)
          (fun _ ht => ⟨hx, Ioo_subset_Icc_self ht⟩)
      simpa only [sub_self, norm_zero] using (hy.sub (tendsto_const_nhds (x := u (x,b)))).norm
  have hlim := (ENNReal.continuous_ofReal.tendsto 0).comp hI
  rw [ENNReal.ofReal_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h := MemLp.of_bound (p := 1) (hm (Ioo_subset_Icc_self ht)) a
    (hnorm (Ioo_subset_Icc_self ht))
  simpa only [Function.comp_apply, ENNReal.toReal_one, one_div, inv_one, Real.rpow_one] using
    (h.eLpNorm_eq_integral_rpow_norm one_ne_zero ENNReal.one_ne_top).symm

/-- Intrinsic time divided by the radius power at a fixed relative scale. -/
private theorem reception_time_ratio {p : Exponent} {r q k l : ℝ}
    (hr : 0 < r) (hq : 0 < q) (hk : 0 < k) :
    (l * receptionTime p r q) / (k * r) ^ p.val =
      (l / k ^ p.val) * q ^ (2 - p.val) := by
  rw [receptionTime, Real.mul_rpow hk.le hr.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hk p.val), ne_of_gt (Real.rpow_pos_of_pos hr p.val)]

private theorem reception_singular_mass_scale {n : ℕ} {p : Exponent} {H l r q lambdaP : ℝ}
    (hH : 0 < H) (hl : 0 < l) (hr : 0 < r) (hq : 0 < q)
    (hLambda : 0 < lambdaP) (hLambdaEq : lambdaP = p.val - (n : ℝ) * (2 - p.val)) :
    (l * receptionTime p r q) ^ (-(n : ℝ) / lambdaP) * (H * q * r ^ n) ^ (p.val / lambdaP) =
      (l ^ (-(n : ℝ) / lambdaP) * H ^ (p.val / lambdaP)) * q := by
  let a := -(n : ℝ) / lambdaP
  let b := p.val / lambdaP
  have hqexp : (2 - p.val) * a + b = 1 := by
    dsimp only [a, b]
    field_simp [hLambda.ne']
    linarith only [hLambdaEq]
  have hrexp : p.val * a + (n : ℝ) * b = 0 := by
    dsimp only [a, b]
    ring
  change (l * receptionTime p r q) ^ a * (H * q * r ^ n) ^ b = _
  rw [receptionTime, Real.mul_rpow hl.le (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg hr.le _),
    Real.mul_rpow (mul_nonneg hH.le hq.le) (pow_nonneg hr.le _), Real.mul_rpow hH.le hq.le,
    ← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_mul hr.le, ← Real.rpow_mul hr.le]
  calc
    _ = (l ^ a * H ^ b) *
        ((q ^ ((2 - p.val) * a) * q ^ b) * (r ^ (p.val * a) * r ^ ((n : ℝ) * b))) := by ring
    _ = _ := by rw [← Real.rpow_add hq, ← Real.rpow_add hr, hqexp, hrexp,
      Real.rpow_one, Real.rpow_zero, mul_one]

/-- The two homogeneous upper estimates in a window of fixed intrinsic proportions. -/
private theorem reception_intrinsic_point_upper {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    {H k l : ℝ} (hH : 0 < H) (hk : 0 < k) (hl : 0 < l) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (x : Space n) (t r q a : ℝ), 0 < r → 0 < q →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      let R := k * r
      let T := l * receptionTime p r q
      let D := quantitativePhysicalBall x (2 * R)
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D (t - T) (t + T)) u G 0 →
      ContinuousOn u (D ×ˢ Icc (t - T) (t + T)) →
      (∀ z ∈ D ×ˢ Icc (t - T) (t + T), u z ∈ Icc 0 a) →
      (∀ τ ∈ Icc (t - T) (t + T), IntegrableOn (fun y => u (y,τ)) D ∧
        (∫ y in D, u (y,τ)) ≤ H * q * r ^ n) →
      u (x,t) ≤ C * q := by
  rcases (isWienerExponent_iff n p).mp hp with hs | hd
  · obtain ⟨C₀, hC₀, hupper⟩ := singularUpper hn p hs ν Λ ν₁ (1 / 2)
      (by norm_num) (by norm_num)
    let lambdaP := p.val - (n : ℝ) * (2 - p.val)
    let e := 1 / (2 - p.val)
    let K := l / (2 * k) ^ p.val
    let C := C₀ * (l ^ (-(n : ℝ) / lambdaP) * H ^ (p.val / lambdaP) + K ^ e)
    have hK : 0 < K := div_pos hl (Real.rpow_pos_of_pos (by positivity) _)
    have hLambda : 0 < lambdaP := by
      have hh := (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mp hs.1
      dsimp [lambdaP]
      linarith only [hh]
    have hC : 0 < C := mul_pos hC₀ (add_pos
      (mul_pos (Real.rpow_pos_of_pos hl _) (Real.rpow_pos_of_pos hH _))
      (Real.rpow_pos_of_pos hK _))
    refine ⟨C, hC, ?_⟩
    intro A _ x t r q a hr hq u G R T D hu hc hb hm
    let b := t - T
    have hR : 0 < R := mul_pos hk hr
    have hT : 0 < T := by dsimp [T, receptionTime]; positivity
    have hbt : b + T = t := by dsimp only [b]; ring
    have htime : Icc b (b + T) ⊆ Icc (t - T) (t + T) :=
      Icc_subset_Icc le_rfl (by rw [hbt]; linarith only [hT])
    have hD := isOpen_quantitativePhysicalBall x (2 * R)
    have hDb := isBounded_quantitativePhysicalBall x (2 * R)
    have hsmall : spaceTimeCylinder D b (b + T) ⊆ D ×ˢ Icc b (b + T) :=
      prod_mono subset_rfl Ioo_subset_Icc_self
    have hclosed := prod_mono (show D ⊆ D from subset_rfl) htime
    have hbT : b ≤ b + T := le_add_of_nonneg_right hT.le
    have hu' : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b (b + T)) u G 0 :=
      hu.restrict (hD.prod isOpen_Ioo) (prod_mono subset_rfl
        (Ioo_subset_Ioo (htime (left_mem_Icc.mpr hbT)).1 (htime (right_mem_Icc.mpr hbT)).2))
    have hb' : ∀ z ∈ D ×ˢ Icc b (b + T), u z ∈ Icc 0 a := fun z hz => hb z (hclosed hz)
    have hu₀ : MemLp (fun y => u (y,b)) 1 (volume.restrict D) := by
      let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
      have hs₀ : ContinuousOn (fun y => u (y,b)) D :=
        (hc.mono hclosed).comp (continuous_id.prodMk continuous_const).continuousOn
          (fun _ hy => ⟨hy, left_mem_Icc.mpr hbT⟩)
      refine MemLp.of_bound (hs₀.aestronglyMeasurable hD.measurableSet) a ?_
      filter_upwards [ae_restrict_mem hD.measurableSet] with y hy
      have hyb := hb' (y,b) ⟨hy, left_mem_Icc.mpr hbT⟩
      simpa only [Real.norm_of_nonneg hyb.1] using hyb.2
    have hx : x ∈ quantitativePhysicalBall x (1 / 2 * (2 * R)) :=
      reception_mem_ball_center x (by positivity)
    have hterminal : Tendsto (fun τ => u (x,τ)) (𝓝[Ioo b (b + T)] (b + T))
        (𝓝 (u (x,b + T))) :=
      ((hc.mono hclosed) (x,b + T) ⟨reception_mem_ball_center x (by positivity),
        right_mem_Icc.mpr hbT⟩).comp
        ((continuous_const.prodMk continuous_id).continuousWithinAt)
        (fun _ hτ => ⟨reception_mem_ball_center x (by positivity), Ioo_subset_Icc_self hτ⟩)
    have h := hupper A x (2 * R) b T (by positivity) hT u G (fun y => u (y,b)) hu'
      (fun z hz => (hb' z (hsmall hz)).1) (hc.mono (hsmall.trans hclosed)) hu₀
      (reception_l1_trace hD hDb hbT (hc.mono hclosed) hb') x hx hterminal
    rw [hbt] at h
    change u (x,t) ≤ C₀ * (T ^ (-(n : ℝ) / lambdaP) * (∫ y in D, u (y,b)) ^ (p.val / lambdaP) +
      (T / (2 * R) ^ p.val) ^ e) at h
    have hmb := (hm b (htime (left_mem_Icc.mpr hbT))).2
    have hm₀ : 0 ≤ ∫ y in D, u (y,b) :=
      setIntegral_nonneg hD.measurableSet fun y hy => (hb' (y,b) ⟨hy, left_mem_Icc.mpr hbT⟩).1
    have hscale : T / (2 * R) ^ p.val = K * q ^ (2 - p.val) := by
      dsimp only [R, T, K]
      rw [← mul_assoc]
      exact reception_time_ratio hr hq (by positivity)
    have hsecond : (T / (2 * R) ^ p.val) ^ e = K ^ e * q := by
      rw [hscale, Real.mul_rpow hK.le (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le,
        show (2 - p.val) * e = 1 by exact mul_one_div_cancel (sub_ne_zero.mpr hs.2.ne'),
        Real.rpow_one]
    calc
      _ ≤ C₀ * (T ^ (-(n : ℝ) / lambdaP) * (H * q * r ^ n) ^ (p.val / lambdaP) +
          (T / (2 * R) ^ p.val) ^ e) :=
        h.trans (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hm₀ hmb (div_nonneg p.pos.le hLambda.le))
            (Real.rpow_nonneg hT.le (-(n : ℝ) / lambdaP))) le_rfl) hC₀.le)
      _ = C * q := by
        rw [reception_singular_mass_scale hH hl hr hq hLambda rfl, hsecond]
        dsimp only [C]
        ring
  · obtain ⟨C₀, hC₀, hupper⟩ := degenerateHomogeneousUpper hn p hd ν Λ ν₁
    let e := 1 / (p.val - 2)
    let a₁ := p.val - 1
    let K := l / k ^ p.val
    let B := (volume (euclideanBall (n := n) 1)).toReal
    let M := H / ((2 * k) ^ n * B)
    let C := C₀ * (K⁻¹ ^ e + K * M ^ a₁)
    have hK : 0 < K := div_pos hl (Real.rpow_pos_of_pos hk _)
    have hB : 0 < B := by
      simpa only [B, FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
        Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_pos
          (0 : Space n) (by norm_num : (0 : ℝ) < 1)
    have hM : 0 < M := by dsimp only [M]; positivity
    have hC : 0 < C := mul_pos hC₀ (add_pos_of_pos_of_nonneg
      (Real.rpow_pos_of_pos (inv_pos.mpr hK) _) (mul_nonneg hK.le (Real.rpow_nonneg hM.le _)))
    have ha₁ : 0 ≤ a₁ := sub_nonneg.mpr p.one_lt.le
    refine ⟨C, hC, ?_⟩
    intro A _ x t r q a hr hq u G R T D hu hc hb hm
    let b := t - 3 * T / 4
    let E := quantitativePhysicalBall x R
    let Q := spaceTimeCylinder E (b + T / 2) (b + T)
    have hR : 0 < R := mul_pos hk hr
    have hT : 0 < T := by dsimp [T, receptionTime]; positivity
    have htime : Icc b (b + T) ⊆ Icc (t - T) (t + T) :=
      Icc_subset_Icc (by dsimp only [b]; linarith only [hT]) (by dsimp only [b]; linarith only [hT])
    have hD := isOpen_quantitativePhysicalBall x (2 * R)
    have hDtop : volume D ≠ ⊤ := (isBounded_quantitativePhysicalBall x (2 * R)).measure_lt_top.ne
    have hUsub : spaceTimeCylinder D b (b + T) ⊆ D ×ˢ Icc (t - T) (t + T) :=
      prod_mono subset_rfl (Ioo_subset_Icc_self.trans htime)
    have hbT : b ≤ b + T := le_add_of_nonneg_right hT.le
    have hu' : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D b (b + T)) u G 0 :=
      hu.restrict (hD.prod isOpen_Ioo) (prod_mono subset_rfl
        (Ioo_subset_Ioo (htime (left_mem_Icc.mpr hbT)).1 (htime (right_mem_Icc.mpr hbT)).2))
    have hnon : ∀ᵐ z ∂volume.restrict (spaceTimeCylinder D b (b + T)), 0 ≤ u z :=
      (ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet).mono fun z hz => (hb z (hUsub hz)).1
    have h := hupper A x R b T hR hT u G hu' hnon T hT le_rfl
    have hvol : (volume D).toReal = ((2 * k) ^ n * B) * r ^ n := by
      rw [Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal
        x (show 0 < 2 * R by positivity)]
      dsimp only [R, B]
      rw [← mul_assoc, mul_pow]
      ring
    have hvolpos : 0 < (volume D).toReal := by rw [hvol]; positivity
    have hmass : (essSup (fun τ => (volume D)⁻¹ *
        ∫⁻ y in D, ENNReal.ofReal (u (y,τ))) (volume.restrict (Ioo b (b + T)))) ≤
        ENNReal.ofReal (M * q) := by
      refine essSup_le_of_ae_le _ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
      have hτ' := htime (Ioo_subset_Icc_self hτ)
      obtain ⟨hi, hmi⟩ := hm τ hτ'
      have hn₀ : ∀ᵐ y ∂volume.restrict D, 0 ≤ u (y,τ) :=
        (ae_restrict_mem hD.measurableSet).mono fun y hy => (hb (y,τ) ⟨hy, hτ'⟩).1
      rw [← ofReal_integral_eq_lintegral_ofReal hi hn₀,
        ← ENNReal.ofReal_toReal hDtop, ← ENNReal.ofReal_inv_of_pos hvolpos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hvolpos.le)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ (volume D).toReal⁻¹ * (H * q * r ^ n) :=
          mul_le_mul_of_nonneg_left hmi (inv_nonneg.mpr hvolpos.le)
        _ = M * q := by
          rw [hvol]
          dsimp only [M]
          have hscaleVol : 0 < (2 * k) ^ n := by positivity
          field_simp [hB.ne', (pow_pos hr n).ne', hscaleVol.ne']
    have hclock : T / R ^ p.val = K * q ^ (2 - p.val) := reception_time_ratio hr hq hk
    have hfirst : (R ^ p.val / T) ^ e = K⁻¹ ^ e * q := by
      rw [← inv_div, hclock, mul_inv, ← Real.rpow_neg hq.le,
        show -(2 - p.val) = p.val - 2 by ring,
        Real.mul_rpow (inv_nonneg.mpr hK.le) (Real.rpow_nonneg hq.le _),
        ← Real.rpow_mul hq.le, show (p.val - 2) * e = 1 by
          exact mul_one_div_cancel (sub_ne_zero.mpr hd.ne'), Real.rpow_one]
    have hsecond : C₀ * T / R ^ p.val * (M * q) ^ a₁ = C₀ * (K * M ^ a₁) * q := by
      rw [mul_div_assoc, hclock, Real.mul_rpow hM.le hq.le]
      calc
        _ = C₀ * (K * M ^ a₁) * (q ^ (2 - p.val) * q ^ a₁) := by ring
        _ = _ := by rw [← Real.rpow_add hq, show 2 - p.val + a₁ = 1 by dsimp only [a₁]; ring,
          Real.rpow_one]
    have hfac : 0 ≤ C₀ * T / R ^ p.val := by positivity
    have hQbound : essSup (fun z => ENNReal.ofReal (u z)) (volume.restrict Q) ≤
        ENNReal.ofReal (C * q) := by
      have hnext : essSup (fun z => ENNReal.ofReal (u z)) (volume.restrict Q) ≤
          ENNReal.ofReal (C₀ * (R ^ p.val / T) ^ e) +
            ENNReal.ofReal (C₀ * T / R ^ p.val) * (ENNReal.ofReal (M * q)) ^ a₁ :=
        h.trans (add_le_add le_rfl (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hmass ha₁)))
      refine hnext.trans_eq ?_
      have hA₁ : 0 ≤ C₀ * (R ^ p.val / T) ^ e := by positivity
      have hA₂ : 0 ≤ C₀ * T / R ^ p.val * (M * q) ^ a₁ :=
        mul_nonneg hfac (Real.rpow_nonneg (mul_nonneg hM.le hq.le) _)
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hM.le hq.le) ha₁,
        ← ENNReal.ofReal_mul hfac, ← ENNReal.ofReal_add hA₁ hA₂, hfirst, hsecond]
      congr 1
      dsimp only [C]
      ring
    have hQopen : IsOpen Q := (isOpen_quantitativePhysicalBall x R).prod isOpen_Ioo
    have hQsub : Q ⊆ D ×ˢ Icc (t - T) (t + T) := by
      refine (Set.prod_mono ?_ ?_).trans hUsub
      · intro y hy
        exact (show spatialLength (y-x) < R from hy).trans (by linarith only [hR])
      · exact Ioo_subset_Ioo_left (by linarith only [hT])
    have hQae : ∀ᵐ z ∂volume.restrict Q, u z ≤ C * q := by
      filter_upwards [ENNReal.ae_le_essSup (fun z => ENNReal.ofReal (u z)) (μ := volume.restrict Q)]
        with z hz
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le hq.le)).mp (hz.trans hQbound)
    exact Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae hQopen
      (hc.mono hQsub) hQae (x,t)
      ⟨reception_mem_ball_center x hR, by dsimp only [b]; constructor <;> linarith only [hT]⟩

set_option linter.unusedVariables false in
/-- Intrinsic upper bounds on a source-free neighborhood of the reception cutoffs. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionAnnularUpper {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp :
    IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (H ε : ℝ) (hH : 0 < H) (hε₀ : 0 < ε) (hε₁ : ε <
    1/4) (δ : ℝ) (hδ : 0 < δ ∧ δ < ε) : ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n) [IsWienerStructure p
    ν Λ (wienerMonotonicityConstant p ν₁) A], ∀ (L r q : ℝ) (hL : 4 < L) (hr : 0 < r) (hq : 0 < q) (d :
    PParabolic.Coefficient.CapacityDatum n) (hd : IsReceptionDatum p L r q d) (u : Space n × ℝ → ℝ) (G :
    Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ) (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation d.domain
    d.bottom) u G (f)) (hb : ∀ z ∈ continuation d.domain d.bottom, u z ∈ Icc 0 d.height) (hf : ∀ᵐ z
    ∂volume.restrict (continuation d.domain d.bottom), 0 ≤ f z) (hsupp : tsupport f ⊆ outerSourceBox (n :=
    n) r (receptionTime p r q) ε) (hc : ∀ T, d.bottom < T → HasClosedZeroValues d.domain d.bottom T u) (φ
    : Space n → ℝ) (ζ : ℝ → ℝ) (hφ : tsupport (smoothSpatialGradient φ) ⊆ {x | 3*r/2 ≤ spatialLength x ∧
    spatialLength x ≤ (2-δ)*r}) (hζ : tsupport ζ ⊆ Icc ((-4-2*ε+δ)*(receptionTime p r q))
    ((-2+2*ε-δ)*(receptionTime p r q))) , (∀ t ∈ donorTimes (receptionTime p r q) ε, (∫ x in euclideanBall
    (2*r), u (x, t)) ≤ H * q * r ^ n) → ∃ V : Set (Space n × ℝ), IsOpen V ∧ (tsupport
    (smoothSpatialGradient φ) ×ˢ tsupport ζ) ⊆ V ∧ V ⊆ continuation d.domain d.bottom \ tsupport f ∧ (∀ z
    ∈ (tsupport (smoothSpatialGradient φ) ×ˢ tsupport ζ), spaceTimeCylinder (quantitativePhysicalBall z.1
    (δ/4*r)) (z.2-δ/4*(receptionTime p r q)) (z.2+δ/4*(receptionTime p r q)) ⊆ V) ∧ (∀ z ∈ V, u z ≤ C * q)
    := by
  classical
  let k := δ / 8
  let l := δ / 4
  have hk : 0 < k := div_pos hδ.1 (by norm_num)
  have hl : 0 < l := div_pos hδ.1 (by norm_num)
  obtain ⟨C, hC, hupper⟩ := reception_intrinsic_point_upper hn p hp ν Λ ν₁ hH hk hl
  refine ⟨C, hC, ?_⟩
  intro A _ L r q hL hr hq d hd u G f hu hb _ hsupp hc φ ζ hφ hζ hmass
  let s := receptionTime p r q
  let T := l * s
  let t₀ := (-4 - 2 * ε) * s
  let t₁ := (-2 + 2 * ε) * s
  let S : Set (Space n) := spatialLength ⁻¹' Ioo ((3 / 2 - l) * r) ((2 - δ + l) * r)
  let V := S ×ˢ Ioo (t₀ + δ * s - T) (t₁ - δ * s + T)
  have hs : 0 < s := by dsimp [s, receptionTime]; positivity
  have hT : 0 < T := mul_pos hl hs
  have hR : 0 < l * r := mul_pos hl hr
  have htop : t₁ < s := by
    dsimp only [t₁]
    nlinarith only [mul_pos (show 0 < 3 - 2 * ε by linarith only [hε₁]) hs]
  have hbottom : d.bottom < t₀ := by
    rw [hd.2.1]
    dsimp only [t₀, s]
    nlinarith only [mul_pos (show 0 < 1 - 2 * ε by linarith only [hε₁]) hs]
  have hdomain : euclideanBall (2*r) ⊆ d.domain.carrier := by
    rw [hd.1]
    exact fun y hy => (show spatialLength y < 2 * r from hy).trans
      (by nlinarith only [mul_pos (show 0 < 8 * L - 2 by linarith only [hL]) hr])
  have hclosed : euclideanBall (2*r) ×ˢ Icc t₀ t₁ ⊆ closure d.domain.carrier ×ˢ Icc d.bottom s :=
    prod_mono (hdomain.trans subset_closure) (Icc_subset_Icc hbottom.le htop.le)
  have hray : euclideanBall (2*r) ×ˢ Icc t₀ t₁ ⊆ continuation d.domain d.bottom :=
    fun z hz => ⟨hdomain hz.1, hbottom.trans_le hz.2.1⟩
  have hcont := (hc s (hbottom.trans (by
    dsimp only [t₀]
    nlinarith only [mul_pos (show 0 < 5 + 2 * ε by linarith only [hε₀]) hs]))).1.mono hclosed
  have hsourceSpace : closure (euclideanBall ((1 + ε) * r)) ⊆
      {x : Space n | spatialLength x ≤ (1 + ε) * r} :=
    closure_minimal (fun _ hx => (show spatialLength _ < (1 + ε) * r from hx).le)
      (isClosed_le Analysis.continuous_spatialLength continuous_const)
  have htimemargin : 0 < δ * s - 2 * T := by
    dsimp only [T, l]
    linarith only [mul_pos hδ.1 hs]
  have hspacemargin : 0 < (3 / 2 - 2 * l - (1 + ε)) * r := by
    apply mul_pos _ hr
    dsimp only [l]
    linarith only [hδ.2, hε₁]
  have hballmargin : 0 < (δ - 2 * l) * r := by
    apply mul_pos _ hr
    dsimp only [l]
    linarith only [hδ.1]
  have hlocalSpace (z : Space n × ℝ) (hz : z ∈ V) :
      ∀ y ∈ quantitativePhysicalBall z.1 (l * r),
        y ∈ euclideanBall (2 * r) ∧ (1 + ε) * r < spatialLength y := by
    intro y hy
    have hz' : (3 / 2 - l) * r < spatialLength z.1 ∧
        spatialLength z.1 < (2 - δ + l) * r := hz.1
    have hy' : spatialLength (y - z.1) < l * r := hy
    have hh := reception_spatial_distance y z.1
    exact ⟨by change spatialLength y < 2 * r
              linarith only [hh.1, hz'.2, hy', hballmargin],
      by linarith only [hh.2, hz'.1, hy', hspacemargin]⟩
  have hlocalTime (z : Space n × ℝ) (hz : z ∈ V) : Icc (z.2 - T) (z.2 + T) ⊆ Icc t₀ t₁ := by
    have hz' : t₀ + δ * s - T < z.2 ∧ z.2 < t₁ - δ * s + T := hz.2
    exact Icc_subset_Icc (by linarith only [hz'.1, htimemargin])
      (by linarith only [hz'.2, htimemargin])
  have hfit (z : Space n × ℝ) (hz : z ∈ V) :
      quantitativePhysicalBall z.1 (l * r) ×ˢ Icc (z.2 - T) (z.2 + T) ⊆
        (euclideanBall (2 * r) ×ˢ Icc t₀ t₁) \ tsupport f := by
    intro y hy
    have hspace := hlocalSpace z hz y.1 hy.1
    refine ⟨⟨hspace.1, hlocalTime z hz hy.2⟩, ?_⟩
    exact fun hyf => (not_le_of_gt hspace.2) (hsourceSpace (hsupp hyf).1)
  have hVopen : IsOpen V :=
    (isOpen_Ioo.preimage Analysis.continuous_spatialLength).prod isOpen_Ioo
  have hroom (z : Space n × ℝ) (hz : z ∈ tsupport (smoothSpatialGradient φ) ×ˢ tsupport ζ) :
      spaceTimeCylinder (quantitativePhysicalBall z.1 (l * r)) (z.2 - T) (z.2 + T) ⊆ V := by
    intro y hy
    have hx : 3 * r / 2 ≤ spatialLength z.1 ∧ spatialLength z.1 ≤ (2 - δ) * r := hφ hz.1
    have ht : t₀ + δ * s ≤ z.2 ∧ z.2 ≤ t₁ - δ * s := by
      have hh := hζ hz.2
      change (-4 - 2 * ε + δ) * s ≤ z.2 ∧ z.2 ≤ (-2 + 2 * ε - δ) * s at hh
      exact ⟨by dsimp only [t₀]; linarith only [hh.1], by dsimp only [t₁]; linarith only [hh.2]⟩
    have hy' : spatialLength (y.1 - z.1) < l * r := hy.1
    have hyt : z.2 - T < y.2 ∧ y.2 < z.2 + T := hy.2
    have hh := reception_spatial_distance y.1 z.1
    refine ⟨?_, ⟨by linarith only [hyt.1, ht.1], by linarith only [hyt.2, ht.2]⟩⟩
    change (3 / 2 - l) * r < spatialLength y.1 ∧ spatialLength y.1 < (2 - δ + l) * r
    exact ⟨by linarith only [hx.1, hy', hh.2], by linarith only [hx.2, hy', hh.1]⟩
  refine ⟨V, hVopen, ?_, ?_, hroom, ?_⟩
  · intro z hz
    exact hroom z hz ⟨reception_mem_ball_center z.1 hR, by constructor <;> linarith only [hT]⟩
  · intro z hz
    have hz' := hfit z hz (show z ∈ quantitativePhysicalBall z.1 (l * r) ×ˢ Icc (z.2 - T) (z.2 + T) from
      ⟨reception_mem_ball_center z.1 hR, by constructor <;> linarith only [hT]⟩)
    exact ⟨hray hz'.1, hz'.2⟩
  · intro z hz
    let D := quantitativePhysicalBall z.1 (l * r)
    have hW := (isOpen_quantitativePhysicalBall z.1 (l * r)).prod
      (isOpen_Ioo (a := z.2 - T) (b := z.2 + T))
    have hfit' : D ×ˢ Icc (z.2 - T) (z.2 + T) ⊆ euclideanBall (2 * r) ×ˢ Icc t₀ t₁ :=
      (hfit z hz).trans sdiff_subset
    have hhom : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D (z.2 - T) (z.2 + T)) u G 0 :=
      reception_restrict_source_free hu hW fun y hy =>
        have hy' := hfit z hz ⟨hy.1, Ioo_subset_Icc_self hy.2⟩
        ⟨hray hy'.1, hy'.2⟩
    have hscale : 2 * (k * r) = l * r := by dsimp only [k, l]; ring
    have hlocal : ∀ τ ∈ Icc (z.2 - T) (z.2 + T), IntegrableOn (fun y => u (y,τ)) D ∧
        (∫ y in D, u (y,τ)) ≤ H * q * r ^ n := by
      intro τ hτ
      have hτ' := hlocalTime z hz hτ
      let F := euclideanBall (n := n) (2 * r)
      have hF := Analysis.isOpen_euclideanBall (n := n) (2 * r)
      have hDF : D ⊆ F := fun _ hy => (hlocalSpace z hz _ hy).1
      have hslice : ContinuousOn (fun y => u (y,τ)) F :=
        hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hy => ⟨hy, hτ'⟩)
      have hnon : ∀ y ∈ F, 0 ≤ u (y,τ) := fun y hy => (hb (y,τ) (hray ⟨hy, hτ'⟩)).1
      have hi : IntegrableOn (fun y => u (y,τ)) F := by
        let : IsFiniteMeasure (volume.restrict F) := isFiniteMeasure_restrict.mpr
          (Analysis.isBounded_euclideanBall (n := n) (2 * r)).measure_lt_top.ne
        apply Integrable.of_bound (hslice.aestronglyMeasurable hF.measurableSet) d.height
        filter_upwards [ae_restrict_mem hF.measurableSet] with y hy
        have hby := hb (y,τ) (hray ⟨hy, hτ'⟩)
        simpa only [Real.norm_of_nonneg hby.1] using hby.2
      refine ⟨hi.mono_set hDF, ?_⟩
      exact (setIntegral_mono_set hi ((ae_restrict_mem hF.measurableSet).mono hnon)
        (Eventually.of_forall hDF)).trans (hmass τ hτ')
    have hup := hupper A z.1 z.2 r q d.height hr hq u G
    dsimp only at hup
    rw [hscale] at hup
    exact hup hhom (hcont.mono hfit') (fun y hy => hb y (hray (hfit' hy))) hlocal

open FunctionSpaces.Internal (volume_quantitativePhysicalBall_le)

/-- A time cutoff on a concentric interval, with a bound at the scale of that interval. -/
private theorem reception_symmetric_time_cutoff :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t T : ℝ), 0 < T →
      ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ HasCompactSupport η ∧
        tsupport η ⊆ Ioo (t - 2 * T) (t + 2 * T) ∧ (∀ τ, η τ ∈ Icc 0 1) ∧
        (∀ τ ∈ Ioo (t - T) (t + T), η τ = 1) ∧ ∀ τ, |deriv η τ| ≤ K / T := by
  obtain ⟨ψ, hψ, hcψ, hsψ, hψ01, hψone⟩ :=
    Analysis.Internal.exists_smooth_compact_cutoff
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (isOpen_Ioo (a := (-2 : ℝ)) (b := 2))
      (Icc_subset_Ioo (by norm_num) (by norm_num))
  obtain ⟨K, hK⟩ := hcψ.deriv.exists_bound_of_continuous (hψ.continuous_deriv (by simp))
  refine ⟨|K|, abs_nonneg _, ?_⟩
  intro t T hT
  let e : ℝ ≃ₜ ℝ := (Homeomorph.addRight (-t)).trans (Homeomorph.mulLeft₀ T hT.ne').symm
  have he (τ : ℝ) : e τ = (τ - t) / T := by
    change T⁻¹ * (τ + -t) = _
    ring
  have he' : (e : ℝ → ℝ) = fun τ => (τ - t) / T := funext he
  refine ⟨ψ ∘ e, hψ.comp (he' ▸ (contDiff_id.sub contDiff_const).div_const T),
    hcψ.comp_homeomorph e, ?_, fun τ => hψ01 (e τ), ?_, ?_⟩
  · rw [tsupport_comp_eq_preimage]
    intro τ hτ
    have hh := hsψ hτ
    rw [mem_Ioo, he, lt_div_iff₀ hT, div_lt_iff₀ hT] at hh
    exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩
  · intro τ hτ
    apply subset_of_mem_nhdsSet hψone
    rw [mem_Icc, he, le_div_iff₀ hT, div_le_iff₀ hT]
    exact ⟨by linarith only [hτ.1], by linarith only [hτ.2]⟩
  · intro τ
    have hd : deriv (ψ ∘ fun x => (x - t) / T) τ = deriv ψ ((τ - t) / T) * (1 / T) :=
      ((hψ.differentiable (by simp) ((τ - t) / T)).hasDerivAt.comp τ
        (((hasDerivAt_id τ).sub_const t).div_const T)).deriv
    rw [he', hd, abs_mul, one_div, abs_of_nonneg (inv_nonneg.mpr hT.le), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      ((by simpa only [Real.norm_eq_abs] using hK ((τ - t) / T) :
        |deriv ψ ((τ - t) / T)| ≤ K).trans (le_abs_self K)) hT.le

open Equation.LocalEnergy.Weak (cylinderMeasure)

set_option maxHeartbeats 800000 in
/-- The compact square test with the pivot derivative of the same homogeneous equation. -/
private theorem reception_mixed_quadratic_identity {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (D : ReferenceDomain n) {a b : ℝ} (hab : a < b)
    {W : Set (Space n × ℝ)} (hQ : closure D.carrier ×ˢ Icc a b ⊆ W)
    {u : Space n × ℝ → ℝ} {G : Space n × ℝ → HilbertVec n}
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A W u G 0)
    {χ : Space n → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcχ : HasCompactSupport χ)
    (hsχ : tsupport χ ⊆ D.carrier) (hχ01 : ∀ x, χ x ∈ Icc 0 1)
    {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ Ioo a b)
    (g : Space n × ℝ → ℝ)
    (hg : ∀ z, g z = inner ℝ (A z (G z)) (χ z.1 ^ p.val • G z +
      (u z * p.val * χ z.1 ^ (p.val - 1)) • smoothSpatialGradient χ z.1))
    (hig : Integrable (fun z => g z * η z.2) (cylinderMeasure D.carrier a b))
    (hit : Integrable (fun z => (χ z.1 ^ p.val * u z ^ 2) * deriv η z.2)
      (cylinderMeasure D.carrier a b)) :
    (∫ z, g z * η z.2 ∂cylinderMeasure D.carrier a b) =
      (1 / 2 : ℝ) * ∫ z, (χ z.1 ^ p.val * u z ^ 2) * deriv η z.2
        ∂cylinderMeasure D.carrier a b := by
  let hpE := hp.isEnergyExponent hn
  let hp' := (isEnergyExponent_iff n p).mp hpE
  have hcD := D.isBounded.isCompact_closure
  have hC : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier a b) u G 0 :=
    hu.restrict (D.isOpen.prod isOpen_Ioo) (fun _ hz => hQ ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩)
  have he := hu.1.rawEnergy.2.2 D.carrier D.isOpen hcD a b hab hQ
  obtain ⟨P, _, _, hPfull⟩ := hu.hasLocalFullEnergy (hn := hn) (hp := hpE) (ν := ν) (Λ := Λ)
    D.carrier D.isOpen D.isBounded hcD a b hab hQ
  have hP : ∀ᵐ τ ∂timeMeasure a b, IsIdentifiedSlice u P (Time.toClosed τ) :=
    hPfull.slices.mono fun _ ht => ht.1
  obtain ⟨_, de, hfull, hde⟩ := hu.exists_fullEnergyOn
    (hn := hn) (ho := D.isOpen) (hb := D.isBounded) (hp := hpE) (ν := ν) (Λ := Λ)
    hcD hab hQ P hP
  obtain ⟨e, _, heq, _, _, _, _⟩ :=
    mixedEmbeddedCarrier hn p hp' D.carrier D.isOpen D.isBounded (smoothBoundary_hasLipschitzBoundary D)
  let V := DirichletSpace hn p D.isOpen D.isBounded
  let E : SobolevZero p D.isOpen ≃L[ℝ] V := DirichletSpace.classContinuousLinearEquiv.symm
  let B : MixedGraph p D.isOpen →L[ℝ] V := E.toContinuousLinearMap.comp e.toContinuousLinearMap
  have hclass (w : MixedGraph p D.isOpen) : (B w).toClass = w.val.fst := heq w |>.1
  have hJ (w : MixedGraph p D.isOpen) :
      Legacy.DirichletSpace.toValueLp hp' (B w) = sourceMixedInclusion p D.isOpen w := by
    apply Lp.ext
    have hv := DirichletSpace.toValueLp_ae hp' (B w)
    change (Legacy.DirichletSpace.toValueLp hp' (B w) : Space n → ℝ) =ᵐ[_]
      ((B w).toClass.val.fst : Space n → ℝ) at hv
    rw [hclass] at hv
    exact hv.trans w.property
  let dm (τ : Time a b) := (de τ).comp B
  have hdm : MemLp dm p.dual.q (timeMeasure a b) :=
    Internal.memLp_precomposeDual B (p.dual_q.symm ▸ hfull.full.2.1)
  have hder : HasPivotDerivative (sourceMixedInclusion p D.isOpen) P dm := by
    intro w θ hθ hcθ hsθ
    have ht := hfull.full.2.2.2 (B w) θ hθ hcθ hsθ
    rw [hJ w] at ht
    exact ht
  have hμ : cylinderMeasure D.carrier a b =
      volume.restrict (spaceTimeCylinder D.carrier a b) := Measure.prod_restrict _ _
  obtain ⟨w, _, hw, htime⟩ :=
    receptionAnnularEnergyTest hn p hp ν Λ ν₁ A D a b hab u G hC P hP dm hdm hder
      ⟨hμ ▸ he.value_memLp, hμ ▸ he.gradient_memLp⟩ χ hχ hcχ hsχ hχ01 η hη hcη hsη
  have hflux : (∫ τ, η τ.val * dm τ (w τ) ∂timeMeasure a b) =
      -(∫ z, g z * η z.2 ∂cylinderMeasure D.carrier a b) := by
    rw [integral_tensor hig, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [hP, hw, hde] with τ hτ hwt hdet
    have hrep := hdet (B (w τ))
    change de τ (B (w τ)) = _ at hrep
    have hgrad : ((B (w τ)).gradientLp : Space n → HilbertVec n) =ᵐ[spatialMeasure D.carrier]
        fun x => χ x ^ p.val • G (x, τ.val) +
          (u (x, τ.val) * p.val * χ x ^ (p.val - 1)) • smoothSpatialGradient χ x := by
      change (((B (w τ)).toClass.val.snd : Space n → HilbertVec n)) =ᵐ[_] _
      rw [hclass]
      filter_upwards [hwt.2, hτ] with x hx hux
      change u (x, τ.val) = P (Time.toClosed τ) x at hux
      rw [hx, hux]
    have hgi : (∫ x, inner ℝ (A (x, τ.val) (G (x, τ.val))) ((B (w τ)).gradientLp x)
        ∂spatialMeasure D.carrier) = ∫ x, g (x, τ.val) ∂spatialMeasure D.carrier := by
      apply integral_congr_ae
      filter_upwards [hgrad] with x hx
      rw [hx, hg (x, τ.val)]
    change η τ.val * de τ (B (w τ)) = _
    rw [hrep, hgi]
    simp only [Pi.zero_apply, zero_mul, integral_zero, zero_sub, mul_neg]
    ring
  have htEq : (∫ τ, deriv η τ.val *
        (∫ x in D.carrier, χ x ^ p.val * (P (Time.toClosed τ) x)^2) ∂timeMeasure a b) =
      ∫ z, (χ z.1 ^ p.val * u z ^ 2) * deriv η z.2 ∂cylinderMeasure D.carrier a b := by
    rw [integral_tensor hit]
    apply integral_congr_ae
    filter_upwards [hP] with τ hτ
    rw [mul_comm (deriv η τ.val)]
    congr 1
    apply integral_congr_ae
    exact hτ.mono fun x hx => by
      change χ x ^ p.val * (P (Time.toClosed τ) x)^2 = χ x ^ p.val * (u (x, τ.val))^2
      change u (x, τ.val) = P (Time.toClosed τ) x at hx
      rw [hx]
  rw [hflux, htEq] at htime
  linarith only [htime]

/-- A translated physical ball carries the smooth reference geometry for the mixed test. -/
private def receptionBallDomain {n : ℕ} (x : Space n) (R : ℝ) (hR : 0 < R) :
    ReferenceDomain n := by
  let e := Homeomorph.addRight (-x)
  have heq : quantitativePhysicalBall x R = e ⁻¹' euclideanBall R := by
    ext y
    change spatialLength (y - x) < R ↔ spatialLength (y + -x) < R
    rw [sub_eq_add_neg]
  refine ⟨quantitativePhysicalBall x R, isOpen_quantitativePhysicalBall x R,
    heq ▸ e.isConnected_preimage.mpr (Analysis.isConnected_euclideanBall R hR),
    isBounded_quantitativePhysicalBall x R, ?_⟩
  rw [heq]
  intro y hy
  rw [← e.preimage_frontier] at hy
  obtain ⟨O, g, hO, hyO, hg, hg0, hdg, hball⟩ :=
    hasSmoothBoundary_euclideanBall R hR (e y) hy
  have heC : ContDiff ℝ (⊤ : ℕ∞) (e : Space n → Space n) :=
    contDiff_id.add contDiff_const
  have heD : HasFDerivAt e (ContinuousLinearMap.id ℝ (Space n)) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).add_const (-x)
  have hd := ((hg.differentiableOn (by simp) (e y) hyO).differentiableAt (hO.mem_nhds hyO)).hasFDerivAt
  have hd' : fderiv ℝ (g ∘ e) y = fderiv ℝ g (e y) := by
    simpa only [ContinuousLinearMap.comp_id] using (hd.comp y heD).fderiv
  refine ⟨e ⁻¹' O, g ∘ e, hO.preimage e.continuous, hyO,
    hg.comp heC.contDiffOn (fun _ hz => hz), hg0, ?_, ?_⟩
  · rw [fderivWithin_of_isOpen (hO.preimage e.continuous) hyO, hd',
      ← fderivWithin_of_isOpen hO hyO]
    exact hdg
  · exact congrArg (fun S : Set (Space n) => e ⁻¹' S) hball

open FunctionSpaces.Internal.LocalEnergy.Spatial
  (powerCutoff contDiff_powerCutoff hasCompactSupport_powerCutoff gradient_powerCutoff
    continuous_spatialGradient hasCompactSupport_spatialGradient)

set_option maxHeartbeats 800000 in
/-- The spatial and temporal errors of the mixed square test on the fitted cylinder. -/
private theorem reception_local_caccioppoli {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) {ν Λ : ℝ} (ν₁ : 2 < p.val → ℝ)
    (hν : 0 < ν) (hΛ : 0 < Λ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
      (x : Space n) (t R T M : ℝ) (hR : 0 < R) (hT : 0 < T) (hM : 0 ≤ M)
      (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n),
      let W := spaceTimeCylinder (quantitativePhysicalBall x (4 * R)) (t - 4 * T) (t + 4 * T)
      let E := spaceTimeCylinder (quantitativePhysicalBall x R) (t - T) (t + T)
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A W u G 0 → (∀ z ∈ W, 0 ≤ u z ∧ u z ≤ M) →
      IntegrableOn (fun z => ‖G z‖ ^ p.val) E ∧
        gradientEnergy p E G ≤ C * (M ^ p.val * R ^ ((n : ℝ) - p.val) * T + M ^ 2 * R ^ n) := by
  obtain ⟨F, hF, hYoung⟩ := Propagation.exists_structural_cutoff_young_constant p hν hΛ
  obtain ⟨Kx, hKx, hspace⟩ := Propagation.exists_nested_ball_cutoffs
  obtain ⟨Kt, hKt, htime⟩ := reception_symmetric_time_cutoff
  let B : ℝ := 6 ^ n * 6
  let X := F * Kx ^ p.val
  let C := (B * (Kt + X + 1)) / (ν / 2)
  have hX : 0 ≤ X := mul_nonneg hF (Real.rpow_nonneg hKx.le _)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C, div_pos (mul_pos hB (by linarith only [hKt, hX])) (half_pos hν), ?_⟩
  intro A _ x t R T M hR hT hM u G W E hu hbound
  let D := receptionBallDomain x (3 * R) (by positivity)
  have hDgeom : D.carrier = quantitativePhysicalBall x (3 * R) := rfl
  let a := t - 3 * T
  let b := t + 3 * T
  let S := spaceTimeCylinder D.carrier a b
  let μ := cylinderMeasure D.carrier a b
  have hab : a < b := by dsimp [a, b]; linarith only [hT]
  have hQ : closure D.carrier ×ˢ Icc a b ⊆ W := by
    intro z hz
    have hzx : z.1 ∈ closure (quantitativePhysicalBall x (3 * R)) := hDgeom ▸ hz.1
    refine ⟨Propagation.closure_quantitativePhysicalBall_subset
      (show 3 * R < 4 * R by linarith only [hR]) hzx, ?_⟩
    exact ⟨by dsimp [a] at hz; linarith only [hz.2.1, hT],
      by dsimp [b] at hz; linarith only [hz.2.2, hT]⟩
  have hμ : μ = volume.restrict S := Measure.prod_restrict D.carrier (Ioo a b)
  have hSopen : IsOpen S := D.isOpen.prod isOpen_Ioo
  have hSB (z : Space n × ℝ) (hz : z ∈ S) : 0 ≤ u z ∧ u z ≤ M :=
    hbound z (hQ ⟨subset_closure hz.1, Ioo_subset_Icc_self hz.2⟩)
  obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχone, hgχ⟩ :=
    hspace x hR (show R < 2 * R by linarith only [hR])
  obtain ⟨η, hη, hcη, hsη, hη01, hηone, hdη⟩ := htime t T hT
  have hsχD : tsupport χ ⊆ D.carrier := by
    rw [hDgeom]
    exact hsχ.trans (Propagation.quantitativePhysicalBall_mono x (by linarith only [hR]))
  have hsηab : tsupport η ⊆ Ioo a b := hsη.trans
    (Ioo_subset_Ioo (by dsimp [a]; linarith only [hT]) (by dsimp [b]; linarith only [hT]))
  let q := powerCutoff p χ
  have hq := contDiff_powerCutoff p hχ
  have hcq := hasCompactSupport_powerCutoff p hcχ
  have hq0 (x : Space n) : 0 ≤ q x := Real.rpow_nonneg (hχ01 x).1 _
  have hq1 (x : Space n) : q x ≤ 1 := Real.rpow_le_one (hχ01 x).1 (hχ01 x).2 p.pos.le
  let g (z : Space n × ℝ) := inner ℝ (A z (G z))
    (q z.1 • G z + u z • smoothSpatialGradient q z.1)
  let Ef (z : Space n × ℝ) := (η z.2 * q z.1) * ‖G z‖ ^ p.val
  let Tf (z : Space n × ℝ) := u z ^ 2 * |deriv η z.2|
  let Xf (z : Space n × ℝ) := |u z| ^ p.val * ‖smoothSpatialGradient χ z.1‖ ^ p.val
  have hEnergy := hu.1.rawEnergy.2.2 D.carrier D.isOpen D.isBounded.isCompact_closure a b hab hQ
  let : IsFiniteMeasure (spatialMeasure D.carrier) :=
    isFiniteMeasure_restrict.mpr D.isBounded.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((spatialMeasure D.carrier).prod (volume.restrict (Ioo a b))))
  have hbnd : ∀ᵐ z ∂μ, 0 ≤ u z ∧ u z ≤ M := by
    rw [hμ]
    exact (ae_restrict_mem hSopen.measurableSet).mono hSB
  have huTop : MemLp u ⊤ μ :=
    memLp_top_of_bound hEnergy.value_memLp.aestronglyMeasurable M
      (hbnd.mono fun z hz => by simpa only [Real.norm_eq_abs, abs_of_nonneg hz.1] using hz.2)
  have hqTop : MemLp (fun z : Space n × ℝ => q z.1) ⊤ μ :=
    ((hq.continuous.memLp_of_hasCompactSupport hcq : MemLp q ⊤ (spatialMeasure D.carrier))).comp_fst _
  have hηTop : MemLp (fun z : Space n × ℝ => η z.2) ⊤ μ :=
    ((hη.continuous.memLp_of_hasCompactSupport hcη : MemLp η ⊤ (volume.restrict (Ioo a b)))).comp_snd _
  have hdηTop : MemLp (fun z : Space n × ℝ => deriv η z.2) ⊤ μ :=
    (((hη.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcη.deriv :
      MemLp (deriv η) ⊤ (volume.restrict (Ioo a b)))).comp_snd _
  have hqGrad : MemLp (fun z : Space n × ℝ => smoothSpatialGradient q z.1) p.q μ :=
    (((continuous_spatialGradient hq).memLp_of_hasCompactSupport (hasCompactSupport_spatialGradient hcq) :
      MemLp (smoothSpatialGradient q) p.q (spatialMeasure D.carrier))).comp_fst _
  have hχGrad : MemLp (fun z : Space n × ℝ => smoothSpatialGradient χ z.1) p.q μ :=
    (FunctionSpaces.Internal.memLp_smoothSpatialGradient p (D := D.carrier) hχ hcχ).comp_fst _
  have hu2 : MemLp (fun z => u z ^ 2) ⊤ μ := by
    exact (MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) huTop huTop).ae_eq
      (ae_of_all _ fun z => (pow_two (u z)).symm)
  have hqt := MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤)
    (MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hqTop hu2) hdηTop
  have hiTime : Integrable (fun z => (q z.1 * u z ^ 2) * deriv η z.2) μ :=
    hqt.integrable (by simp)
  have hiT : Integrable Tf μ :=
    (MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hu2 hdηTop.abs).integrable (by simp)
  have hiGp : Integrable (fun z => ‖G z‖ ^ p.val) μ := by
    simpa only [p.q_toReal] using hEnergy.gradient_memLp.integrable_norm_rpow
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
  have hiE : Integrable Ef μ := by
    apply (hiGp.mul_of_top_left (MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hqTop hηTop)).congr
    exact ae_of_all _ fun z => by dsimp only [Ef, Pi.mul_apply]; ring
  have hiX : Integrable Xf μ := by
    have hd : MemLp (fun z => u z • smoothSpatialGradient χ z.1) p.q μ :=
      MemLp.smul (p := ⊤) (q := p.q) (r := p.q) huTop hχGrad
    have hh := hd.integrable_norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
    simpa only [Xf, p.q_toReal, norm_smul, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg _) (norm_nonneg _)] using hh
  have hμle : μ ≤ volume := hμ.symm ▸ Measure.restrict_le_self
  have hg (z : Space n × ℝ) : g z = inner ℝ (A z (G z))
      (q z.1 • G z + (u z * p.val * χ z.1 ^ (p.val - 1)) • smoothSpatialGradient χ z.1) := by
    dsimp only [g]
    rw [show smoothSpatialGradient q z.1 = _ from gradient_powerCutoff p hχ z.1,
      smul_smul, mul_assoc]
  have hig : Integrable (fun z => g z * η z.2) μ := by
    have hi : Integrable g μ :=
      Analysis.Internal.integrable_dual_inner p (memLp_flux p (ν := ν) (Λ := Λ) A hμle hEnergy.gradient_memLp)
        ((MemLp.smul (p := ⊤) (q := p.q) (r := p.q) hqTop hEnergy.gradient_memLp).add
          (MemLp.smul (p := ⊤) (q := p.q) (r := p.q) huTop hqGrad))
    exact (hi.mul_of_top_right hηTop).congr (ae_of_all _ fun z => mul_comm (η z.2) (g z))
  have htimeId := reception_mixed_quadratic_identity hn p hp ν Λ ν₁ A D hab hQ hu
    hχ hcχ hsχD (fun z => hχ01 z) hη hcη hsηab g hg hig hiTime
  have hsign : (∫ z, g z * η z.2 ∂μ) ≤ ∫ z, Tf z ∂μ := by
    refine htimeId.le.trans ?_
    have hile : (∫ z, (q z.1 * u z ^ 2) * deriv η z.2 ∂μ) ≤ ∫ z, Tf z ∂μ := by
      apply integral_mono hiTime hiT
      intro z
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (hq0 _) (sq_nonneg _))).trans
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg _) (hq1 _)) (abs_nonneg _))
    exact (mul_le_mul_of_nonneg_left hile (by norm_num)).trans
      (mul_le_of_le_one_left (integral_nonneg (fun z => mul_nonneg (sq_nonneg _) (abs_nonneg _)))
        (by norm_num))
  have hlower : ∀ᵐ z ∂μ, (ν / 2) * Ef z - F * Xf z ≤ g z * η z.2 := by
    filter_upwards [ae_mono hμle (IsPStructure.coercive (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)),
      ae_mono hμle (IsPStructure.growth (p := p) (ν := ν) (Λ := Λ) (𝒜 := A))] with z hzc hzg
    have hco := mul_le_mul_of_nonneg_left (hzc (G z)) (hq0 z.1)
    have hY := hYoung (A z (G z)) (G z) (smoothSpatialGradient χ z.1) (u z) (χ z.1)
      (hχ01 z.1).1 (hzg (G z))
    have hcross := (neg_abs_le _).trans' (neg_le_neg hY)
    have hz : (ν / 2) * (q z.1 * ‖G z‖ ^ p.val) - F * Xf z ≤ g z := by
      rw [hg, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      change q z.1 * (ν * ‖G z‖ ^ p.val) ≤ _ at hco
      dsimp only [Xf, q, powerCutoff] at *
      linarith only [hco, hcross]
    have hm := mul_le_mul_of_nonneg_right hz (hη01 z.2).1
    have hX0 : 0 ≤ F * Xf z := mul_nonneg hF (by dsimp [Xf]; positivity)
    have hXle := mul_le_of_le_one_right hX0 (hη01 z.2).2
    dsimp only [Ef]
    linarith only [hm, hXle]
  have hflux := integral_mono_ae ((hiE.const_mul (ν / 2)).sub (hiX.const_mul F)) hig hlower
  change (∫ z, (ν / 2) * Ef z - F * Xf z ∂μ) ≤ _ at hflux
  rw [integral_sub (hiE.const_mul _) (hiX.const_mul _), integral_const_mul, integral_const_mul] at hflux
  have hest : (ν / 2) * (∫ z, Ef z ∂μ) ≤ (∫ z, Tf z ∂μ) + F * (∫ z, Xf z ∂μ) := by
    linarith only [hflux, hsign]
  rw [hμ] at hiE hiT hiX hest
  change IntegrableOn Ef S at hiE
  have hES : E ⊆ S := by
    intro z hz
    refine ⟨?_, ⟨by dsimp [a]; linarith only [hz.2.1, hT],
      by dsimp [b]; linarith only [hz.2.2, hT]⟩⟩
    rw [hDgeom]
    exact Propagation.quantitativePhysicalBall_mono x (by linarith only [hR]) hz.1
  have hEq (z : Space n × ℝ) (hz : z ∈ E) : Ef z = ‖G z‖ ^ p.val := by
    dsimp only [Ef, q, powerCutoff]
    rw [hχone _ hz.1, hηone _ hz.2, Real.one_rpow, one_mul, one_mul]
  have hEm : MeasurableSet E := ((isOpen_quantitativePhysicalBall x R).prod isOpen_Ioo).measurableSet
  have hEae : Ef =ᵐ[volume.restrict E] (fun z => ‖G z‖ ^ p.val) :=
    (ae_restrict_mem hEm).mono hEq
  have hESint : IntegrableOn (fun z => ‖G z‖ ^ p.val) E := (hiE.mono_set hES).congr hEae
  have hEle : gradientEnergy p E G ≤ ∫ z in S, Ef z := by
    rw [gradientEnergy, ← integral_congr_ae hEae]
    exact setIntegral_mono_set hiE
      (ae_of_all _ fun z => mul_nonneg (mul_nonneg (hη01 z.2).1 (hq0 _)) (by positivity))
      (Eventually.of_forall hES)
  have hgrad (z : Space n × ℝ) : ‖smoothSpatialGradient χ z.1‖ ≤ Kx / R := by
    simpa only [two_mul, add_sub_cancel_right] using hgχ z.1
  have hvol : volume S ≤ ENNReal.ofReal (B * R ^ n * T) := by
    have heq : b - a = 6 * T := by dsimp [b, a]; ring
    rw [show S = D.carrier ×ˢ Ioo a b from rfl, hDgeom, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, heq]
    apply (mul_le_mul' (volume_quantitativePhysicalBall_le x
      (show 0 < 3 * R by positivity)) le_rfl).trans_eq
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show 2 * (3 * R) = 6 * R by ring, mul_pow]
    dsimp [B]
    ring
  have hvolfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol
  let BC := B * R ^ n * T
  have hBC : 0 ≤ BC := by dsimp [BC]; positivity
  have hv : (volume S).toReal ≤ BC := by
    have hh : volume S ≤ ENNReal.ofReal BC := hvol
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (ENNReal.toReal_ofReal hBC)
  have herror {g : Space n × ℝ → ℝ} (hi : IntegrableOn g S) {c : ℝ} (hc : 0 ≤ c)
      (hle : ∀ z ∈ S, g z ≤ c) : (∫ z in S, g z) ≤ c * BC := by
    calc
      _ ≤ ∫ _ in S, c := setIntegral_mono_on hi (integrableOn_const hvolfin) hSopen.measurableSet hle
      _ = c * (volume S).toReal := by rw [setIntegral_const]; simp [Measure.real, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hv hc
  have hTerr : (∫ z in S, Tf z) ≤ B * Kt * (M ^ 2 * R ^ n) := by
    calc
      _ ≤ (M ^ 2 * (Kt / T)) * BC := by
        apply herror hiT (by positivity)
        intro z hz
        exact mul_le_mul (pow_le_pow_left₀ (hSB z hz).1 (hSB z hz).2 2)
          (hdη z.2) (abs_nonneg _) (sq_nonneg _)
      _ = _ := by dsimp [BC]; field_simp [hT.ne']
  have hXerr : (∫ z in S, Xf z) ≤
      B * Kx ^ p.val * (M ^ p.val * R ^ ((n : ℝ) - p.val) * T) := by
    calc
      _ ≤ (M ^ p.val * (Kx / R) ^ p.val) * BC := by
        apply herror hiX (by positivity)
        intro z hz
        dsimp only [Xf]
        rw [abs_of_nonneg (hSB z hz).1]
        exact mul_le_mul (Real.rpow_le_rpow (hSB z hz).1 (hSB z hz).2 p.pos.le)
          (Real.rpow_le_rpow (norm_nonneg _) (hgrad z) p.pos.le) (by positivity) (by positivity)
      _ = _ := by
        rw [Real.div_rpow hKx.le hR.le, Real.rpow_sub hR, Real.rpow_natCast]
        dsimp [BC]
        ring
  refine ⟨hESint, ?_⟩
  have ht0 : 0 ≤ M ^ 2 * R ^ n := by positivity
  have hx0 : 0 ≤ M ^ p.val * R ^ ((n : ℝ) - p.val) * T := by positivity
  have hsum : Kt * (M ^ 2 * R ^ n) + X * (M ^ p.val * R ^ ((n : ℝ) - p.val) * T) ≤
      (Kt + X + 1) * (M ^ p.val * R ^ ((n : ℝ) - p.val) * T + M ^ 2 * R ^ n) := by
    rw [add_comm (M ^ p.val * R ^ ((n : ℝ) - p.val) * T), mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hX]) ht0)
      (mul_le_mul_of_nonneg_right (by linarith only [hKt]) hx0)
  have hscaled : (ν / 2) * gradientEnergy p E G ≤
      B * ((Kt + X + 1) * (M ^ p.val * R ^ ((n : ℝ) - p.val) * T + M ^ 2 * R ^ n)) :=
    calc
      (ν / 2) * gradientEnergy p E G ≤ _ := mul_le_mul_of_nonneg_left hEle (half_pos hν).le
      _ ≤ _ := hest
      _ ≤ B * (Kt * (M ^ 2 * R ^ n) +
          X * (M ^ p.val * R ^ ((n : ℝ) - p.val) * T)) := by
        calc
          _ ≤ _ := add_le_add hTerr (mul_le_mul_of_nonneg_left hXerr hF)
          _ = _ := by dsimp only [X]; ring
      _ ≤ B * ((Kt + X + 1) *
          (M ^ p.val * R ^ ((n : ℝ) - p.val) * T + M ^ 2 * R ^ n)) :=
        mul_le_mul_of_nonneg_left hsum hB.le
  calc
    _ ≤ (B * ((Kt + X + 1) *
        (M ^ p.val * R ^ ((n : ℝ) - p.val) * T + M ^ 2 * R ^ n))) / (ν / 2) :=
      (le_div_iff₀' (half_pos hν)).mpr hscaled
    _ = _ := by dsimp [C]; ring

/-- A fixed compact cover in normalized coordinates bounds the number of physical cylinders.
Choose each center from the part of the target hit by the corresponding normalized ball. -/
private theorem reception_scaled_cover {n : ℕ} (k : ℝ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ (r s : ℝ), 0 < r → 0 < s →
      ∀ S : Set (Space n × ℝ),
      (∀ z ∈ S, spatialLength z.1 ≤ 2 * r ∧ |z.2| ≤ 5 * s) →
      ∃ (I : Type) (inst : Fintype I) (z : I → Space n × ℝ),
        @Fintype.card I inst ≤ N ∧ (∀ i, z i ∈ S) ∧
        S ⊆ ⋃ i, spaceTimeCylinder (quantitativePhysicalBall (z i).1 (k * r))
          ((z i).2 - k * s) ((z i).2 + k * s) := by
  classical
  let K := Metric.closedBall (0 : HilbertVec n × ℝ) 5
  obtain ⟨F, _, hF, hcover⟩ := (isCompact_closedBall (0 : HilbertVec n × ℝ) 5).finite_cover_balls
    (half_pos hk)
  refine ⟨hF.toFinset.card, ?_⟩
  intro r s hr hs S hS
  let normalize (z : Space n × ℝ) : HilbertVec n × ℝ :=
    (r⁻¹ • HilbertVec.ofVecL n z.1, s⁻¹ * z.2)
  have hdist (z w : Space n × ℝ) :
      dist (normalize z) (normalize w) =
        max (spatialLength (z.1 - w.1) / r) (|z.2 - w.2| / s) := by
    rw [Prod.dist_eq]
    change max (dist (r⁻¹ • HilbertVec.ofVecL n z.1) (r⁻¹ • HilbertVec.ofVecL n w.1))
      (dist (s⁻¹ * z.2) (s⁻¹ * w.2)) = _
    rw [dist_eq_norm, ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), ← Analysis.spatialLength_eq_norm, div_eq_inv_mul,
      Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hs), div_eq_inv_mul]
    rfl
  have hzero : normalize 0 = 0 := by simp [normalize]
  have hnS (y : Space n × ℝ) (hy : y ∈ S) : normalize y ∈ K := by
    rw [show K = Metric.closedBall _ _ from rfl, Metric.mem_closedBall, ← hzero, hdist]
    change max (spatialLength (y.1 - 0) / r) (|y.2 - 0| / s) ≤ 5
    rw [sub_zero, sub_zero, max_le_iff, div_le_iff₀ hr, div_le_iff₀ hs]
    exact ⟨(hS y hy).1.trans (by linarith only [hr]), (hS y hy).2⟩
  let I := {c : ↥hF.toFinset // ∃ y ∈ S, normalize y ∈ Metric.ball c.val (k / 2)}
  let inst : Fintype I := Fintype.ofFinite I
  choose z hzS hzB using fun i : I => i.property
  have hc : Fintype.card I ≤ hF.toFinset.card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  refine ⟨I, inferInstance, z, hc, hzS, ?_⟩
  intro y hy
  obtain ⟨c, hcF, hyc⟩ := mem_iUnion₂.mp (hcover (hnS y hy))
  let i : I := ⟨⟨c, hF.mem_toFinset.mpr hcF⟩, y, hy, hyc⟩
  apply mem_iUnion.mpr
  refine ⟨i, ?_⟩
  have hd := dist_triangle_right (normalize y) (normalize (z i)) c
  have hzi : dist (normalize (z i)) c < k / 2 := Metric.mem_ball.mp (hzB i)
  have hyi : dist (normalize y) c < k / 2 := Metric.mem_ball.mp hyc
  have hh : dist (normalize y) (normalize (z i)) < k := by
    linarith only [hd, hzi, hyi]
  rw [hdist, max_lt_iff, div_lt_iff₀ hr, div_lt_iff₀ hs, abs_lt] at hh
  exact ⟨hh.1, by constructor <;> linarith only [hh.2.1, hh.2.2]⟩

/-- A nonnegative gradient integral over a finite cover is bounded by the sum of its local budgets. -/
private theorem reception_gradient_energy_cover {n : ℕ} (p : Exponent) {I : Type}
    [Fintype I] {S : Set (Space n × ℝ)} (Q : I → Set (Space n × ℝ))
    (hS : S ⊆ ⋃ i, Q i) (G : Space n × ℝ → HilbertVec n) {B : ℝ} (hB : 0 ≤ B)
    (hQ : ∀ i, IntegrableOn (fun z => ‖G z‖ ^ p.val) (Q i) ∧ gradientEnergy p (Q i) G ≤ B) :
    gradientEnergy p S G ≤ (Fintype.card I : ℝ) * B := by
  classical
  let F : Space n × ℝ → ℝ := fun z => ‖G z‖ ^ p.val
  have hF (z : Space n × ℝ) : 0 ≤ F z := Real.rpow_nonneg (norm_nonneg _) _
  have hi : IntegrableOn F S := (integrableOn_finite_iUnion.mpr fun i => (hQ i).1).mono_set hS
  have hli : (∫⁻ z in S, ENNReal.ofReal (F z)) ≤ ENNReal.ofReal ((Fintype.card I : ℝ) * B) := by
    calc
      _ ≤ ∫⁻ z in ⋃ i, Q i, ENNReal.ofReal (F z) := lintegral_mono_set hS
      _ ≤ ∑' i, ∫⁻ z in Q i, ENNReal.ofReal (F z) := lintegral_iUnion_le Q _
      _ ≤ ∑' _ : I, ENNReal.ofReal B := by
        apply ENNReal.tsum_le_tsum
        intro i
        rw [← ofReal_integral_eq_lintegral_ofReal (hQ i).1 (ae_of_all _ hF)]
        exact ENNReal.ofReal_le_ofReal (hQ i).2
      _ = _ := by rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [gradientEnergy, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hF) hi.1]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hli).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hB))

private theorem reception_annular_intrinsic_scale {n : ℕ} (p : Exponent)
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    q ^ p.val * r ^ ((n : ℝ) - p.val) * receptionTime p r q = q ^ (2 : ℕ) * r ^ n := by
  calc
    _ = (q ^ p.val * q ^ (2 - p.val)) * (r ^ ((n : ℝ) - p.val) * r ^ p.val) := by
      unfold receptionTime
      ring
    _ = _ := by
      rw [← Real.rpow_add hq, ← Real.rpow_add hr, add_sub_cancel, sub_add_cancel,
        Real.rpow_two, Real.rpow_natCast]

set_option linter.unusedVariables false in
/-- The energy on the exact cutoff support is controlled by the intrinsic annular budget. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionAnnularEnergy {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp
    : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (H ε : ℝ) (hH : 0 < H) (hε₀ : 0 < ε) (hε₁ : ε
    < 1/4) (δ : ℝ) (hδ : 0 < δ ∧ δ < ε) (C₀ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A], ∀ (L r q : ℝ) (hL : 4 < L) (hr : 0 <
    r) (hq : 0 < q) (d : PParabolic.Coefficient.CapacityDatum n) (hd : IsReceptionDatum p L r q d) (u :
    Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ) (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A
    (continuation d.domain d.bottom) u G (f)) (hb : ∀ z ∈ continuation d.domain d.bottom, u z ∈ Icc 0
    d.height) (hf : ∀ᵐ z ∂volume.restrict (continuation d.domain d.bottom), 0 ≤ f z) (hsupp : tsupport f
    ⊆ outerSourceBox (n := n) r (receptionTime p r q) ε) (hc : ∀ T, d.bottom < T → HasClosedZeroValues
    d.domain d.bottom T u) (φ : Space n → ℝ) (ζ : ℝ → ℝ) (hφ : tsupport (smoothSpatialGradient φ) ⊆ {x |
    3*r/2 ≤ spatialLength x ∧ spatialLength x ≤ (2-δ)*r}) (hζ : tsupport ζ ⊆ Icc
    ((-4-2*ε+δ)*(receptionTime p r q)) ((-2+2*ε-δ)*(receptionTime p r q))) (V : Set (Space n × ℝ)) (hV :
    IsOpen V ∧ (tsupport (smoothSpatialGradient φ) ×ˢ tsupport ζ) ⊆ V ∧ V ⊆ continuation d.domain
    d.bottom \ tsupport f) (hroom : ∀ z ∈ (tsupport (smoothSpatialGradient φ) ×ˢ tsupport ζ),
    spaceTimeCylinder (quantitativePhysicalBall z.1 (δ/4*r)) (z.2-δ/4*(receptionTime p r q))
    (z.2+δ/4*(receptionTime p r q)) ⊆ V) (hupper : ∀ z ∈ V, u z ≤ C₀ * q), (∀ t ∈ donorTimes
    (receptionTime p r q) ε, (∫ x in euclideanBall (2*r), u (x, t)) ≤ H * q * r ^ n) → gradientEnergy p
    (tsupport (smoothSpatialGradient φ) ×ˢ tsupport ζ) G ≤ C * (q ^ p.val * r ^ ((n : ℝ) - p.val) *
    (receptionTime p r q) + q ^ (2 : ℕ) * r ^ n) ∧ q ^ p.val * r ^ ((n : ℝ) - p.val) * (receptionTime p
    r q) + q ^ (2 : ℕ) * r ^ n = 2 * q ^ (2 : ℕ) * r ^ n := by
  classical
  by_cases hstruct : 0 < ν ∧ 0 < Λ
  · let k := δ / 16
    have hk : 0 < k := div_pos hδ.1 (by norm_num)
    obtain ⟨N, hcover⟩ := reception_scaled_cover (n := n) k hk
    obtain ⟨Cl, hCl, hlocal⟩ := reception_local_caccioppoli hn p hp ν₁ hstruct.1 hstruct.2
    let m := max 1 C₀
    have hm : 0 < m := zero_lt_one.trans_le (le_max_left _ _)
    let Kx := m ^ p.val * k ^ ((n : ℝ) - p.val) * k
    let Kt := m ^ 2 * k ^ n
    have hKx : 0 ≤ Kx := by dsimp [Kx]; positivity
    have hKt : 0 ≤ Kt := by dsimp [Kt]; positivity
    let B := Cl * (Kx + Kt + 1)
    have hB : 0 < B := mul_pos hCl (by linarith only [hKx, hKt])
    refine ⟨((N : ℝ) + 1) * B, by positivity, ?_⟩
    intro A _ L r q hL hr hq d hd u G f hu hb hf hsupp hc φ ζ hφ hζ V hV hroom hupper hmass
    let s := receptionTime p r q
    have hs : 0 < s := by dsimp [s, receptionTime]; positivity
    let S := tsupport (smoothSpatialGradient φ) ×ˢ tsupport ζ
    have hfit (z : Space n × ℝ) (hz : z ∈ S) :
        spatialLength z.1 ≤ 2 * r ∧ |z.2| ≤ 5 * s := by
      have hx := (hφ hz.1).2
      have ht := hζ hz.2
      change (-4 - 2 * ε + δ) * s ≤ z.2 ∧ z.2 ≤ (-2 + 2 * ε - δ) * s at ht
      refine ⟨hx.trans (mul_le_mul_of_nonneg_right (by linarith only [hδ.1]) hr.le), ?_⟩
      have hleft : (-5 : ℝ) * s ≤ z.2 :=
        (mul_le_mul_of_nonneg_right (by linarith only [hε₁, hδ.1]) hs.le).trans ht.1
      exact abs_le.mpr ⟨by linarith only [hleft],
        ht.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hε₁, hδ.1]) hs.le)⟩
    obtain ⟨I, inst, z, hcard, hz, hS⟩ := hcover r s hr hs S hfit
    let R := k * r
    let T := k * s
    let Q (i : I) := spaceTimeCylinder (quantitativePhysicalBall (z i).1 R)
      ((z i).2 - T) ((z i).2 + T)
    let xBudget := q ^ p.val * r ^ ((n : ℝ) - p.val) * s
    let tBudget := q ^ 2 * r ^ n
    have hxBudget : 0 ≤ xBudget := by dsimp [xBudget]; positivity
    have htBudget : 0 ≤ tBudget := by dsimp [tBudget]; positivity
    have hscaleX : (m * q) ^ p.val * R ^ ((n : ℝ) - p.val) * T = Kx * xBudget := by
      dsimp [R, T, Kx, xBudget]
      rw [Real.mul_rpow hm.le hq.le, Real.mul_rpow hk.le hr.le]
      ring
    have hscaleT : (m * q) ^ 2 * R ^ n = Kt * tBudget := by
      dsimp [R, Kt, tBudget]
      rw [mul_pow, mul_pow]
      ring
    have hQ (i : I) : IntegrableOn (fun y => ‖G y‖ ^ p.val) (Q i) ∧
        gradientEnergy p (Q i) G ≤ B * (xBudget + tBudget) := by
      let W := spaceTimeCylinder (quantitativePhysicalBall (z i).1 (4 * R))
        ((z i).2 - 4 * T) ((z i).2 + 4 * T)
      have hWV : W ⊆ V := by
        have hR : 4 * R = δ / 4 * r := by dsimp [R, k]; ring
        have hT : 4 * T = δ / 4 * s := by dsimp [T, k]; ring
        simpa only [W, hR, hT] using hroom (z i) (hz i)
      have hW : IsOpen W := (isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo
      have hhom := reception_restrict_source_free hu hW (hWV.trans hV.2.2)
      have hbound (y : Space n × ℝ) (hy : y ∈ W) : 0 ≤ u y ∧ u y ≤ m * q :=
        ⟨(hb y (hV.2.2 (hWV hy)).1).1, (hupper y (hWV hy)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hq.le)⟩
      have he := hlocal A (z i).1 (z i).2 R T (m * q) (mul_pos hk hr)
        (mul_pos hk hs) (mul_nonneg hm.le hq.le) u G hhom hbound
      refine ⟨he.1, he.2.trans ?_⟩
      rw [hscaleX, hscaleT]
      have hsum : Kx * xBudget + Kt * tBudget ≤ (Kx + Kt + 1) * (xBudget + tBudget) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hKt]) hxBudget)
          (mul_le_mul_of_nonneg_right (by linarith only [hKx]) htBudget)
      exact (mul_le_mul_of_nonneg_left hsum hCl.le).trans_eq (by dsimp [B]; ring)
    constructor
    · have hsum : 0 ≤ xBudget + tBudget := add_nonneg hxBudget htBudget
      calc
        _ ≤ Fintype.card I * (B * (xBudget + tBudget)) :=
          reception_gradient_energy_cover p Q hS G (mul_nonneg hB.le hsum) hQ
        _ ≤ ((N : ℝ) + 1) * (B * (xBudget + tBudget)) :=
          mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard : (Fintype.card I : ℝ) ≤ N).trans
            (le_add_of_nonneg_right zero_le_one)) (mul_nonneg hB.le hsum)
        _ = _ := by dsimp only [xBudget, tBudget, s]; ring
    · rw [reception_annular_intrinsic_scale p (n := n) hr hq, two_mul, add_mul]
  · refine ⟨1, zero_lt_one, ?_⟩
    intro A _
    exact (hstruct ⟨IsPStructure.ν_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A),
      IsPStructure.Λ_pos (p := p) (ν := ν) (Λ := Λ) (𝒜 := A)⟩).elim

/-- Lift a finite pairing from a set that contains its support. -/
private theorem reception_localize_integral {n : ℕ} {S U : Set (Space n × ℝ)}
    (hU : MeasurableSet U) (hSU : S ⊆ U) {w : Space n × ℝ → ℝ}
    (hi : IntegrableOn w S) (hz : ∀ z ∉ S, w z = 0) :
    IntegrableOn w U ∧ (∫ z in U, w z) = ∫ z in S, w z := by
  refine ⟨?_, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU hSU
    (fun z hz' => hz z hz'.2)⟩
  have hi' : IntegrableOn w S (volume.restrict U) := by
    rwa [IntegrableOn, Measure.restrict_restrict_of_subset hSU]
  exact hi'.integrable_of_forall_notMem_eq_zero hz

/-- A nonzero separated smooth test has smooth factors. -/
private theorem reception_smooth_factors {n : ℕ} {φ : Space n → ℝ} {ζ : ℝ → ℝ}
    (h : ContDiff ℝ ∞ (fun z : Space n × ℝ => φ z.1 * ζ z.2))
    {x : Space n} {t : ℝ} (hx : φ x ≠ 0) (ht : ζ t ≠ 0) :
    ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ζ := by
  constructor
  · have hs : ContDiff ℝ ∞ (fun y : Space n => φ y * ζ t) :=
      h.comp (contDiff_prodMk_left t)
    have he : (fun y : Space n => (φ y * ζ t) * (ζ t)⁻¹) = φ := by
      funext y
      simp [ht]
    exact he ▸ hs.mul (contDiff_const (c := (ζ t)⁻¹))
  · have hs : ContDiff ℝ ∞ (fun τ : ℝ => φ x * ζ τ) :=
      h.comp (contDiff_prodMk_right x)
    have he : (fun τ : ℝ => (φ x)⁻¹ * (φ x * ζ τ)) = ζ := by
      funext τ
      simp [hx]
    exact he ▸ (contDiff_const (c := (φ x)⁻¹)).mul hs

/-- Fubini bounds the time pairing by the donor slice masses and interval length. -/
private theorem reception_time_pairing_bound {n : ℕ} {D : Set (Space n)} {a b K M : ℝ}
    (hK : 0 ≤ K) {u : Space n × ℝ → ℝ} {φ : Space n → ℝ} {η : ℝ → ℝ}
    (hu : IntegrableOn u (D ×ˢ Icc a b))
    (hu0 : 0 ≤ᵐ[volume.restrict (D ×ˢ Icc a b)] u)
    (hφ : Continuous φ) (hη : Continuous η) (hφ01 : ∀ x, φ x ∈ Icc 0 1)
    (hηK : ∀ t, |η t| ≤ K) (hmass : ∀ t ∈ Icc a b, (∫ x in D, u (x,t)) ≤ M) :
    IntegrableOn (fun z => u z * φ z.1 * η z.2) (D ×ˢ Icc a b) ∧
      |∫ z in D ×ˢ Icc a b, u z * φ z.1 * η z.2| ≤ K * (max (b - a) 0 * M) := by
  let μ : Measure (Space n × ℝ) := volume.restrict (D ×ˢ Icc a b)
  let w (z : Space n × ℝ) := u z * φ z.1 * η z.2
  have hmaj : Integrable (fun z => K * u z) μ := hu.const_mul K
  have hbound : ∀ᵐ z ∂μ, ‖w z‖ ≤ K * u z := by
    filter_upwards [hu0] with z hz
    rw [show ‖w z‖ = u z * φ z.1 * |η z.2| by
      change ‖u z * φ z.1 * η z.2‖ = _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hz, abs_of_nonneg (hφ01 z.1).1]]
    calc
      _ ≤ u z * 1 * K := mul_le_mul
        (mul_le_mul_of_nonneg_left (hφ01 _).2 hz) (hηK _)
        (abs_nonneg _) (mul_nonneg hz zero_le_one)
      _ = _ := by ring
  have hi : Integrable w μ := hmaj.mono'
    ((hu.1.mul (hφ.comp continuous_fst).aestronglyMeasurable).mul
      (hη.comp continuous_snd).aestronglyMeasurable) hbound
  refine ⟨hi, abs_integral_le_integral_abs.trans ?_⟩
  have hμ : μ = (volume.restrict D).prod (volume.restrict (Icc a b)) := by
    dsimp only [μ]
    rw [Measure.prod_restrict]
    rfl
  have hu' : Integrable u ((volume.restrict D).prod (volume.restrict (Icc a b))) := hμ ▸ hu
  calc
    _ ≤ ∫ z, K * u z ∂μ := integral_mono_ae hi.abs hmaj (by
      filter_upwards [hbound] with z hz
      exact (Real.norm_eq_abs (w z)) ▸ hz)
    _ = K * (∫ t in Icc a b, ∫ x in D, u (x,t)) := by
      rw [integral_const_mul, hμ, integral_prod_symm u hu']
    _ ≤ K * (max (b - a) 0 * M) := by
      apply mul_le_mul_of_nonneg_left _ hK
      have h := integral_mono_ae hu'.integral_prod_right (integrable_const M)
        ((ae_restrict_mem measurableSet_Icc).mono fun t ht => hmass t ht)
      simpa only [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
        Real.volume_Icc, ENNReal.toReal_ofReal', max_comm] using h

/-- Structural growth and Hölder on the support of the annular flux. -/
private theorem reception_flux_pairing_bound {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    {μ : Measure (Space n × ℝ)} [IsFiniteMeasure μ] (hμ : μ ≤ volume)
    {G F : Space n × ℝ → HilbertVec n} (hG : MemLp G p.q μ)
    (hF : AEStronglyMeasurable F μ) {K : ℝ} (hK : 0 ≤ K) (hFK : ∀ z, ‖F z‖ ≤ K) :
    Integrable (fun z => inner ℝ (A z (G z)) (F z)) μ ∧
      |∫ z, inner ℝ (A z (G z)) (F z) ∂μ| ≤
        (Λ * K) * ((∫ z, ‖G z‖ ^ p.val ∂μ) ^ (1 / p.conjugate) *
          μ.real univ ^ (1 / p.val)) := by
  let g (z : Space n × ℝ) := ‖G z‖ ^ (p.val - 1)
  have hg (z : Space n × ℝ) : 0 ≤ g z := Real.rpow_nonneg (norm_nonneg _) _
  have hΛ := (IsPStructure.Λ_pos (Λ := Λ) p ν A).le
  have hc : p.val.HolderConjugate p.conjugate := p.real_holder_conjugate
  have hgm : MemLp g (ENNReal.ofReal p.conjugate) μ := by
    have hm := (Equation.Internal.memLp_pFlux p hG).norm
    simpa only [g, Exponent.dual_q, Equation.Internal.norm_pFlux] using hm
  have hgi := hgm.integrable (ENNReal.one_le_ofReal.mpr hc.symm.lt.le)
  have hdom : ∀ᵐ z ∂μ, ‖inner ℝ (A z (G z)) (F z)‖ ≤ (Λ * K) * g z := by
    filter_upwards [ae_mono hμ (IsPStructure.growth (p := p) (Λ := Λ) (𝒜 := A) ν)] with z hz
    calc
      _ ≤ ‖A z (G z)‖ * ‖F z‖ := norm_inner_le_norm _ _
      _ ≤ (Λ * g z) * K :=
        mul_le_mul (hz (G z)) (hFK z) (norm_nonneg _) (mul_nonneg hΛ (hg z))
      _ = _ := mul_right_comm _ _ _
  have hInt : Integrable (fun z => inner ℝ (A z (G z)) (F z)) μ :=
    (hgi.const_mul (Λ * K)).mono'
      ((aestronglyMeasurable_flux p (ν := ν) (Λ := Λ) A hμ hG.aestronglyMeasurable).inner hF) hdom
  refine ⟨hInt, abs_integral_le_integral_abs.trans ?_⟩
  have hpowers : (fun z => g z ^ p.conjugate) = fun z => ‖G z‖ ^ p.val := by
    funext z
    change (‖G z‖ ^ (p.val - 1)) ^ p.conjugate = _
    rw [← Real.rpow_mul (norm_nonneg _)]
    congr 1
    unfold Exponent.conjugate
    field_simp [sub_ne_zero.mpr p.one_lt.ne']
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hc.symm
    (ae_of_all μ hg) (ae_of_all μ fun _ => zero_le_one)
    hgm (memLp_const (1 : ℝ))
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, hpowers] at hh
  calc
    _ ≤ ∫ z, (Λ * K) * g z ∂μ := integral_mono_ae hInt.abs (hgi.const_mul _)
      (by
        filter_upwards [hdom] with z hz
        exact (Real.norm_eq_abs (inner ℝ (A z (G z)) (F z))) ▸ hz)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hh (mul_nonneg hΛ hK)

private theorem reception_flux_intrinsic_scale {n : ℕ} (p : Exponent)
    {r q : ℝ} (hr : 0 < r) (hq : 0 < q) :
    (q ^ (2 : ℕ) * r ^ n) ^ (1 / p.conjugate) *
      (r ^ n * receptionTime p r q) ^ (1 / p.val) = r * (q * r ^ n) := by
  let a := 1 / p.conjugate
  let b := 1 / p.val
  have hab : a + b = 1 := by
    simpa only [a, b, one_div, add_comm] using p.real_holder_conjugate.inv_add_inv_eq_one
  have hqpow : (q ^ (2 : ℕ)) ^ a * (q ^ (2 - p.val)) ^ b = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq.le, ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
    have he : (↑(2 : ℕ) : ℝ) * a + (2 - p.val) * b = 1 := by
      rw [show (↑(2 : ℕ) : ℝ) * a + (2 - p.val) * b = 2 * (a + b) - p.val * b by
        push_cast
        ring, hab, show p.val * b = 1 from mul_one_div_cancel p.pos.ne']
      norm_num
    rw [he, Real.rpow_one]
  have hrpow : (r ^ p.val) ^ b = r := by
    rw [← Real.rpow_mul hr.le, show p.val * b = 1 from mul_one_div_cancel p.pos.ne', Real.rpow_one]
  have hnPow : (r ^ n) ^ a * (r ^ n) ^ b = r ^ n := by
    rw [← Real.rpow_add (pow_pos hr n), hab, Real.rpow_one]
  change (q ^ (2 : ℕ) * r ^ n) ^ a * (r ^ n * (q ^ (2 - p.val) * r ^ p.val)) ^ b = _
  rw [Real.mul_rpow (sq_nonneg q) (pow_nonneg hr.le n),
    Real.mul_rpow (pow_nonneg hr.le n) (by positivity),
    Real.mul_rpow (Real.rpow_nonneg hq.le _) (Real.rpow_nonneg hr.le _)]
  calc
    _ = (r ^ p.val) ^ b * (((q ^ (2 : ℕ)) ^ a * (q ^ (2 - p.val)) ^ b) *
        ((r ^ n) ^ a * (r ^ n) ^ b)) := by ring
    _ = _ := by rw [hrpow, hqpow, hnPow]

set_option linter.unusedVariables false in
/-- The signed reception test recovers source mass and bounds both pairings. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionAnnularMassTest {n : ℕ} (hn : 2 ≤ n) (p :
    Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (H ε : ℝ) (hH : 0 < H) (hε₀
    : 0 < ε) (hε₁ : ε < 1/4) (δ : ℝ) (hδ : 0 < δ ∧ δ < ε) (Cφ Cζ : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (A :
    StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A], ∀ (L r q :
    ℝ) (hL : 4 < L) (hr : 0 < r) (hq : 0 < q) (d : PParabolic.Coefficient.CapacityDatum n) (hd :
    IsReceptionDatum p L r q d) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n
    × ℝ → ℝ) (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation d.domain d.bottom) u G (f)) (hb : ∀ z ∈
    continuation d.domain d.bottom, u z ∈ Icc 0 d.height) (hf : ∀ᵐ z ∂volume.restrict (continuation
    d.domain d.bottom), 0 ≤ f z) (hsupp : tsupport f ⊆ outerSourceBox (n := n) r (receptionTime p r
    q) ε) (hc : ∀ T, d.bottom < T → HasClosedZeroValues d.domain d.bottom T u) (φ : Space n → ℝ) (ζ
    : ℝ → ℝ) (hφ : tsupport (smoothSpatialGradient φ) ⊆ {x | 3*r/2 ≤ spatialLength x ∧ spatialLength
    x ≤ (2-δ)*r}) (hζ : tsupport ζ ⊆ Icc ((-4-2*ε+δ)*(receptionTime p r q))
    ((-2+2*ε-δ)*(receptionTime p r q))) (hφζ : (fun z : Space n × ℝ => φ z.1 * ζ z.2) ∈
    Analysis.smoothTestSubmodule (continuation d.domain d.bottom)) (hidentity : ∀ z ∈ tsupport f, φ
    z.1 * ζ z.2 = 1) (hvalues : (∀ x, φ x ∈ Icc 0 1) ∧ (∀ t, ζ t ∈ Icc 0 1)) (hφsupp : tsupport φ ⊆
    euclideanBall (2*r)) (hgrad : ∀ x, ‖smoothSpatialGradient φ x‖ ≤ Cφ / r) (hderiv : ∀ t, |deriv ζ
    t| ≤ Cζ / (receptionTime p r q)), (∀ t ∈ donorTimes (receptionTime p r q) ε, (∫ x in
    euclideanBall (2*r), u (x, t)) ≤ H * q * r ^ n) →
    let Jt := ∫ z in continuation d.domain d.bottom, u z * φ z.1 * deriv ζ z.2;
    let Jx := ∫ z in continuation d.domain d.bottom, inner ℝ (A z (G z)) (smoothSpatialGradient φ z.1) * ζ z.2;
    (∫ z in continuation d.domain d.bottom, f z) = -Jt + Jx ∧ |Jt| ≤ C * q * r ^ n ∧ |Jx| ≤ C * q * r ^ n := by
  classical
  obtain ⟨C₀, _, hupper⟩ := receptionAnnularUpper hn p hp ν Λ ν₁ H ε hH hε₀ hε₁ δ hδ
  obtain ⟨Ce, hCe, henergy⟩ := receptionAnnularEnergy hn p hp ν Λ ν₁ H ε hH hε₀ hε₁ δ hδ C₀
  let P := max 0 Cφ
  let Z := max 0 Cζ
  let span := 2 + 4 * ε
  let B := (2 : ℝ) ^ n * (volume (euclideanBall (n := n) 1)).toReal * span
  let Ct := Z * span * H
  let Cx := max 0 Λ * P * ((2 * Ce) ^ (1 / p.conjugate) * B ^ (1 / p.val))
  have hP : 0 ≤ P := le_max_left _ _
  have hZ : 0 ≤ Z := le_max_left _ _
  have hspan : 0 < span := by dsimp [span]; linarith only [hε₀]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hCt : 0 ≤ Ct := by dsimp [Ct]; positivity
  let C := 1 + max Ct Cx
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (hCt.trans (le_max_left _ _))
  have hCtC : Ct ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
  have hCxC : Cx ≤ C := (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨C, hC, ?_⟩
  intro A _ L r q hL hr hq d hd u G f hu hb hf hsupp hc φ ζ hφ hζ hφζ hidentity
    hvalues hφsupp hgrad hderiv hmass
  let U := continuation d.domain d.bottom
  let s := receptionTime p r q
  let D := euclideanBall (n := n) (2 * r)
  let a := (-4 - 2 * ε) * s
  let b := (-2 + 2 * ε) * s
  let box := D ×ˢ Icc a b
  let S := tsupport (smoothSpatialGradient φ) ×ˢ tsupport ζ
  let jt (z : Space n × ℝ) := u z * φ z.1 * deriv ζ z.2
  let jx (z : Space n × ℝ) := inner ℝ (A z (G z)) (smoothSpatialGradient φ z.1) * ζ z.2
  change (∫ z in U, f z) = -(∫ z in U, jt z) + (∫ z in U, jx z) ∧
    |∫ z in U, jt z| ≤ C * q * r ^ n ∧ |∫ z in U, jx z| ≤ C * q * r ^ n
  have hsource (z : Space n × ℝ) : f z * (φ z.1 * ζ z.2) = f z := by
    by_cases hz : z ∈ tsupport f
    · rw [hidentity z hz, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hbudget : 0 ≤ C * q * r ^ n := by positivity
  by_cases hφ₀ : φ = 0
  · have hf₀ (z : Space n × ℝ) : f z = 0 := by
      simpa [hφ₀, Pi.zero_apply] using (hsource z).symm
    have hg₀ (x : Space n) : smoothSpatialGradient φ x = 0 := by
      ext i
      simp [hφ₀, smoothSpatialGradient]
    have hjx₀ (z : Space n × ℝ) : jx z = 0 := by simp [jx, hg₀]
    simp [jt, hφ₀, hjx₀, hf₀, hbudget]
  by_cases hζ₀ : ζ = 0
  · have hf₀ (z : Space n × ℝ) : f z = 0 := by
      simpa [hζ₀, Pi.zero_apply] using (hsource z).symm
    simp [jt, jx, hζ₀, hf₀, hbudget]
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hφ₀
  obtain ⟨t, ht⟩ := Function.ne_iff.mp hζ₀
  let Φ : Analysis.smoothTestSubmodule U := ⟨fun z => φ z.1 * ζ z.2, hφζ⟩
  obtain ⟨hφsmooth, hζsmooth⟩ := reception_smooth_factors Φ.property.1 hx ht
  have hs : 0 < s := by dsimp [s, receptionTime]; positivity
  have htime : tsupport ζ ⊆ Icc a b := by
    apply hζ.trans
    exact Icc_subset_Icc (mul_le_mul_of_nonneg_right (by linarith only [hδ.1]) hs.le)
      (mul_le_mul_of_nonneg_right (by linarith only [hδ.1]) hs.le)
  have hSBox : S ⊆ box := by
    intro z hz
    refine ⟨?_, htime hz.2⟩
    exact (hφ hz.1).2.trans_lt (mul_lt_mul_of_pos_right (by linarith only [hδ.1]) hr)
  have hjt₀ (z : Space n × ℝ) (hz : z ∉ box) : jt z = 0 := by
    by_cases hx : z.1 ∈ D
    · have ht : z.2 ∉ tsupport ζ := fun ht => hz ⟨hx, htime ht⟩
      simp only [jt, deriv_of_notMem_tsupport ht, mul_zero]
    · have hx' : z.1 ∉ tsupport φ := fun hmem => hx (hφsupp hmem)
      simp only [jt, image_eq_zero_of_notMem_tsupport hx', mul_zero, zero_mul]
  have hjx₀ (z : Space n × ℝ) (hz : z ∉ S) : jx z = 0 := by
    by_cases hx : z.1 ∈ tsupport (smoothSpatialGradient φ)
    · have ht : z.2 ∉ tsupport ζ := fun ht => hz ⟨hx, ht⟩
      simp only [jx, image_eq_zero_of_notMem_tsupport ht, mul_zero]
    · simp only [jx, image_eq_zero_of_notMem_tsupport hx, inner_zero_right, zero_mul]
  let lo := (-9 / 2 : ℝ) * s
  have hlo : lo < a := mul_lt_mul_of_pos_right (by linarith only [hε₁]) hs
  have hhi : b < s := by
    dsimp only [b]
    exact (mul_lt_mul_of_pos_right (show -2 + 2 * ε < 1 by linarith only [hε₁]) hs).trans_eq
      (one_mul s)
  have hlos : lo < s := by
    dsimp only [lo]
    linarith only [hs]
  have hb₀ : d.bottom < lo := by
    rw [hd.2.1]
    change -5 * s < lo
    dsimp only [lo]
    linarith only [hs]
  have hR : 2 * r < 8 * L * r :=
    mul_lt_mul_of_pos_right (by linarith only [hL]) hr
  have hDclosed : closure D ⊆ d.domain.carrier := by
    rw [hd.1]
    exact Regularity.Internal.LocalEnergy.Entropy.Estimate.closure_euclideanBall_subset hR
  have hD := Analysis.isOpen_euclideanBall (n := n) (2 * r)
  have hcD := (Analysis.isBounded_euclideanBall (n := n) (2 * r)).isCompact_closure
  have hclosed : closure D ×ˢ Icc lo s ⊆ U :=
    fun z hz => ⟨hDclosed hz.1, hb₀.trans_le hz.2.1⟩
  have hboxCyl : box ⊆ spaceTimeCylinder D lo s :=
    fun z hz => ⟨hz.1, hlo.trans_le hz.2.1, hz.2.2.trans_lt hhi⟩
  have hboxU : box ⊆ U := fun z hz =>
    hclosed ⟨subset_closure hz.1, Ioo_subset_Icc_self (hboxCyl hz).2⟩
  have hμCyl : cylinderMeasure D lo s = volume.restrict (spaceTimeCylinder D lo s) := by
    change (volume.restrict D).prod (volume.restrict (Ioo lo s)) = _
    rw [Measure.prod_restrict]
    rfl
  have hlocal := hu.1.rawEnergy.2.2 D hD hcD lo s hlos hclosed
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (Analysis.isBounded_euclideanBall (2 * r)).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo lo s)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (cylinderMeasure D lo s) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo lo s))))
  have huBox : IntegrableOn u box :=
    (hlocal.value_memLp.integrable p.q_one_lt.le).mono_measure
      (hμCyl ▸ Measure.restrict_mono hboxCyl le_rfl)
  have hboxMeas : MeasurableSet box := hD.measurableSet.prod measurableSet_Icc
  have huBox0 : 0 ≤ᵐ[volume.restrict box] u :=
    (ae_restrict_mem hboxMeas).mono fun z hz => (hb z (hboxU hz)).1
  have htimeBound : ∀ t, |deriv ζ t| ≤ Z / s :=
    fun t => (hderiv t).trans (div_le_div_of_nonneg_right (le_max_right _ _) hs.le)
  obtain ⟨hitBox, htBound⟩ := reception_time_pairing_bound (div_nonneg hZ hs.le) huBox huBox0
    hφsmooth.continuous (hζsmooth.continuous_deriv (by simp)) hvalues.1 htimeBound hmass
  obtain ⟨hit, htEq⟩ :=
    reception_localize_integral hu.1.isOpen.measurableSet hboxU hitBox hjt₀
  have hspanEq : b - a = span * s := by dsimp only [a, b, span]; ring
  have htFinal : |∫ z in U, jt z| ≤ Ct * (q * r ^ n) := by
    rw [htEq]
    refine htBound.trans_eq ?_
    rw [hspanEq, max_eq_left (mul_nonneg hspan.le hs.le)]
    dsimp only [Ct]
    calc
      _ = (Z / s * s) * (span * H * (q * r ^ n)) := by ring
      _ = _ := by rw [div_mul_cancel₀ _ hs.ne']; ring
  obtain ⟨V, hVo, hSV, hVU, hroom, hUV⟩ :=
    hupper A L r q hL hr hq d hd u G f hu hb hf hsupp hc φ ζ hφ hζ hmass
  obtain ⟨hE, hscale⟩ :=
    henergy A L r q hL hr hq d hd u G f hu hb hf hsupp hc φ ζ hφ hζ V ⟨hVo, hSV, hVU⟩
      hroom hUV hmass
  have hES : gradientEnergy p S G ≤ (2 * Ce) * (q ^ (2 : ℕ) * r ^ n) := by
    rw [hscale] at hE
    refine hE.trans_eq ?_
    ring
  let μ := (volume : Measure (Space n × ℝ)).restrict S
  have hG : MemLp G p.q μ :=
    hlocal.gradient_memLp.mono_measure
      (hμCyl ▸ Measure.restrict_mono (hSBox.trans hboxCyl) le_rfl)
  have hboxVol : (volume : Measure (Space n × ℝ)) box =
      (volume D) * (volume (Icc a b)) := by
    exact Measure.prod_prod _ _
  have hboxTop : (volume : Measure (Space n × ℝ)) box ≠ ⊤ := by
    rw [hboxVol]
    exact ENNReal.mul_ne_top (Analysis.isBounded_euclideanBall (2 * r)).measure_lt_top.ne
      measure_Icc_lt_top.ne
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    ((measure_mono hSBox).trans_lt (lt_top_iff_ne_top.mpr hboxTop)).ne
  have hVolD : (volume D).toReal = ((2 : ℝ) ^ n * (volume (euclideanBall (n := n) 1)).toReal) *
      r ^ n := by
    change (volume (euclideanBall (n := n) (2 * r))).toReal = _
    rw [← FunctionSpaces.Internal.quantitativePhysicalBall_zero,
      Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal
      _ (by positivity), mul_pow]
    ring
  have hVol : μ.real univ ≤ B * (r ^ n * s) := by
    rw [Measure.real, Measure.restrict_apply_univ]
    calc
      _ ≤ (volume box).toReal := measureReal_mono hSBox hboxTop
      _ = _ := by
        rw [hboxVol, ENNReal.toReal_mul, Real.volume_Icc, ENNReal.toReal_ofReal
          (by rw [hspanEq]; positivity), hVolD, hspanEq]
        dsimp only [B]
        ring
  let F (z : Space n × ℝ) := ζ z.2 • smoothSpatialGradient φ z.1
  have hF : Continuous F :=
    (hζsmooth.continuous.comp continuous_snd).smul
      ((continuous_spatialGradient (hφsmooth.of_le (by norm_num))).comp continuous_fst)
  have hFK (z : Space n × ℝ) : ‖F z‖ ≤ P / r := by
    change ‖ζ z.2 • smoothSpatialGradient φ z.1‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (hvalues.2 z.2).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hvalues.2 z.2).2).trans
      ((hgrad z.1).trans (div_le_div_of_nonneg_right (le_max_right _ _) hr.le))
  obtain ⟨hixS, hxBound⟩ := reception_flux_pairing_bound p (ν := ν) (Λ := Λ) A
    (μ := μ) Measure.restrict_le_self hG hF.aestronglyMeasurable (div_nonneg hP hr.le) hFK
  have hFj (z : Space n × ℝ) : inner ℝ (A z (G z)) (F z) = jx z := by
    simp only [F, jx, inner_smul_right, mul_comm]
  simp only [hFj] at hixS hxBound
  obtain ⟨hix, hxEq⟩ :=
    reception_localize_integral hu.1.isOpen.measurableSet (hSBox.trans hboxU) hixS hjx₀
  have hΛ : 0 ≤ Λ := (IsPStructure.Λ_pos (Λ := Λ) p ν A).le
  have hE0 : 0 ≤ gradientEnergy p S G := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hxFinal : |∫ z in U, jx z| ≤ Cx * (q * r ^ n) := by
    rw [hxEq]
    refine hxBound.trans ?_
    have h₁ := Real.rpow_le_rpow hE0 hES (one_div_nonneg.mpr p.real_holder_conjugate.symm.pos.le)
    have h₂ := Real.rpow_le_rpow ENNReal.toReal_nonneg hVol (one_div_nonneg.mpr p.pos.le)
    change Λ * (P / r) * ((gradientEnergy p S G) ^ (1 / p.conjugate) *
      μ.real univ ^ (1 / p.val)) ≤ _
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul h₁ h₂ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
        (Real.rpow_nonneg (by positivity) _)) (mul_nonneg hΛ (div_nonneg hP hr.le))).trans_eq ?_
    rw [Real.mul_rpow (by positivity : 0 ≤ 2 * Ce) (by positivity : 0 ≤ q ^ (2 : ℕ) * r ^ n),
      Real.mul_rpow hB (by positivity : 0 ≤ r ^ n * s)]
    have hsc := reception_flux_intrinsic_scale (n := n) p hr hq
    change (q ^ (2 : ℕ) * r ^ n) ^ (1 / p.conjugate) *
      (r ^ n * s) ^ (1 / p.val) = _ at hsc
    calc
      _ = (Λ * P * ((2 * Ce) ^ (1 / p.conjugate) * B ^ (1 / p.val))) *
          (((q ^ (2 : ℕ) * r ^ n) ^ (1 / p.conjugate) * (r ^ n * s) ^ (1 / p.val)) / r) := by ring
      _ = _ := by
        rw [hsc, mul_comm r (q * r ^ n), mul_div_cancel_right₀ _ hr.ne']
        simp only [Cx, max_eq_right hΛ]
  have heq := hu.2 Φ
  have htest (z : Space n × ℝ) : weakIntegrand A u G Φ z = -jt z + jx z := by
    change weakIntegrand A u G (Equation.Internal.LocalEnergy.Weak.Trace.productTest φ ζ) z = _
    rw [weakIntegrand, Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative
      hφsmooth hζsmooth, Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient
      hφsmooth hζsmooth, inner_smul_right]
    simp only [jt, jx]
    ring
  change (∫ z in U, weakIntegrand A u G Φ z) = ∫ z in U, f z * (φ z.1 * ζ z.2) at heq
  simp only [htest, hsource] at heq
  have hit' : Integrable jt (volume.restrict U) := hit
  have hix' : Integrable jx (volume.restrict U) := hix
  change (∫ z, (-jt) z + jx z ∂volume.restrict U) = _ at heq
  rw [integral_add hit'.neg hix'] at heq
  simp only [Pi.neg_apply, integral_neg] at heq
  refine ⟨heq.symm, ?_, ?_⟩
  · exact htFinal.trans ((mul_le_mul_of_nonneg_right hCtC (show 0 ≤ q * r ^ n by positivity)).trans_eq
      (mul_assoc C q (r ^ n)).symm)
  · exact hxFinal.trans ((mul_le_mul_of_nonneg_right hCxC (show 0 ≤ q * r ^ n by positivity)).trans_eq
      (mul_assoc C q (r ^ n)).symm)

set_option linter.unusedVariables false in
/-- Uniformly bound the total reception source mass from the donor slice integrals. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionMassFromAverages {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (H ε : ℝ) (hH : 0 < H) (hε₀ : 0 < ε) (hε₁ : ε < 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
    ∀ (L r q : ℝ) (hL : 4 < L) (hr : 0 < r) (hq : 0 < q)
    (d : PParabolic.Coefficient.CapacityDatum n) (hd : IsReceptionDatum p L r q d)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation d.domain d.bottom) u G (f))
    (hb : ∀ z ∈ continuation d.domain d.bottom, u z ∈ Icc 0 d.height)
    (hf : ∀ᵐ z ∂volume.restrict (continuation d.domain d.bottom), 0 ≤ f z)
    (hsupp : tsupport f ⊆ outerSourceBox (n := n) r (receptionTime p r q) ε)
    (hc : ∀ T, d.bottom < T → HasClosedZeroValues d.domain d.bottom T u) ,
    (∀ t ∈ donorTimes (receptionTime p r q) ε, (∫ x in euclideanBall (2*r), u (x, t)) ≤
      H * q * r ^ n) → (∫ z in continuation d.domain d.bottom, f z) ≤ C * q * r ^ n := by
  obtain ⟨K, δ, _, hδ, hδε, hcutoffs⟩ := receptionSourceCutoffs (n := n) ε hε₀ hε₁
  obtain ⟨C₀, hC₀, htest⟩ := receptionAnnularMassTest hn p hp ν Λ ν₁ H ε hH hε₀ hε₁
    δ ⟨hδ, hδε⟩ K K
  refine ⟨2 * C₀, by positivity, ?_⟩
  intro A _ L r q hL hr hq d hd u G f hu hb hf hsupp hc hmass
  let s := receptionTime p r q
  have hs : 0 < s := by dsimp [s, receptionTime]; positivity
  obtain ⟨φ, ζ, hφsmooth, hζsmooth, hφvalues, hζvalues, hφsupp, hcφ, _, hgrad, hcζ, _, _,
    hderiv, hφmargin, hζmargin, hone, _⟩ := hcutoffs r s hr hs
  have hradius : 2 * r < 8 * L * r :=
    mul_lt_mul_of_pos_right (by linarith only [hL]) hr
  have hbottom : d.bottom < (-4 - 2 * ε + δ) * s := by
    rw [hd.2.1]
    exact mul_lt_mul_of_pos_right (by linarith only [hε₁, hδ]) hs
  have hproduct : (fun z : Space n × ℝ => φ z.1 * ζ z.2) ∈
      Analysis.smoothTestSubmodule (continuation d.domain d.bottom) := by
    refine ⟨Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hφsmooth hζsmooth,
      Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcφ hcζ, ?_⟩
    intro z hz
    have hz' := Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest
      (ψ := φ) (φ := ζ) hz
    refine ⟨?_, hbottom.trans_le (hζmargin hz'.2).1⟩
    rw [hd.1]
    exact (show spatialLength z.1 < 2 * r from hφsupp hz'.1).trans hradius
  obtain ⟨hmassEq, ht, hx⟩ :=
    htest A L r q hL hr hq d hd u G f hu hb hf hsupp hc φ ζ hφmargin hζmargin hproduct
      (fun z hz => hone z (hsupp hz)) ⟨hφvalues, hζvalues⟩ hφsupp hgrad hderiv hmass
  rw [hmassEq]
  calc
    _ ≤ _ := add_le_add (neg_le_abs _) (le_abs_self _)
    _ ≤ _ := add_le_add ht hx
    _ = _ := by ring

set_option linter.unusedVariables false in
/-- In dimension at least two and the Wiener exponent range, a bounded nonnegative structural weak
solution on the reception continuation with zero data, nonnegative source supported in the
prescribed box, and source mass above the donor bound has large slice integrals at a
positive-measure set of donor times. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionLargeLebesgueSlice {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (H ε : ℝ) (hH : 0 < H) (hε₀ : 0 < ε) (hε₁ : ε < 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
    ∀ (L r q : ℝ) (hL : 4 < L) (hr : 0 < r) (hq : 0 < q)
    (d : PParabolic.Coefficient.CapacityDatum n) (hd : IsReceptionDatum p L r q d)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation d.domain d.bottom) u G (f))
    (hb : ∀ z ∈ continuation d.domain d.bottom, u z ∈ Icc 0 d.height)
    (hf : ∀ᵐ z ∂volume.restrict (continuation d.domain d.bottom), 0 ≤ f z)
    (hsupp : tsupport f ⊆ outerSourceBox (n := n) r (receptionTime p r q) ε)
    (hc : ∀ T, d.bottom < T → HasClosedZeroValues d.domain d.bottom T u),
    C * q * r ^ n < (∫ z in continuation d.domain d.bottom, f z) →
    0 < volume {t ∈ donorTimes (receptionTime p r q) ε |
      H * q * r ^ n < (∫ x in euclideanBall (2*r), u (x, t))} ∧
    ∀ E : Set ℝ, (∀ᵐ t ∂volume.restrict (donorTimes (receptionTime p r q) ε), t ∈ E) →
      ∃ t ∈ donorTimes (receptionTime p r q) ε, t ∈ E ∧
        H * q * r ^ n < (∫ x in euclideanBall (2*r), u (x, t)) := by
  obtain ⟨C, hC, hmass⟩ := receptionMassFromAverages hn p hp ν Λ ν₁ H ε hH hε₀ hε₁
  refine ⟨C, hC, ?_⟩
  intro A _ L r q hL hr hq d hd u G f hu hb hf hsupp hc hlarge
  let s := receptionTime p r q
  let a := (-4 - 2 * ε) * s
  let b := (-2 + 2 * ε) * s
  let B := euclideanBall (n := n) (2 * r)
  let m := fun t : ℝ => ∫ x in B, u (x,t)
  let k := H * q * r ^ n
  let S := {t ∈ Icc a b | k < m t}
  have ht₀ : ∃ t ∈ Icc a b, k < m t := by
    by_contra! hsmall
    exact hlarge.not_ge (hmass A L r q hL hr hq d hd u G f hu hb hf hsupp hc hsmall)
  have hs : 0 < s := by dsimp [s, receptionTime]; positivity
  have hab : a < b := mul_lt_mul_of_pos_right (by linarith only [hε₀]) hs
  have hba : d.bottom < a := by
    rw [hd.2.1]
    exact mul_lt_mul_of_pos_right (by linarith only [hε₁]) hs
  have hBall : B ⊆ d.domain.carrier := by
    rw [hd.1]
    intro x hx
    exact (show spatialLength x < 2 * r from hx).trans
      (mul_lt_mul_of_pos_right (by linarith only [hL]) hr)
  have hclosed := (hc b (hba.trans hab)).1
  have hB : IsOpen B := Analysis.isOpen_euclideanBall _
  let μ := (volume : Measure (Space n)).restrict B
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (Analysis.isBounded_euclideanBall (2 * r)).measure_lt_top.ne
  have hμ : ∀ᵐ x ∂μ, x ∈ B := ae_restrict_mem hB.measurableSet
  have hfit {x : Space n} {t : ℝ} (hx : x ∈ B) (ht : t ∈ Icc a b) :
      (x,t) ∈ closure d.domain.carrier ×ˢ Icc d.bottom b :=
    ⟨subset_closure (hBall hx), (hba.le.trans ht.1), ht.2⟩
  have hm : ContinuousOn m (Icc a b) := by
    refine continuousOn_of_dominated (μ := μ) (F := fun t x => u (x,t)) (bound := fun _ => d.height) ?_ ?_
      (integrable_const _) ?_
    · intro t ht
      exact (hclosed.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx => hfit hx ht)).aestronglyMeasurable hB.measurableSet
    · intro t ht
      filter_upwards [hμ] with x hx
      have hv := hb (x,t) ⟨hBall hx, hba.trans_le ht.1⟩
      simpa only [Real.norm_of_nonneg hv.1] using hv.2
    · filter_upwards [hμ] with x hx
      exact hclosed.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ ht => hfit hx ht)
  obtain ⟨t₀, htI, htm⟩ := ht₀
  obtain ⟨O, hO, htO, hsub⟩ := continuousOn_iff.mp hm t₀ htI (Ioi k) isOpen_Ioi htm
  have htcl : t₀ ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
  have hne := mem_closure_iff.mp htcl O hO htO
  have hpos : 0 < volume S := ((hO.inter isOpen_Ioo).measure_pos volume hne).trans_le
    (measure_mono (fun _ ht => ⟨Ioo_subset_Icc_self ht.2, hsub ⟨ht.1, Ioo_subset_Icc_self ht.2⟩⟩))
  refine ⟨hpos, ?_⟩
  intro E hE
  by_contra hnone
  have hnull : volume {t : ℝ | ¬ (t ∈ Icc a b → t ∈ E)} = 0 :=
    ae_iff.mp ((ae_restrict_iff' measurableSet_Icc).mp hE)
  apply hpos.ne'
  refine measure_mono_null ?_ hnull
  intro t ht hgood
  exact hnone ⟨t, ht.1, hgood ht.1, ht.2⟩

set_option linter.unusedVariables false in
/-- Fix the persistence radius and the initial mass threshold for the degenerate Harnack clock. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionDegenerateConstants {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1/4) (κ C₁ C₂ : ℝ)
    (hκ : 0 < κ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ L H : ℝ, 4 < L ∧ 0 < H ∧ 2 ≤ κ * (2 * L) ^ p.val ∧
    ∀ Cmass : ℝ, 0 < Cmass → ∃ Cstar : ℝ, Cmass < Cstar ∧
    ∀ r q t h : ℝ, 0 < r → 0 < q → t ∈ donorTimes (receptionTime p r q) ε →
      H*q / (volume (euclideanBall (n := n) L)).toReal < h →
      let θ := min (-(receptionTime p r q) - t) (C₁ * (L*r)^p.val * h^(2-p.val));
      ((C₁ * (L*r)^p.val / (-(receptionTime p r q)-t)) ^ (1/(p.val-2))) + 2*C₂*q ≤ h ∧
        θ < -(receptionTime p r q)-t := by
  let L : ℝ := max 5 (2 / κ)
  have hL₅ : 5 ≤ L := le_max_left _ _
  have hL : 4 < L := by linarith only [hL₅]
  have hLpos : 0 < L := by linarith only [hL]
  have hκL : 2 ≤ κ * L := by
    rw [mul_comm κ L]
    exact (div_le_iff₀ hκ).mp (le_max_right _ _)
  have hLp : 2 * L ≤ (2 * L) ^ p.val :=
    Real.self_le_rpow_of_one_le (by linarith only [hL]) (by linarith only [hp])
  have hclock : 2 ≤ κ * (2 * L) ^ p.val :=
    hκL.trans (mul_le_mul_of_nonneg_left ((show L ≤ 2 * L by linarith only [hL]).trans hLp) hκ.le)
  let V := (volume (euclideanBall (n := n) L)).toReal
  have hV : 0 < V := ENNReal.toReal_pos
    (Regularity.LocalEnergy.Moser.volume_euclideanBall_pos hLpos).ne'
    (Analysis.isBounded_euclideanBall L).measure_lt_top.ne
  let a := p.val - 2
  have ha : 0 < a := sub_pos.mpr hp
  let K := (2 * C₁ * L ^ p.val) ^ (1 / a)
  have hK : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  let H := (K + 2 * C₂) * V
  have hH : 0 < H := by dsimp only [H]; positivity
  refine ⟨L, H, hL, hH, hclock, ?_⟩
  intro Cmass _
  refine ⟨Cmass + 1, lt_add_one Cmass, ?_⟩
  intro r q t h hr hq ht hh
  let s := receptionTime p r q
  let D := -s - t
  let M := C₁ * (L * r) ^ p.val
  have hs : 0 < s := by dsimp [s, receptionTime]; positivity
  have hD : s / 2 ≤ D := by
    have ht' : t ≤ (-2 + 2 * ε) * s := ht.2
    have ht'' : t ≤ -(3 / 2) * s :=
      ht'.trans (mul_le_mul_of_nonneg_right (by linarith only [hε₁]) hs.le)
    dsimp only [D]
    linarith only [ht'']
  have hDpos : 0 < D := (half_pos hs).trans_le hD
  have hM : 0 < M := mul_pos hC₁ (Real.rpow_pos_of_pos (mul_pos hLpos hr) _)
  have hhK : (K + 2 * C₂) * q < h := by
    change H * q / V < h at hh
    rwa [show H * q / V = (K + 2 * C₂) * q by
      rw [show H * q = ((K + 2 * C₂) * q) * V by dsimp only [H]; ring,
        mul_div_cancel_right₀ _ hV.ne']] at hh
  have hKq : 0 < K * q := mul_pos hK hq
  have hhq : K * q < h :=
    (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (by positivity)) hq).trans hhK
  have hscale : (K * q) ^ a * (s / 2) = M := by
    have hKpow : K ^ a = 2 * C₁ * L ^ p.val := by
      dsimp only [K]
      rw [one_div, Real.rpow_inv_rpow (by positivity) ha.ne']
    have hqpow : q ^ a * q ^ (2 - p.val) = 1 := by
      rw [← Real.rpow_add hq, show a + (2 - p.val) = 0 by dsimp only [a]; ring, Real.rpow_zero]
    dsimp only [s, receptionTime, M]
    rw [Real.mul_rpow hK.le hq.le, hKpow, Real.mul_rpow hLpos.le hr.le]
    calc
      _ = C₁ * (L ^ p.val * r ^ p.val) * (q ^ a * q ^ (2 - p.val)) := by ring
      _ = _ := by rw [hqpow, mul_one]
  have hratio : M / D ≤ (K * q) ^ a := by
    rw [div_le_iff₀ hDpos, ← hscale]
    exact mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg hKq.le _)
  have hcorr : (M / D) ^ (1 / a) ≤ K * q := by
    have hpow := Real.rpow_le_rpow (div_nonneg hM.le hDpos.le) hratio
      (one_div_nonneg.mpr ha.le)
    rw [one_div, Real.rpow_rpow_inv hKq.le ha.ne'] at hpow
    simpa only [one_div] using hpow
  change (M / D) ^ (1 / a) + 2 * C₂ * q ≤ h ∧ min D (M * h ^ (2 - p.val)) < D
  constructor
  · calc
      _ ≤ K * q + 2 * C₂ * q := add_le_add hcorr le_rfl
      _ = (K + 2 * C₂) * q := (add_mul _ _ _).symm
      _ ≤ h := hhK.le
  · have hhpos : 0 < h := hKq.trans hhq
    have hshort : M / D < h ^ a := hratio.trans_lt (Real.rpow_lt_rpow hKq.le hhq ha)
    have hshort' : M / h ^ a < D := (div_lt_iff₀ (Real.rpow_pos_of_pos hhpos _)).mpr
      (((div_lt_iff₀ hDpos).mp hshort).trans_eq (mul_comm _ _))
    apply (min_le_right _ _).trans_lt
    rwa [show 2 - p.val = -a by dsimp only [a]; ring, Real.rpow_neg hhpos.le, ← div_eq_mul_inv]

set_option linter.unusedVariables false in
/-- Select a Harnack-admissible donor time and obtain the pointwise receiver plateau. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionDegenerateHarnackSlice {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1/4) (κ C₁ C₂ L H Cstar : ℝ)
    (hκ : 0 < κ) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hL : 4 < L)
    (hfit : 2 ≤ κ*(2*L)^p.val) (hH : 0 < H) (hCstar : 0 < Cstar)
    (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] :
    ∀ (r q : ℝ), 0 < r → 0 < q →
    ∀ (d : PParabolic.Coefficient.CapacityDatum n), IsReceptionDatum p L r q d →
    ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation d.domain d.bottom) u G (f))
    (hb : ∀ z ∈ continuation d.domain d.bottom, u z ∈ Icc 0 d.height)
    (hf : ∀ᵐ z ∂volume.restrict (continuation d.domain d.bottom), 0 ≤ f z)
    (hsupp : tsupport f ⊆ outerSourceBox (n := n) r (receptionTime p r q) ε)
    (hc : ∀ T, d.bottom < T → HasClosedZeroValues d.domain d.bottom T u),
    Cstar*q*r^n < (∫ z in continuation d.domain d.bottom, f z) →
    (∀ E : Set ℝ, (∀ᵐ t ∂volume.restrict (donorTimes (receptionTime p r q) ε), t ∈ E) →
      ∃ t ∈ donorTimes (receptionTime p r q) ε, t ∈ E ∧
        H * q * r ^ n < (∫ x in euclideanBall (2*r), u (x,t))) →
    (∀ᵐ t ∂volume.restrict (donorTimes (receptionTime p r q) ε),
      let h := sliceAverage (euclideanBall (L*r)) u t; 0 < h →
      let θ := min (-(receptionTime p r q) - t) (C₁ * (L*r)^p.val * h^(2-p.val));
      (h : EReal) ≤ (((C₁ * (L*r)^p.val / (-(receptionTime p r q)-t)) ^ (1/(p.val-2))) : ℝ) +
        (C₂ : EReal) * essInf (fun z => (u z : EReal)) (volume.restrict
          (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (4*L*r)) (t+θ/2) (t+θ)))) →
    (∀ t ∈ donorTimes (receptionTime p r q) ε,
      let h := sliceAverage (euclideanBall (L*r)) u t;
      H*q / (volume (euclideanBall (n := n) L)).toReal < h →
      let θ := min (-(receptionTime p r q) - t) (C₁ * (L*r)^p.val * h^(2-p.val));
      ((C₁ * (L*r)^p.val / (-(receptionTime p r q)-t)) ^ (1/(p.val-2))) + 2*C₂*q ≤ h ∧
        θ < -(receptionTime p r q)-t) →
    ∃ t ∈ donorTimes (receptionTime p r q) ε,
      let h := sliceAverage (euclideanBall (L*r)) u t;
      let θ := min (-(receptionTime p r q) - t) (C₁ * (L*r)^p.val * h^(2-p.val));
      H*q / (volume (euclideanBall (n := n) L)).toReal < h ∧
      ∃ σ ∈ Ioo (t + θ/2) (t + θ), σ < -(receptionTime p r q) ∧
        (∀ z ∈ spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (4*L*r))
          (t+θ/2) (t+θ), 2*q ≤ u z) ∧
        (∀ x ∈ euclideanBall (4*L*r), 2*q ≤ u (x,σ)) := by
  intro r q hr hq d hd u G f _ hb _ _ hc _ hdonor hHarnack hclock
  let good := {t : ℝ |
    let h := sliceAverage (euclideanBall (L*r)) u t
    0 < h →
      let θ := min (-(receptionTime p r q) - t) (C₁ * (L*r)^p.val * h^(2-p.val))
      (h : EReal) ≤ (((C₁ * (L*r)^p.val / (-(receptionTime p r q)-t)) ^ (1/(p.val-2))) : ℝ) +
        (C₂ : EReal) * essInf (fun z => (u z : EReal)) (volume.restrict
          (spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (4*L*r)) (t+θ/2) (t+θ)))}
  obtain ⟨t, ht, hEstimate, hlarge⟩ := hdonor good hHarnack
  let s := receptionTime p r q
  let B := euclideanBall (n := n) (L * r)
  let V := (volume (euclideanBall (n := n) L)).toReal
  let h := sliceAverage B u t
  let θ := min (-s - t) (C₁ * (L * r) ^ p.val * h ^ (2 - p.val))
  let correction := (C₁ * (L * r) ^ p.val / (-s - t)) ^ (1 / (p.val - 2))
  have hs : 0 < s := by dsimp [s, receptionTime]; positivity
  have hLpos : 0 < L := by linarith only [hL]
  have hbt : d.bottom < t := by
    rw [hd.2.1]
    exact (mul_lt_mul_of_pos_right (by linarith only [hε₁]) hs).trans_le ht.1
  have hts : t < -s := by
    have hu : t ≤ (-2 + 2 * ε) * s := ht.2
    exact hu.trans_lt (by
      calc
        _ < (-1) * s := mul_lt_mul_of_pos_right (by linarith only [hε₁]) hs
        _ = _ := neg_one_mul s)
  have hclosed := (hc (-s) (hbt.trans hts)).1
  have hB : IsOpen B := Analysis.isOpen_euclideanBall _
  have hBD : B ⊆ d.domain.carrier := by
    rw [hd.1]
    intro x hx
    exact (show spatialLength x < L * r from hx).trans
      (mul_lt_mul_of_pos_right (by linarith only [hLpos]) hr)
  have hslice : ContinuousOn (fun x => u (x,t)) B :=
    hclosed.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨subset_closure (hBD hx), hbt.le, hts.le⟩)
  have hvalues : ∀ x ∈ B, u (x,t) ∈ Icc 0 d.height :=
    fun x hx => hb (x,t) ⟨hBD hx, hbt⟩
  have hAE : ∀ᵐ x ∂volume.restrict B, x ∈ B := ae_restrict_mem hB.measurableSet
  have hi : IntegrableOn (fun x => u (x,t)) B := by
    let : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr
      (Analysis.isBounded_euclideanBall (L * r)).measure_lt_top.ne
    apply Integrable.of_bound (hslice.aestronglyMeasurable hB.measurableSet) d.height
    filter_upwards [hAE] with x hx
    have hv := hvalues x hx
    simpa only [Real.norm_of_nonneg hv.1] using hv.2
  have hBsub : euclideanBall (n := n) (2 * r) ⊆ B :=
    fun _ hx => (show spatialLength _ < 2 * r from hx).trans
      (mul_lt_mul_of_pos_right (by linarith only [hL]) hr)
  have hmass : H * q * r ^ n < ∫ x in B, u (x,t) :=
    hlarge.trans_le (setIntegral_mono_set hi (hAE.mono fun x hx => (hvalues x hx).1)
      (Eventually.of_forall hBsub))
  have hvol (R : ℝ) (hR : 0 < R) : (volume (euclideanBall (n := n) R)).toReal =
      R ^ n * (volume (euclideanBall (n := n) 1)).toReal := by
    simpa only [FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      Regularity.Internal.LocalEnergy.Upper.Continuous.Degenerate.physicalBall_volume_toReal
        (0 : Space n) hR
  have hscale : (volume B).toReal = V * r ^ n := by
    change (volume (euclideanBall (n := n) (L * r))).toReal =
      (volume (euclideanBall (n := n) L)).toReal * r ^ n
    rw [hvol (L * r) (mul_pos hLpos hr), hvol L hLpos, mul_pow]
    ring
  have hV : 0 < V := ENNReal.toReal_pos
    (Regularity.LocalEnergy.Moser.volume_euclideanBall_pos hLpos).ne'
    (Analysis.isBounded_euclideanBall L).measure_lt_top.ne
  have hVB : 0 < (volume B).toReal := by
    rw [hscale]
    exact mul_pos hV (pow_pos hr n)
  have hh : H * q / V < h := by
    change H * q / V < (volume B).toReal⁻¹ * ∫ x in B, u (x,t)
    rw [← div_eq_inv_mul, div_lt_div_iff₀ hV hVB, hscale, mul_comm V (r ^ n), ← mul_assoc]
    exact mul_lt_mul_of_pos_right hmass hV
  have hhpos : 0 < h := (div_pos (mul_pos hH hq) hV).trans hh
  have hθ : 0 < θ := lt_min (sub_pos.mpr hts)
    (mul_pos (mul_pos hC₁ (Real.rpow_pos_of_pos (mul_pos hLpos hr) _))
      (Real.rpow_pos_of_pos hhpos _))
  have harith : correction + 2 * C₂ * q ≤ h ∧ θ < -s - t := hclock t ht hh
  have hstop : t + θ < -s := by linarith only [harith.2]
  let W := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (4 * L * r))
    (t + θ / 2) (t + θ)
  have hW : IsOpen W := (isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo
  have hWH : W ⊆ closure d.domain.carrier ×ˢ Icc d.bottom (-s) := by
    intro z hz
    refine ⟨subset_closure ?_, ?_, hz.2.2.le.trans hstop.le⟩
    · have hx : z.1 ∈ quantitativePhysicalBall (0 : Space n) (4 * L * r) := hz.1
      rw [FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hx
      rw [hd.1]
      exact (show spatialLength z.1 < 4 * L * r from hx).trans
        (mul_lt_mul_of_pos_right (by linarith only [hLpos]) hr)
    · have hz' : t + θ / 2 < z.2 := hz.2.1
      linarith only [hbt, hθ, hz']
  have hineq : (h : EReal) ≤ (correction : EReal) + (C₂ : EReal) *
      essInf (fun z => (u z : EReal)) (volume.restrict W) := hEstimate hhpos
  have hplateauAE : ∀ᵐ z ∂volume.restrict W, 2 * q ≤ u z := by
    filter_upwards [ae_essInf_le (μ := volume.restrict W) (f := fun z => (u z : EReal))]
      with z hz
    have hz' := hineq.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hz (EReal.coe_nonneg.mpr hC₂.le)) (correction : EReal))
    have hzreal : h ≤ correction + C₂ * u z := by exact_mod_cast hz'
    have hmul : C₂ * (2 * q) ≤ C₂ * u z := by
      rw [show C₂ * (2 * q) = 2 * C₂ * q by ring]
      exact (le_of_add_le_add_left (harith.1.trans hzreal))
    exact (mul_le_mul_iff_right₀ hC₂).mp hmul
  have hplateau : ∀ z ∈ W, 2 * q ≤ u z := by
    have heq : (fun z => max (2 * q) (u z)) =ᵐ[volume.restrict W] u :=
      hplateauAE.mono fun _ hz => max_eq_right hz
    have hcont := hclosed.mono hWH
    have hmax : ContinuousOn (fun z => max (2 * q) (u z)) W :=
      continuous_max.comp_continuousOn (continuousOn_const.prodMk hcont)
    have hpw := Measure.eqOn_open_of_ae_eq heq hW hmax hcont
    exact fun _ hz => max_eq_right_iff.mp (hpw hz)
  let σ := t + 3 * θ / 4
  have hσ : σ ∈ Ioo (t + θ / 2) (t + θ) := by
    dsimp only [σ, mem_Ioo]
    constructor <;> linarith only [hθ]
  refine ⟨t, ht, hh, σ, hσ, hσ.2.trans hstop, hplateau, ?_⟩
  intro x hx
  apply hplateau (x,σ)
  exact ⟨by rwa [FunctionSpaces.Internal.quantitativePhysicalBall_zero], hσ⟩

set_option linter.unusedVariables false in
/-- Choose the source threshold for the supplied singular receiver mass. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionSingularConstants {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1/4)
    (m₀ : ℝ) (hm₀ : 0 < m₀) :
    ∃ Cstar : ℝ, 0 < Cstar ∧ ∀ (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
    ∀ (L r q : ℝ) (hL : 4 < L) (hr : 0 < r) (hq : 0 < q)
    (d : PParabolic.Coefficient.CapacityDatum n) (hd : IsReceptionDatum p L r q d)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation d.domain d.bottom) u G (f))
    (hb : ∀ z ∈ continuation d.domain d.bottom, u z ∈ Icc 0 d.height)
    (hf : ∀ᵐ z ∂volume.restrict (continuation d.domain d.bottom), 0 ≤ f z)
    (hsupp : tsupport f ⊆ outerSourceBox (n := n) r (receptionTime p r q) ε)
    (hc : ∀ T, d.bottom < T → HasClosedZeroValues d.domain d.bottom T u),
    Cstar * q * r^n < (∫ z in continuation d.domain d.bottom, f z) →
    ∃ t ∈ donorTimes (receptionTime p r q) ε,
      m₀ * q * r^n < (∫ x in euclideanBall (2*r), u (x, t)) := by
  obtain ⟨C, hC, hdonor⟩ := receptionLargeLebesgueSlice hn p (Or.inl hp) ν Λ ν₁
    m₀ ε hm₀ hε₀ hε₁
  refine ⟨C + 1, by positivity, ?_⟩
  intro A _ L r q hL hr hq d hd u G f hu hb hf hsupp hc hmass
  have hlt : C * q * r ^ n < (C + 1) * q * r ^ n :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (lt_add_one C) hq) (pow_pos hr n)
  obtain ⟨t, ht, _, hlarge⟩ :=
    (hdonor A L r q hL hr hq d hd u G f hu hb hf hsupp hc (hlt.trans hmass)).2 univ
      (Eventually.of_forall fun _ => mem_univ _)
  exact ⟨t, ht, hlarge⟩

set_option linter.unusedVariables false in
/-- Preserve the donor plateau through the closed receiving window. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionDegeneratePositivity {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : 2 < p.val) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1/4)  (κ : ℝ) (hκ : 0 <
    κ) (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (hclock : ∀
    (x₀ : Space n) (R b t₁ t₂ : ℝ) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n), 0 < R → 0 < b →
    t₁ < t₂ → _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ (R)) (t₁) (t₂)) u
    G → (∃ M, (∀ᵐ z ∂volume.restrict (spaceTimeCylinder (quantitativePhysicalBall x₀ (R)) (t₁) (t₂)), 0 ≤ u
    z ∧ u z ≤ M)) → HasInitialTraceAtLeast x₀ R b t₁ t₂ u → ∀ z : spaceTimeCylinder
    (quantitativePhysicalBall x₀ (R)) (t₁) (t₂), z.val ∈ spaceTimeCylinder (quantitativePhysicalBall x₀ (R /
    2)) (t₁) (min t₂ (t₁ + κ * b ^ (2 - p.val) * R ^ p.val)) → (b : EReal) ≤ essLiminf (spaceTimeCylinder
    (quantitativePhysicalBall x₀ (R)) (t₁) (t₂)) u z) : ∀ (L r q : ℝ) (hL : 4 < L) (hr : 0 < r) (hq : 0 < q)
    (d : PParabolic.Coefficient.CapacityDatum n) (hd : IsReceptionDatum p L r q d) (u : Space n × ℝ → ℝ) (G
    : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ) (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation d.domain
    d.bottom) u G (f)) (hb : ∀ z ∈ continuation d.domain d.bottom, u z ∈ Icc 0 d.height) (hf : ∀ᵐ z
    ∂volume.restrict (continuation d.domain d.bottom), 0 ≤ f z) (hsupp : tsupport f ⊆ outerSourceBox (n :=
    n) r (receptionTime p r q) ε) (hc : ∀ T, d.bottom < T → HasClosedZeroValues d.domain d.bottom T u)
    (Cstar : ℝ) (hCstar : 0 < Cstar), 2 ≤ κ * (2*L)^p.val → Cstar*q*r^n < (∫ z in continuation d.domain
    d.bottom, f z) → ∀ σ, (-4-2*ε)*(receptionTime p r q) < σ → σ < -(receptionTime p r q) → (∀ x ∈
    euclideanBall (4*L*r), 2*q ≤ u (x,σ)) → (∀ z ∈ (quantitativePhysicalBall (0 : Space n) (2*L*r) ×ˢ Icc
    (-(receptionTime p r q)) ((receptionTime p r q) / 2)), 2*q ≤ u z) ∧ (∀ z ∈ (quantitativePhysicalBall (0
    : Space n) (L * r) ×ˢ Icc (-(receptionTime p r q)) ((receptionTime p r q) / 2)), q ≤ u z) := by
  intro L r q hL hr hq d hd u G f hu hb hf _hsupp hc _Cstar _hCstar hduration _hmass
    σ hσ₀ hσ₁ hslice
  let s := receptionTime p r q
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  have hL₀ : 0 < L := by linarith only [hL]
  have hσb : d.bottom < σ := by
    rw [hd.2.1]
    exact (mul_lt_mul_of_pos_right (show -5 < -4 - 2 * ε by linarith only [hε₁]) hs).trans hσ₀
  have hσs : σ < s := hσ₁.trans (by linarith only [hs])
  let B := quantitativePhysicalBall (0 : Space n) (4 * L * r)
  let Q := spaceTimeCylinder B σ s
  have hB : B ⊆ d.domain.carrier := by
    dsimp only [B]
    rw [FunctionSpaces.Internal.quantitativePhysicalBall_zero, hd.1]
    exact fun _ hx => hx.trans (mul_lt_mul_of_pos_right (by linarith only [hL₀]) hr)
  have hQ : IsOpen Q := (isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo
  have hQU : Q ⊆ continuation d.domain d.bottom :=
    fun _ hz => ⟨hB hz.1, hσb.trans hz.2.1⟩
  have hQc : Q ⊆ closure d.domain.carrier ×ˢ Icc d.bottom s :=
    fun _ hz => ⟨subset_closure (hB hz.1), (hσb.trans hz.2.1).le, hz.2.2.le⟩
  have hcont := (hc s (hσb.trans hσs)).1
  have hweak := hu.restrict hQ hQU
  have hsuper : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A Q u G :=
    Propagation.homogeneous_supersolution_of_nonneg_source
      ⟨hweak.1, fun φ _ => (hweak.2 φ).ge⟩ (ae_mono (Measure.restrict_mono_set volume hQU) hf)
  have hbounded : ∃ M, ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z ∧ u z ≤ M :=
    ⟨d.height, (ae_restrict_mem hQ.measurableSet).mono fun z hz => hb z (hQU hz)⟩
  have htrace : HasInitialTraceAtLeast (0 : Space n) (4 * L * r) (2 * q) σ s u := by
    refine ⟨fun x => u (x, σ), ?_, Or.inr ⟨univ, by simp, ?_⟩⟩
    · intro R _hR hR'
      filter_upwards [ae_restrict_mem (isOpen_quantitativePhysicalBall (0 : Space n) R).measurableSet]
        with x hx
      rw [FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hx
      exact hslice x (hx.trans hR')
    · intro R _hR hR'
      filter_upwards [ae_restrict_mem (isOpen_quantitativePhysicalBall (0 : Space n) R).measurableSet]
        with x hx
      have hxD : x ∈ closure d.domain.carrier := subset_closure (hB (hx.trans hR'))
      have hsliceCont : ContinuousOn (fun τ => u (x, τ)) (Icc d.bottom s) :=
        hcont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun _ hτ => ⟨hxD, hτ⟩)
      exact (hsliceCont σ ⟨hσb.le, hσs.le⟩).mono
        (fun _ hτ => ⟨(hσb.trans hτ.2.1).le, hτ.2.2.le⟩)
  have hdur : 8 * s ≤ κ * (2 * q) ^ (2 - p.val) * (4 * L * r) ^ p.val :=
    Propagation.reception_clock p hL₀ hr hq hduration
  have hσearly : -(9 / 2 : ℝ) * s < σ :=
    (mul_lt_mul_of_pos_right (by linarith only [hε₁]) hs).trans hσ₀
  have hfirst : ∀ z ∈ (quantitativePhysicalBall (0 : Space n) (2 * L * r) ×ˢ Icc (-s) (s / 2)),
      2 * q ≤ u z := by
    intro z hz
    have hzlo : σ < z.2 := hσ₁.trans_le hz.2.1
    have hzhi : z.2 < s := hz.2.2.trans_lt (by linarith only [hs])
    have hzQ : z ∈ Q := ⟨hz.1.trans (mul_lt_mul_of_pos_right (by linarith only [hL₀]) hr), hzlo, hzhi⟩
    have hclockz := hclock 0 (4 * L * r) (2 * q) σ s u G (by positivity) (by positivity)
      hσs hsuper hbounded htrace ⟨z, hzQ⟩ (by
        refine ⟨?_, hzlo, lt_min hzhi ?_⟩
        · rw [show 4 * L * r / 2 = 2 * L * r by ring]
          exact hz.1
        · exact hz.2.2.trans_lt (by linarith only [hs, hσearly, hdur]))
    rw [Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt Q hQ u ⟨z, hzQ⟩
      ((hcont.mono hQc).continuousAt (hQ.mem_nhds hzQ))] at hclockz
    exact EReal.coe_le_coe_iff.mp hclockz
  refine ⟨hfirst, fun z hz => ?_⟩
  exact (by linarith only [hq] : q ≤ 2 * q).trans
    (hfirst z ⟨hz.1.trans (mul_lt_mul_of_pos_right (by linarith only [hL₀]) hr), hz.2⟩)

open Equation.Internal.LocalEnergy.Weak (ae_timeMeasure_iff)
open Equation.Internal.LocalEnergy.Weak.Trace (quasiMeasurePreserving_timeWindowInclusion)
open Equation.LocalEnergy.Weak.Trace (restrictPath)
open Existence.Internal.Resolutivity.Dirichlet (dd2_graphDerivative_sub)

set_option maxHeartbeats 800000 in
/-- Compare two zero-lateral paths using their signed balances on the same physical slab. -/
private theorem reception_restart_slab_order {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A] (D : ReferenceDomain n) {b T : ℝ}
    (hT : b < T) {v u f g : Space n × ℝ → ℝ} {J G : Space n × ℝ → HilbertVec n}
    (hv : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) v J f)
    (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (spaceTimeCylinder D.carrier b T) u G g)
    (hZv : HasZeroLateralProfile p D (Ioo b T) v J)
    (hZu : HasZeroLateralProfile p D (Ioo b T) u G)
    (V P : HPath D.carrier b T)
    (hV : ∀ᵐ τ ∂timeMeasure b T, IsIdentifiedSlice v V (Time.toClosed τ))
    (hP : ∀ᵐ τ ∂timeMeasure b T, IsIdentifiedSlice u P (Time.toClosed τ))
    (hinit : (V (initialTime hT) : Space n → ℝ) ≤ᵐ[spatialMeasure D.carrier] P (initialTime hT))
    (hf : f ≤ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] g) :
    v ≤ᵐ[volume.restrict (spaceTimeCylinder D.carrier b T)] u := by
  obtain ⟨Zv, hZvLp, hZvV, hZvJ⟩ := Internal.carrier_mixed_profile p D hZv hV
  obtain ⟨Zu, hZuLp, hZuP, hZuG⟩ := Internal.carrier_mixed_profile p D hZu hP
  obtain ⟨w, hw, hwEq⟩ := Internal.carrier_ordered_part p D (P := V) (V := P) hZvLp hZuLp hZvV hZuP
  obtain ⟨e, he, heV, hes⟩ := @Internal.carrier_reaction_derivative n p ν Λ A ‹IsPStructure p ν Λ A›
    D b T v f J hv hZv V hV
  obtain ⟨d, hd, hdP, hds⟩ := @Internal.carrier_reaction_derivative n p ν Λ A ‹IsPStructure p ν Λ A›
    D b T u g G hu hZu P hP
  have hwval : ∀ᵐ τ ∂timeMeasure b T, ((w τ).val.snd : Space n → ℝ) =ᵐ[spatialMeasure D.carrier]
      fun x => max (v (x,τ.val) - u (x,τ.val)) 0 := by
    filter_upwards [hwEq, hV, hP] with τ hτ hvτ huτ
    change (w τ).val.snd = _ at hτ
    rw [hτ]
    exact (Lp.coeFn_posPart _).trans
      (((Lp.coeFn_sub _ _).trans (hvτ.symm.sub huτ.symm)).fun_comp (fun a : ℝ => max a 0))
  have hfs : ∀ᵐ τ ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D.carrier, f (x,τ.val) ≤ g (x,τ.val) := by
    rw [← Internal.carrier_slab_measure] at hf
    exact ae_timeMeasure_iff.mpr (Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hf)
  have hsign : ∀ᵐ τ ∂timeMeasure b T, (e - d) τ (w τ) ≤ 0 := by
    filter_upwards [hes, hds, hfs, hwval, hV, hP, hZvV, hZuP, hZvJ, hZuG,
      Internal.field_mono_sections (p := p) (ν := ν) (Λ := Λ) (A := A) (D := D.carrier) (b := b) (c := T)]
      with τ hse hsd hfg hwt hvt hut hzv hzu hj hg hA
    have hZvraw : ((Zv τ).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D.carrier]
        fun x => v (x,τ.val) := by
      refine Filter.EventuallyEq.trans (Zv τ).property ?_
      change (sourceMixedInclusion p D.isOpen (Zv τ) : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] _
      rw [hzv]
      exact hvt.symm
    have hZuraw : ((Zu τ).val.fst.val.fst : Space n → ℝ) =ᵐ[spatialMeasure D.carrier]
        fun x => u (x,τ.val) := by
      refine Filter.EventuallyEq.trans (Zu τ).property ?_
      change (sourceMixedInclusion p D.isOpen (Zu τ) : Space n → ℝ) =ᵐ[spatialMeasure D.carrier] _
      rw [hzu]
      exact hut.symm
    have hwgrad := Internal.penalty_order_test_gradient p (w τ)
      (ZeroTraceClass.toSobolev p D.isOpen (Zv τ).val.fst)
      (ZeroTraceClass.toSobolev p D.isOpen (Zu τ).val.fst) _ _ _ _ hZvraw hZuraw hj hg hwt
    obtain ⟨hJi, hfi, heq⟩ := hse (w τ)
    obtain ⟨hGi, hgi, hdq⟩ := hsd (w τ)
    have hload : (∫ x in D.carrier, f (x,τ.val) * (w τ).val.snd x) ≤
        ∫ x in D.carrier, g (x,τ.val) * (w τ).val.snd x := by
      apply integral_mono_ae hfi hgi
      filter_upwards [hwt, hfg] with x hx hfx
      exact mul_le_mul_of_nonneg_right hfx (hx ▸ le_max_right _ _)
    have hflux : (∫ x in D.carrier, inner ℝ (A (x,τ.val) (G (x,τ.val))) ((w τ).val.fst.val.snd x)) ≤
        ∫ x in D.carrier, inner ℝ (A (x,τ.val) (J (x,τ.val))) ((w τ).val.fst.val.snd x) := by
      apply integral_mono_ae hGi hJi
      filter_upwards [hwgrad, hA] with x hx hAx
      rw [hx, ← sub_nonneg, ← inner_sub_left]
      split_ifs
      · exact hAx.2 _ _
      · rw [inner_zero_right]
    change e τ (w τ) - d τ (w τ) ≤ 0
    linarith only [heq, hdq, hload, hflux]
  have hstart : ∀ᵐ x ∂spatialMeasure D.carrier, (V - P) (initialTime hT) x ≤ 0 := by
    filter_upwards [hinit, Lp.coeFn_sub (V (initialTime hT)) (P (initialTime hT))] with x hx hsub
    exact hsub.trans_le (sub_nonpos.mpr hx)
  have hclosed := Internal.closed_order_of_sign D.isOpen D.isBounded hT (V - P) (e - d) (he.sub hd)
    (dd2_graphDerivative_sub p D.isOpen V P e d he hd ⟨heV⟩ ⟨hdP⟩) w hw
    (hwEq.mono fun τ hτ => hτ ▸ Lp.coeFn_posPart _) hsign hstart
  rw [← Internal.carrier_slab_measure]
  apply Internal.raw_order_of_sections
    ((Internal.carrier_slab_measure _ _ _).symm ▸ hv.1.rawEnergy.1)
    ((Internal.carrier_slab_measure _ _ _).symm ▸ hu.1.rawEnergy.1)
  apply ae_timeMeasure_iff.mp
  filter_upwards [hV, hP] with τ hvτ huτ
  filter_upwards [hvτ, huτ, hclosed (Time.toClosed τ),
    Lp.coeFn_sub (V (Time.toClosed τ)) (P (Time.toClosed τ))] with x hx hy ho hs
  exact hx.trans_le ((sub_nonpos.mp (hs.symm.trans_le ho)).trans_eq hy.symm)

/-- A continuous representative on a bounded open cylinder preserves every interior pivot slice. -/
private theorem reception_interior_slices {n : ℕ} (D : ReferenceDomain n) {b T : ℝ} (hT : b < T)
    {u : Space n × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hc : ContinuousOn u (spaceTimeCylinder D.carrier b T))
    (hb : ∀ z ∈ spaceTimeCylinder D.carrier b T, u z ∈ Icc 0 M)
    (P : HPath D.carrier b T)
    (hP : ∀ᵐ τ ∂timeMeasure b T, IsIdentifiedSlice u P (Time.toClosed τ))
    (τ : Time b T) : IsIdentifiedSlice u P (Time.toClosed τ) :=
  PParabolic.Internal.TierB.continuous_representative_eq_hpath_every_slice D.carrier D.isOpen
    D.isBounded b T hT u hc M hM (fun z hz => (abs_of_nonneg (hb z hz).1).trans_le (hb z hz).2) P hP τ

set_option maxHeartbeats 1600000 in
set_option linter.unusedVariables false in
/-- Restart the homogeneous equation from the truncated donor slice and compare. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionSingularComparison {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp
    : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator
    n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1/4)
    (L r q : ℝ) (hL : L = 9 * Real.sqrt n) (hr : 0 < r) (hq : 0 < q) (d :
    PParabolic.Coefficient.CapacityDatum n) (hd : IsReceptionDatum p L r q d) (u : Space n × ℝ → ℝ) (G :
    Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ) (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation d.domain
    d.bottom) u G (f)) (hb : ∀ z ∈ continuation d.domain d.bottom, u z ∈ Icc 0 d.height) (hf : ∀ᵐ z
    ∂volume.restrict (continuation d.domain d.bottom), 0 ≤ f z) (hsupp : tsupport f ⊆ outerSourceBox (n :=
    n) r (receptionTime p r q) ε) (hc : ∀ T, d.bottom < T → HasClosedZeroValues d.domain d.bottom T u) (hfb
    : ∀ T, d.bottom < T → MemLp f ∞ (volume.restrict (spaceTimeCylinder d.domain.carrier d.bottom T)))
    (hslabs : ∀ T (hT : d.bottom < T), HasZeroSlabSolution p A d.domain hT u G f) (m₀ t : ℝ) (hm₀ : 0 < m₀)
    (ht : t ∈ donorTimes (receptionTime p r q) ε) (hm : m₀*q*r^n < (∫ x in euclideanBall (2*r), u (x, t))) :
    ∃ (v : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n), _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation d.domain
    t) v J (0) ∧ ContinuousOn v (continuation d.domain t) ∧ (∀ z ∈ continuation d.domain t, v z ∈ Icc 0
    d.height) ∧ (∀ T, t < T → HasZeroLateralProfile p d.domain (Ioo t T) v J) ∧ (∀ T (hT : t < T), ∃ W :
    PParabolic.Coefficient.Internal.CorrectionSlab p d.domain.isOpen t T, W.Solves A 0 0 ∧ (∀ᵐ z
    ∂volume.restrict (spaceTimeCylinder d.domain.carrier t T), W.gradient z = J z) ∧ (∀ τ : ClosedTime t T,
    IsIdentifiedSlice v W.path τ) ∧ (∀ᵐ x ∂spatialMeasure d.domain.carrier, W.path (initialTime hT) x =
    (euclideanBall (2*r)).indicator (fun y => u (y,t)) x)) ∧ (∀ z ∈ continuation d.domain t, v z ≤ u z) := by
  classical
  let D := d.domain
  let E := euclideanBall (n := n) (2 * r)
  let U := continuation D t
  let Q := spaceTimeCylinder D.carrier t
  let a := d.height
  have ha : 0 ≤ a := d.height_pos.le
  have hs : 0 < receptionTime p r q :=
    mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  have hbt : d.bottom < t := by
    rw [hd.2.1]
    exact (mul_lt_mul_of_pos_right (show -5 < -4 - 2 * ε by linarith only [hε₁]) hs).trans_le ht.1
  have hpW : IsWienerExponent n p := (isWienerExponent_iff n p).mpr (Or.inl hp)
  have hU : IsOpen U := isOpen_continuation D t
  have hQ (T : ℝ) : IsOpen (Q T) := D.isOpen.prod isOpen_Ioo
  have hQU (T : ℝ) : Q T ⊆ U := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hUb : U ⊆ continuation D d.bottom := fun _ hz => ⟨hz.1, hbt.trans hz.2⟩
  have hUc : ContinuousOn u U := by
    apply continuousOn_of_locally_continuousOn
    intro z hz
    let T := z.2 + 1
    have hzT : z.2 < T := lt_add_one _
    exact ⟨Q T, hQ T, ⟨hz.1, hz.2, hzT⟩,
      (hc T (hbt.trans (hz.2.trans hzT))).1.mono
        (fun _ hy => ⟨subset_closure hy.2.1, (hbt.trans hy.2.2.1).le, hy.2.2.2.le⟩)⟩
  let initial : Space n → ℝ := E.indicator (fun x => u (x,t))
  have hini (x : Space n) (hx : x ∈ D.carrier) : 0 ≤ initial x ∧ initial x ≤ u (x,t) := by
    have hx₀ := (hb (x,t) ⟨hx,hbt⟩).1
    dsimp only [initial]
    by_cases h : x ∈ E
    · rw [indicator_of_mem h]
      exact ⟨hx₀, le_rfl⟩
    · rw [indicator_of_notMem h]
      exact ⟨le_rfl, hx₀⟩
  let : IsFiniteMeasure (spatialMeasure D.carrier) :=
    isFiniteMeasure_restrict.mpr D.isBounded.measure_lt_top.ne
  have hinitLp : MemLp initial 2 (spatialMeasure D.carrier) := by
    have hslice : ContinuousOn (fun x => u (x,t)) D.carrier :=
      (hc t hbt).1.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx => ⟨subset_closure hx, hbt.le, le_rfl⟩)
    apply MemLp.of_bound ((hslice.aestronglyMeasurable D.isOpen.measurableSet).indicator
      (Analysis.isOpen_euclideanBall (2*r)).measurableSet) a
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hini x hx).1]
    exact (hini x hx).2.trans (hb (x,t) ⟨hx,hbt⟩).2
  let g₀ := hinitLp.toLp initial
  have hfind (T : ℝ) (hT : t < T) : ∃ W : Internal.CorrectionSlab p D.isOpen t T,
      W.Solves A 0 0 ∧ W.path (initialTime hT) = g₀ :=
    Internal.solves_of_monotone_mixed_evolution (by omega : 1 ≤ n) p ν Λ A
      D.carrier D.isOpen D.isBounded t T hT 0 MemLp.zero 0 MemLp.zero g₀
  choose W hW hW₀ using hfind
  have hbal (T : ℝ) (hT : t < T) : Internal.MixedSlabBalance (W T hT) A 0 0 0 0 := by
    apply Internal.mixedBalance_zero_background (ν := ν) (Λ := Λ)
    filter_upwards [hW T hT] with τ hτ ψ
    simpa only [Internal.shiftedField, Pi.zero_apply, zero_add, sub_zero, zero_mul, add_zero] using hτ ψ
  have hslab (T : ℝ) (hT : t < T) :
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (Q T) (W T hT).value (W T hT).gradient 0 ∧
        HasZeroLateralProfile p D (Ioo t T) (W T hT).value (W T hT).gradient := by
    obtain ⟨e, _, ⟨he, _⟩, hside⟩ := Internal.mixed_slab_embedded_data hn p hpW D hT (W T hT)
    exact ⟨Internal.mixed_slab_weak_solution (ν := ν) (Λ := Λ) D hT MemLp.zero (W T hT) (hbal T hT) e he,
      hside⟩
  have hbound (T : ℝ) (hT : t < T) :
      ∀ᵐ z ∂volume.restrict (Q T), 0 ≤ (W T hT).value z ∧ (W T hT).value z ≤ u z := by
    let V := (W T hT).path
    have hV : ∀ᵐ τ ∂timeMeasure t T, IsIdentifiedSlice (W T hT).value V (Time.toClosed τ) :=
      (W T hT).value_eq
    have hVi : ∀ᵐ x ∂spatialMeasure D.carrier, V (initialTime hT) x = initial x := by
      change ∀ᵐ x ∂spatialMeasure D.carrier, (W T hT).path (initialTime hT) x = initial x
      rw [hW₀ T hT]
      exact hinitLp.coeFn_toLp
    have hztrace : HasZeroLateralProfile p D (Ioo t T) 0 0 :=
      ⟨0, MemLp.zero, Eventually.of_forall fun _ => ⟨Lp.coeFn_zero _ _ _, Lp.coeFn_zero _ _ _⟩⟩
    have hzpath : ∀ᵐ τ ∂timeMeasure t T, IsIdentifiedSlice 0 (0 : HPath D.carrier t T) (Time.toClosed τ) :=
      Eventually.of_forall fun _ => (Lp.coeFn_zero _ _ _).symm
    have h0i : ((0 : HPath D.carrier t T) (initialTime hT) : Space n → ℝ) ≤ᵐ[spatialMeasure D.carrier]
        V (initialTime hT) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (spatialMeasure D.carrier), hVi,
        ae_restrict_mem D.isOpen.measurableSet] with x hx hvx hxD
      exact hx.trans_le ((hini x hxD).1.trans_eq hvx.symm)
    have h0 := reception_restart_slab_order p (ν := ν) (Λ := Λ) A D hT
      (Internal.weak_zero_solution p (ν := ν) (Λ := Λ) A (hQ T)) (hslab T hT).1
      hztrace (hslab T hT).2 0 V hzpath hV h0i (Eventually.of_forall fun _ => le_rfl)
    have hbT := hbt.trans hT
    obtain ⟨_, hside, P₀, _, hP₀⟩ := hslabs T hbT
    let P := restrictPath P₀ hbt.le le_rfl
    have hP : ∀ᵐ τ ∂timeMeasure t T, IsIdentifiedSlice u P (Time.toClosed τ) :=
      (quasiMeasurePreserving_timeWindowInclusion hbt.le le_rfl).ae hP₀
    have hcT := (hc T hbT).1
    obtain ⟨R, hR⟩ := Internal.penalty_continuous_slice_path D hcT
    have hRP : R = P₀ := Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw hbT R P₀
      (ae_of_all _ fun τ => (hR (Time.toClosed τ)).symm) (hP₀.mono fun _ h => h.symm)
    have hPi : IsIdentifiedSlice u P (initialTime hT) := by
      change IsIdentifiedSlice u P₀ ⟨t, hbt.le, hT.le⟩
      rw [← hRP]
      exact hR _
    have hinitOrder : (V (initialTime hT) : Space n → ℝ) ≤ᵐ[spatialMeasure D.carrier] P (initialTime hT) := by
      filter_upwards [hVi, hPi, ae_restrict_mem D.isOpen.measurableSet] with x hvx hpx hx
      exact hvx.trans_le ((hini x hx).2.trans_eq hpx)
    have hupper := reception_restart_slab_order p (ν := ν) (Λ := Λ) A D hT (hslab T hT).1
      (hu.restrict (hQ T) ((hQU T).trans hUb)) (hslab T hT).2
      (hside.restrict (Ioo_subset_Ioo_left hbt.le)) V P hV hP hinitOrder
      (ae_mono (Measure.restrict_mono_set _ ((hQU T).trans hUb)) hf)
    exact h0.and hupper
  have hmatch {S T : ℝ} (hS : t < S) (hT : t < T) (hST : S ≤ T) :
      restrictPath (W T hT).path le_rfl hST = (W S hS).path ∧
      (W T hT).value =ᵐ[volume.restrict (Q S)] (W S hS).value ∧
      (W T hT).gradient =ᵐ[volume.restrict (Q S)] (W S hS).gradient := by
    let X := Internal.restrictCorrectionSlab le_rfl hST (W T hT)
    have hX : X.path (initialTime hS) = g₀ := hW₀ T hT
    have h := Internal.matching_mixed_slabs (ν := ν) (Λ := Λ) hS X (W S hS)
      (Internal.restrictCorrectionSlab_balance le_rfl hST (hbal T hT)) (hbal S hS) (hX.trans (hW₀ S hS).symm)
    rw [Internal.carrier_slab_measure] at h
    exact h
  let top (j : ℕ) := t + (j : ℝ) + 1
  have htop (j : ℕ) : t < top j := by
    dsimp only [top]
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hcompat (i j : ℕ) :
      (W (top i) (htop i)).value =ᵐ[volume.restrict (Q (top i) ∩ Q (top j))]
        (W (top j) (htop j)).value ∧
      (W (top i) (htop i)).gradient =ᵐ[volume.restrict (Q (top i) ∩ Q (top j))]
        (W (top j) (htop j)).gradient := by
    rcases le_total (top i) (top j) with hij | hji
    · have h := (hmatch (htop i) (htop j) hij).2
      have hm := Measure.restrict_mono_set volume (inter_subset_left : Q (top i) ∩ Q (top j) ⊆ Q (top i))
      exact ⟨ae_mono hm h.1.symm, ae_mono hm h.2.symm⟩
    · have h := (hmatch (htop j) (htop i) hji).2
      have hm := Measure.restrict_mono_set volume (inter_subset_right : Q (top i) ∩ Q (top j) ⊆ Q (top j))
      exact ⟨ae_mono hm h.1, ae_mono hm h.2⟩
  obtain ⟨w, hw⟩ := Internal.penalty_glue volume (fun j => Q (top j)) (fun j => (hQ (top j)).measurableSet)
    (fun j => (W (top j) (htop j)).value) (fun i j => (hcompat i j).1)
  obtain ⟨J, hJ⟩ := Internal.penalty_glue volume (fun j => Q (top j)) (fun j => (hQ (top j)).measurableSet)
    (fun j => (W (top j) (htop j)).gradient) (fun i j => (hcompat i j).2)
  have happ (T : ℝ) (hT : t < T) :
      w =ᵐ[volume.restrict (Q T)] (W T hT).value ∧ J =ᵐ[volume.restrict (Q T)] (W T hT).gradient := by
    obtain ⟨j, hj⟩ := exists_nat_gt (T - t)
    have hTj : T ≤ top j := by dsimp only [top]; linarith only [hj]
    have hm := Measure.restrict_mono_set volume (Internal.penalty_slab_subset D (b := t) hTj)
    have he := (hmatch hT (htop j) hTj).2
    exact ⟨Filter.EventuallyEq.trans (ae_mono hm (hw j)) he.1,
      Filter.EventuallyEq.trans (ae_mono hm (hJ j)) he.2⟩
  have hwsol : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U w J 0 :=
    Internal.penalty_homogeneous_ray (ν := ν) (Λ := Λ) D t fun T hT =>
      Internal.penalty_weak_congr (ν := ν) (Λ := Λ) (hslab T hT).1 (happ T hT).1.symm (happ T hT).2.symm .rfl
  have hworder : ∀ᵐ z ∂volume.restrict U, 0 ≤ w z ∧ w z ≤ u z := by
    dsimp only [U]
    rw [← Internal.penalty_slab_cover D t, ae_restrict_iUnion_iff]
    intro j
    filter_upwards [hw j, hbound (top j) (htop j)] with z hz hzo
    exact hz ▸ hzo
  have hwbound : ∀ᵐ z ∂volume.restrict U, w z ∈ Icc 0 a := by
    filter_upwards [hworder, ae_restrict_mem hU.measurableSet] with z hz hzU
    exact ⟨hz.1, hz.2.trans (hb z (hUb hzU)).2⟩
  obtain ⟨_, _, hregular⟩ := sourceFreeFamilyModulus hn p hpW ν Λ ν₁ a U ∅ hU isCompact_empty
    (empty_subset _) 1 zero_lt_one
  obtain ⟨v₀, hvc, hvae, _⟩ := hregular A w ⟨J, hwsol⟩ hwbound
  let v : Space n × ℝ → ℝ := fun z => if z.2 = t then initial z.1 else v₀ z
  have hvEq : EqOn v v₀ U := fun z hz => if_neg (ne_of_gt hz.2)
  have hvcont : ContinuousOn v U := hvc.congr hvEq
  have hve : v =ᵐ[volume.restrict U] w := by
    filter_upwards [ae_restrict_mem hU.measurableSet, hvae] with z hz hzEq
    exact (hvEq hz).trans hzEq
  have hvsol : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U v J 0 :=
    Internal.penalty_weak_congr (ν := ν) (Λ := Λ) hwsol hve.symm .rfl .rfl
  have horderAE : ∀ᵐ z ∂volume.restrict U, 0 ≤ v z ∧ v z ≤ u z := by
    filter_upwards [hve, hworder] with z hz hzo
    exact hz ▸ hzo
  have hvnonneg : ∀ z ∈ U, 0 ≤ v z := by
    have heq := Measure.eqOn_open_of_ae_eq (horderAE.mono fun z hz => max_eq_right hz.1) hU
      (continuous_max.comp_continuousOn (continuousOn_const.prodMk hvcont)) hvcont
    exact fun _ hz => max_eq_right_iff.mp (heq hz)
  have hvorder : ∀ z ∈ U, v z ≤ u z := by
    have heq := Measure.eqOn_open_of_ae_eq (horderAE.mono fun z hz => max_eq_right hz.2) hU
      (continuous_max.comp_continuousOn (hvcont.prodMk hUc)) hUc
    exact fun _ hz => max_eq_right_iff.mp (heq hz)
  have hvb : ∀ z ∈ U, v z ∈ Icc 0 a :=
    fun z hz => ⟨hvnonneg z hz, (hvorder z hz).trans (hb z (hUb hz)).2⟩
  have hVslab (T : ℝ) (hT : t < T) : v =ᵐ[volume.restrict (Q T)] (W T hT).value :=
    Filter.EventuallyEq.trans (ae_mono (Measure.restrict_mono_set _ (hQU T)) hve) (happ T hT).1
  have hpath (T : ℝ) (hT : t < T) : ∀ᵐ τ ∂timeMeasure t T,
      IsIdentifiedSlice v (W T hT).path (Time.toClosed τ) := by
    filter_upwards [ae_timeMeasure_iff.mpr (Internal.penalty_slab_sections (hVslab T hT)), (W T hT).value_eq]
      with τ hτ hWτ
    exact hτ.trans hWτ
  refine ⟨v, J, hvsol, hvcont, hvb, ?_, ?_, hvorder⟩
  · intro T hT
    obtain ⟨wSide, hSide, hSideRep⟩ := (hslab T hT).2
    refine ⟨wSide, hSide, ?_⟩
    filter_upwards [hSideRep, Internal.penalty_slab_sections (hVslab T hT),
      Internal.penalty_slab_sections (happ T hT).2] with τ hτ hvτ hJτ
    exact ⟨hτ.1.trans hvτ.symm, hτ.2.trans hJτ.symm⟩
  · intro T hT
    have hinit : ∀ᵐ x ∂spatialMeasure D.carrier, (W T hT).path (initialTime hT) x = initial x := by
      rw [hW₀ T hT]
      exact hinitLp.coeFn_toLp
    refine ⟨W T hT, hW T hT, (happ T hT).2.symm, ?_, hinit⟩
    intro τ
    by_cases hτ : τ.val = t
    · have he : τ = initialTime hT := Subtype.ext hτ
      rw [he]
      filter_upwards [hinit] with x hx
      exact (if_pos (show (x,t).2 = t from rfl)).trans hx.symm
    · have hTT : T < T + 1 := lt_add_one T
      have hlong := hT.trans hTT
      have htime : τ.val ∈ Ioo t (T + 1) := ⟨lt_of_le_of_ne τ.property.1 (Ne.symm hτ), τ.property.2.trans_lt hTT⟩
      have he := reception_interior_slices D hlong ha (hvcont.mono (hQU _))
        (fun z hz => hvb z (hQU _ hz)) (W _ hlong).path (hpath _ hlong) ⟨τ.val, htime⟩
      rw [← (hmatch hT hlong hTT.le).1]
      exact he

/-- Apply the structural singular receiver to the actual restart on its finite slab. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionSingularMassLower {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    let L := 9 * Real.sqrt n;
    ∃ m₀ c₁ : ℝ, 4 < L ∧ 0 < m₀ ∧ 0 < c₁ ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ (r q t : ℝ), 0 < r → 0 < q →
      ∀ (D : ReferenceDomain n), D.carrier = euclideanBall (8*L*r) →
      ∀ (v : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n) (g : Space n → ℝ),
      _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation D t) v J (0) →
      ContinuousOn v (continuation D t) →
      (∀ z ∈ continuation D t, 0 ≤ v z) →
      (∃ a : ℝ, ∀ x, g x ∈ Icc 0 a) →
      (∀ x ∉ euclideanBall (2*r), g x = 0) →
      m₀*q*r^n < (∫ x in euclideanBall (2*r), g x) →
      (∀ T, t < T → HasZeroLateralProfile p D (Ioo t T) v J) →
      (∀ T (hT : t < T), ∃ P : HPath D.carrier t T,
        (∀ τ : ClosedTime t T, IsIdentifiedSlice v P τ) ∧
        ∀ᵐ x ∂spatialMeasure D.carrier, P (initialTime hT) x = g x) →
      ∀ z ∈ (quantitativePhysicalBall (0 : Space n) (2*r) ×ˢ
        Icc (t+5*(receptionTime p r q)/4) (t+5*(receptionTime p r q))), 2*c₁*q ≤ v z := by
  have hpW : IsWienerExponent n p := (isWienerExponent_iff n p).mpr (Or.inl hp)
  obtain ⟨L, m₀, c₁, hL, hL₄, hm₀, hc₁, hreceiver⟩ :=
    PParabolic.Coefficient.Internal.structural_dgv_receiver hn p hpW hp.2 ν Λ
  subst L
  dsimp only
  refine ⟨m₀, c₁, hL₄, hm₀, hc₁, ?_⟩
  intro A inst r q t hr hq D hD v J g hv hvc _hvnonneg hgb hgs hgm hside htrace
  let T := t + 6 * receptionTime p r q
  have hs : 0 < receptionTime p r q :=
    mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  have hT : t < T := lt_add_of_pos_right _ (mul_pos (by norm_num) hs)
  let Q := spaceTimeCylinder D.carrier t T
  have hQ : Q ⊆ continuation D t := fun _ hz => ⟨hz.1, hz.2.1⟩
  have hvQ : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A Q v J 0 := hv.restrict (D.isOpen.prod isOpen_Ioo) hQ
  obtain ⟨P, hP, hinit⟩ := htrace T hT
  have hbot : (fun x => v (x,t)) =ᵐ[spatialMeasure D.carrier] g :=
    (hP (initialTime hT)).trans hinit
  obtain ⟨a, ha⟩ := hgb
  have hgb' : ∃ a : ℝ, ∀ᵐ x ∂spatialMeasure D.carrier, g x ∈ Icc 0 a :=
    ⟨a, Eventually.of_forall ha⟩
  have hB₂m := (Analysis.isOpen_euclideanBall (n := n) (2*r)).measurableSet
  have hgs' : ∀ᵐ x ∂(spatialMeasure D.carrier).restrict (euclideanBall (n := n) (2*r))ᶜ,
      g x = 0 := (ae_restrict_iff' hB₂m.compl).mpr (Eventually.of_forall hgs)
  have hsub : euclideanBall (n := n) (2*r) ⊆ D.carrier := by
    rw [hD]
    have hrad : 2*r ≤ 8*(9*Real.sqrt n)*r :=
      mul_le_mul_of_nonneg_right (by linarith only [hL₄]) hr.le
    exact fun _ hx => lt_of_lt_of_le hx hrad
  have hmass : m₀*q*r^n ≤ ∫ x in D.carrier, g x := by
    have heq : (∫ x in euclideanBall (2*r), g x) = ∫ x in D.carrier, g x := by
      have he := setIntegral_eq_integral_of_forall_compl_eq_zero
        (μ := volume.restrict D.carrier) hgs
      rw [Measure.restrict_restrict hB₂m, inter_eq_left.mpr hsub] at he
      exact he
    exact hgm.le.trans_eq heq
  have hreceive := hreceiver A r q t hr hq v J
  dsimp only at hreceive
  rw [← hD] at hreceive
  rw [FunctionSpaces.Internal.quantitativePhysicalBall_zero]
  exact hreceive D.isOpen P g hvQ (hside T hT) hP hbot hgb' hgs' hmass (hvc.mono hQ)

set_option linter.unusedVariables false in
/-- The closed receiving core and time window fit the structural singular mass lower bound
for every admissible donor slice. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionSingularWindow {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1/4) :
    let L := 9 * Real.sqrt (n : ℝ);
    ∃ η : ℝ, 4 < L ∧ 0 < η ∧ η < 1/4 ∧
      closure (Metric.ball (0 : Space n) 64) ⊆ euclideanBall (8*L) ∧
      ∀ (r q t : ℝ), 0 < r → 0 < q → t ∈ donorTimes (receptionTime p r q) ε →
        closure (euclideanBall (n := n) r) ⊆ euclideanBall (2*r) ∧
        Icc (-(η*(receptionTime p r q))-t) (η*(receptionTime p r q)-t) ⊆
          Icc (5*(receptionTime p r q)/4) (5*(receptionTime p r q)) := by
  have hpW : IsWienerExponent n p := (isWienerExponent_iff n p).mpr (Or.inl hp)
  obtain ⟨L, η, hL, hL₄, hη₀, hη₁, hcube, hfit⟩ :=
    PParabolic.Coefficient.Internal.singular_uniform_receiving_fit hn p hpW hp.2
  subst L
  dsimp only
  refine ⟨η, hL₄, hη₀, hη₁, hcube, ?_⟩
  intro r q t hr hq ht
  let s := receptionTime p r q
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  change t ∈ Icc ((-4 - 2 * ε) * s) ((-2 + 2 * ε) * s) at ht
  have hlo := mul_le_mul_of_nonneg_right
    (show (-9 / 2 : ℝ) ≤ -4 - 2 * ε by linarith only [hε₁]) hs.le
  have hhi := mul_le_mul_of_nonneg_right
    (show -2 + 2 * ε ≤ (-3 / 2 : ℝ) by linarith only [hε₁]) hs.le
  have htFit : t ∈ Icc (-9*s/2) (-3*s/2) :=
    ⟨by linarith only [hlo, ht.1], by linarith only [ht.2, hhi]⟩
  obtain ⟨htime, hspace⟩ := hfit r s hr hs t htFit
  exact ⟨hspace, by simpa only [neg_mul] using htime⟩

set_option linter.unusedVariables false in
/-- Transfer the singular restart's lower bound to the forced solution on the receiving window. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionSingularPositivity {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1/4) :
    let L := 9 * Real.sqrt n;
    ∃ Cstar c₀ η : ℝ, 4 < L ∧ 0 < Cstar ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < η ∧ η < 1/4 ∧
      ∀ (A : StructureOperator n)
        [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
      ∀ r q : ℝ, 0 < r → 0 < q →
      ∀ (d : PParabolic.Coefficient.CapacityDatum n), IsReceptionDatum p L r q d →
      ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ)
        (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation d.domain d.bottom) u G (f))
        (hb : ∀ z ∈ continuation d.domain d.bottom, u z ∈ Icc 0 d.height)
        (hf : ∀ᵐ z ∂volume.restrict (continuation d.domain d.bottom), 0 ≤ f z)
        (hsupp : tsupport f ⊆ outerSourceBox (n := n) r (receptionTime p r q) ε)
        (hc : ∀ T, d.bottom < T → HasClosedZeroValues d.domain d.bottom T u)
        (hfb : ∀ T, d.bottom < T →
          MemLp f ∞ (volume.restrict (spaceTimeCylinder d.domain.carrier d.bottom T)))
        (hslabs : ∀ T (hT : d.bottom < T), HasZeroSlabSolution p A d.domain hT u G f),
      Cstar*q*r^n < (∫ z in continuation d.domain d.bottom, f z) →
      ∃ t ∈ donorTimes (receptionTime p r q) ε,
      ∃ (v : Space n × ℝ → ℝ) (J : Space n × ℝ → HilbertVec n),
        _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation d.domain t) v J (0) ∧
        ContinuousOn v (continuation d.domain t) ∧
        (∀ z ∈ continuation d.domain t, v z ∈ Icc 0 d.height) ∧
        (∀ T, t < T → HasZeroLateralProfile p d.domain (Ioo t T) v J) ∧
        (∀ T (hT : t < T), ∃ W : PParabolic.Coefficient.Internal.CorrectionSlab p d.domain.isOpen t T,
          W.Solves A 0 0 ∧
          (∀ᵐ z ∂volume.restrict (spaceTimeCylinder d.domain.carrier t T), W.gradient z = J z) ∧
          (∀ τ : ClosedTime t T, IsIdentifiedSlice v W.path τ) ∧
          (∀ᵐ x ∂spatialMeasure d.domain.carrier,
            W.path (initialTime hT) x = (euclideanBall (2*r)).indicator (fun y => u (y,t)) x)) ∧
        (∀ z ∈ continuation d.domain t, v z ≤ u z) ∧
        ∀ z ∈ (quantitativePhysicalBall (0 : Space n) (r) ×ˢ
          Icc (-(η*(receptionTime p r q))) (η*(receptionTime p r q))), c₀*q ≤ v z ∧ v z ≤ u z := by
  obtain ⟨m₀, c₁, hL, hm₀, hc₁, hLower⟩ := receptionSingularMassLower hn p hp ν Λ ν₁
  obtain ⟨Cstar, hCstar, hDonor⟩ := receptionSingularConstants hn p hp ν Λ ν₁ ε hε₀ hε₁ m₀ hm₀
  obtain ⟨η, _, hη₀, hη₁, _, hFit⟩ := receptionSingularWindow hn p hp ν Λ ν₁ ε hε₀ hε₁
  let L : ℝ := 9 * Real.sqrt n
  let c₀ := min 1 c₁
  refine ⟨Cstar, c₀, η, hL, hCstar, lt_min zero_lt_one hc₁, min_le_left _ _, hη₀, hη₁, ?_⟩
  intro A inst r q hr hq d hd u G f hu hb hf hsupp hc hfb hslabs hmass
  obtain ⟨t, ht, hlarge⟩ := hDonor A L r q hL hr hq d hd u G f hu hb hf hsupp hc hmass
  obtain ⟨v, J, hv, hvc, hvb, hside, hslab, horder⟩ :=
    receptionSingularComparison hn p hp ν Λ ν₁ A ε hε₀ hε₁ L r q rfl hr hq d hd
      u G f hu hb hf hsupp hc hfb hslabs m₀ t hm₀ ht hlarge
  let s := receptionTime p r q
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  have hbt : d.bottom < t := by
    rw [hd.2.1]
    exact (mul_lt_mul_of_pos_right (show -5 < -4 - 2 * ε by linarith only [hε₁]) hs).trans_le ht.1
  have hB : euclideanBall (n := n) (2*r) ⊆ d.domain.carrier := by
    rw [hd.1]
    have hrad : 2*r ≤ 8*L*r := mul_le_mul_of_nonneg_right (by linarith only [hL]) hr.le
    exact fun _ hx => hx.trans_le hrad
  let g := (euclideanBall (2*r)).indicator (fun x => u (x,t))
  have hgb : ∃ a : ℝ, ∀ x, g x ∈ Icc 0 a := by
    refine ⟨d.height, fun x => ?_⟩
    by_cases hx : x ∈ euclideanBall (2*r)
    · rw [show g x = u (x,t) from indicator_of_mem hx _]
      exact hb (x,t) ⟨hB hx, hbt⟩
    · rw [show g x = 0 from indicator_of_notMem hx _]
      exact ⟨le_rfl, d.height_pos.le⟩
  have hgs : ∀ x ∉ euclideanBall (2*r), g x = 0 :=
    fun _ hx => indicator_of_notMem hx _
  have hgm : m₀*q*r^n < (∫ x in euclideanBall (2*r), g x) := by
    rw [setIntegral_congr_fun (Analysis.isOpen_euclideanBall (2*r)).measurableSet
      (fun x hx => show g x = u (x,t) from indicator_of_mem hx _)]
    exact hlarge
  have htrace (T : ℝ) (hT : t < T) : ∃ P : HPath d.domain.carrier t T,
      (∀ τ : ClosedTime t T, IsIdentifiedSlice v P τ) ∧
      ∀ᵐ x ∂spatialMeasure d.domain.carrier, P (initialTime hT) x = g x := by
    obtain ⟨W, _, _, hslice, hinit⟩ := hslab T hT
    exact ⟨W.path, hslice, hinit⟩
  have hlower := hLower A r q t hr hq d.domain hd.1 v J g hv hvc
    (fun z hz => (hvb z hz).1) hgb hgs hgm hside htrace
  obtain ⟨hSpace, hTime⟩ := hFit r q t hr hq ht
  refine ⟨t, ht, v, J, hv, hvc, hvb, hside, hslab, horder, ?_⟩
  intro z hz
  have hx : z.1 ∈ euclideanBall (2*r) := by
    apply hSpace
    apply subset_closure
    simpa only [FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hz.1
  have hElapsed : z.2 - t ∈ Icc (5*s/4) (5*s) :=
    hTime ⟨sub_le_sub_right hz.2.1 t, sub_le_sub_right hz.2.2 t⟩
  have hLater : z.2 ∈ Icc (t+5*s/4) (t+5*s) :=
    ⟨by linarith only [hElapsed.1], by linarith only [hElapsed.2]⟩
  have htz : t < z.2 := sub_pos.mp ((show 0 < 5*s/4 by positivity).trans_le hElapsed.1)
  have hfloor := hlower z
    ⟨by simpa only [FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hx, hLater⟩
  have hcq : c₀*q ≤ c₁*q := mul_le_mul_of_nonneg_right (min_le_right _ _) hq.le
  have hdouble : c₁*q ≤ 2*c₁*q := by linarith only [mul_pos hc₁ hq]
  exact ⟨hcq.trans (hdouble.trans hfloor), horder z ⟨hB hx, htz⟩⟩

set_option linter.unusedVariables false in
/-- Choose the structural threshold and receiving window for all bounded approximants. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionApproximateReceiver {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1/4) :
    ∃ w : PParabolic.Coefficient.Internal.IntrinsicConstants, (p.val < 2 → w.L = 9 * Real.sqrt n) ∧
    ∀ (A : StructureOperator n)
      [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
    ∀ (r q : ℝ), 0 < r → 0 < q →
    ∀ (d : PParabolic.Coefficient.CapacityDatum n), IsReceptionDatum p w.L r q d →
    ∀ (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n) (f : Space n × ℝ → ℝ)
      (hu : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation d.domain d.bottom) u G (f))
      (hb : ∀ z ∈ continuation d.domain d.bottom, u z ∈ Icc 0 d.height)
      (hf : ∀ᵐ z ∂volume.restrict (continuation d.domain d.bottom), 0 ≤ f z)
      (hsupp : tsupport f ⊆ outerSourceBox (n := n) r (receptionTime p r q) ε)
      (hc : ∀ T, d.bottom < T → HasClosedZeroValues d.domain d.bottom T u)
      (hfb : ∀ T, d.bottom < T →
        MemLp f ∞ (volume.restrict (spaceTimeCylinder d.domain.carrier d.bottom T)))
      (hslabs : ∀ T (hT : d.bottom < T), HasZeroSlabSolution p A d.domain hT u G f),
    w.Cstar*q*r^n < (∫ z in continuation d.domain d.bottom, f z) →
    (2 < p.val → (∀ z ∈ (quantitativePhysicalBall (0 : Space n) (w.L * r) ×ˢ
      Icc (-(receptionTime p r q)) ((receptionTime p r q) / 2)), q ≤ u z)) ∧
    (p.val < 2 → (∀ z ∈ (quantitativePhysicalBall (0 : Space n) (r) ×ˢ
      Icc (-(w.η * (receptionTime p r q))) (w.η * (receptionTime p r q))), w.c₀ * q ≤ u z)) := by
  rcases (isWienerExponent_iff n p).mp hp with hsing | hdeg
  · obtain ⟨Cstar, c₀, η, hL, hCstar, hc₀, hc₀₁, hη, hη₁, hreceive⟩ :=
      receptionSingularPositivity hn p hsing ν Λ ν₁ ε hε₀ hε₁
    refine ⟨⟨9 * Real.sqrt n, Cstar, c₀, η, hL, hCstar, hc₀, hc₀₁, hη, hη₁⟩,
      fun _ => rfl, ?_⟩
    intro A inst r q hr hq d hd u G f hu hb hf hsupp hc hfb hslabs hmass
    refine ⟨fun h => (h.asymm hsing.2).elim, fun _ => ?_⟩
    obtain ⟨t, ht, v, J, hv, hvc, hvb, hside, hslab, horder, hfloor⟩ :=
      hreceive A r q hr hq d hd u G f hu hb hf hsupp hc hfb hslabs hmass
    exact fun z hz => (hfloor z hz).1.trans (hfloor z hz).2
  · by_cases hstruct : 0 < ν ∧ 0 < Λ
    · obtain ⟨κ, hκ, hpersist⟩ :=
        Propagation.exists_plateau_receiver_clock n hn p hdeg hstruct.1 hstruct.2
      obtain ⟨C₁, C₂, hC₁, hC₂, hHarnack⟩ := weakHarnackEstimate hn p hdeg ν Λ ν₁
      obtain ⟨L, H, hL, hH, hfit, hchoose⟩ :=
        receptionDegenerateConstants hn p hdeg ν Λ ν₁ ε hε₀ hε₁ κ C₁ C₂ hκ hC₁ hC₂
      obtain ⟨Cmass, hCmass, hdonor⟩ :=
        receptionLargeLebesgueSlice hn p hp ν Λ ν₁ H ε hH hε₀ hε₁
      obtain ⟨Cstar, hCthreshold, hclock⟩ := hchoose Cmass hCmass
      have hCstar := hCmass.trans hCthreshold
      refine ⟨⟨L, Cstar, 1, 1/8, hL, hCstar, one_pos, le_rfl, by norm_num, by norm_num⟩,
        fun h => (hdeg.asymm h).elim, ?_⟩
      intro A inst r q hr hq d hd u G f hu hb hf hsupp hc _hfb _hslabs hmass
      refine ⟨fun _ => ?_, fun h => (hdeg.asymm h).elim⟩
      have hlarge : Cmass*q*r^n < (∫ z in continuation d.domain d.bottom, f z) :=
        (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hCthreshold hq)
          (pow_pos hr n)).trans hmass
      have hdonorSlice := (hdonor A L r q hL hr hq d hd u G f hu hb hf hsupp hc hlarge).2
      let s := receptionTime p r q
      have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
      let T := -s - d.bottom
      have hEnd : d.bottom + T = -s := by dsimp only [T]; ring
      have hT : 0 < T := by
        dsimp only [T]
        rw [hd.2.1]
        change 0 < -s - -5 * s
        linarith only [hs]
      let Q := spaceTimeCylinder (quantitativePhysicalBall (0 : Space n) (8 * (L * r)))
        d.bottom (d.bottom + T)
      have hQ : IsOpen Q := (isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo
      have hQU : Q ⊆ continuation d.domain d.bottom := by
        intro z hz
        refine ⟨?_, hz.2.1⟩
        have hx : z.1 ∈ quantitativePhysicalBall (0 : Space n) (8 * (L * r)) := hz.1
        rw [← mul_assoc, FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hx
        have hCarrier : d.domain.carrier = euclideanBall (8 * L * r) := hd.1
        rw [hCarrier]
        exact hx
      have hweak := hu.restrict hQ hQU
      have hsuper : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A Q u G :=
        Propagation.homogeneous_supersolution_of_nonneg_source
          ⟨hweak.1, fun φ _ => (hweak.2 φ).ge⟩ (ae_mono (Measure.restrict_mono_set volume hQU) hf)
      have hnonneg : ∀ᵐ z ∂volume.restrict Q, 0 ≤ u z :=
        (ae_restrict_mem hQ.measurableSet).mono fun z hz => (hb z (hQU hz)).1
      have hDonorFit : donorTimes s ε ⊆ Ioo d.bottom (d.bottom + T) := by
        intro t ht
        rw [hEnd, hd.2.1]
        exact ⟨(mul_lt_mul_of_pos_right (show -5 < -4 - 2*ε by linarith only [hε₁]) hs).trans_le ht.1,
          ht.2.trans_lt (by
            simpa only [neg_one_mul] using
              mul_lt_mul_of_pos_right (show -2 + 2*ε < -1 by linarith only [hε₁]) hs)⟩
      have hEstimate := ae_mono (Measure.restrict_mono_set volume hDonorFit)
        (hHarnack A 0 (L*r) d.bottom T (mul_pos (by linarith only [hL]) hr) hT u G hsuper hnonneg)
      obtain ⟨t, ht, _, σ, hσ, hσend, _, hslice⟩ :=
        receptionDegenerateHarnackSlice hn p hdeg ν Λ ν₁ ε hε₀ hε₁ κ C₁ C₂ L H Cstar
          hκ hC₁ hC₂ hL hfit hH hCstar A r q hr hq d hd u G f hu hb hf hsupp hc hmass
          hdonorSlice
          (by
            filter_upwards [hEstimate] with τ hτ
            simpa only [hEnd, s, FunctionSpaces.Internal.quantitativePhysicalBall_zero, mul_assoc]
              using hτ)
          (fun t ht => hclock r q t _ hr hq ht)
      have hAfter (θ : ℝ) (hσ' : σ ∈ Ioo (t + θ/2) (t + θ)) : t < σ := by
        linarith only [hσ'.1, hσ'.2]
      have hσstart : (-4-2*ε)*s < σ := ht.1.trans_lt (hAfter _ hσ)
      have hplateau (x₀ : Space n) (R b t₁ t₂ : ℝ) (v : Space n × ℝ → ℝ)
          (J : Space n × ℝ → HilbertVec n) (hR : 0 < R) (hb : 0 < b) (ht : t₁ < t₂)
          (hv : _root_.PParabolic.Coefficient.IsWeakSupersolutionWith p A (spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂) v J)
          (hbound : ∃ M, ∀ᵐ z ∂volume.restrict
            (spaceTimeCylinder (quantitativePhysicalBall x₀ R) t₁ t₂), 0 ≤ v z ∧ v z ≤ M)
          (htrace : HasInitialTraceAtLeast x₀ R b t₁ t₂ v) :=
        ((hpersist A).1 x₀ R b t₁ t₂ v J hR hb ht hv hbound htrace).2.1
      exact (receptionDegeneratePositivity hn p hdeg ν Λ ν₁ ε hε₀ hε₁ κ hκ A hplateau
        L r q hL hr hq d hd u G f hu hb hf hsupp hc Cstar hCstar hfit hmass σ
        hσstart hσend hslice).2
    · refine ⟨⟨5, 1, 1, 1/8, by norm_num, one_pos, one_pos, le_rfl, by norm_num, by norm_num⟩,
        fun h => (hdeg.asymm h).elim, ?_⟩
      intro A inst
      exact (hstruct ⟨inst.toIsPStructure.ν_pos, inst.toIsPStructure.Λ_pos⟩).elim

set_option linter.unusedVariables false in
/-- Fixed-obstacle penalty limits preserve the lower bounds on both closed receiving windows. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionFixedOuterPositivity
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1/4) (L r q : ℝ) (hL : 4 < L) (hr : 0 < r)
    (hq : 0 < q) (d : PParabolic.Coefficient.CapacityDatum n) (hd : IsReceptionDatum p L r q d)
    (ψ : ℕ → ObstacleDatum d.domain d.bottom) (N : ℕ → Set (Space n × ℝ))
    (hψ : IsOuterObstacleFamily d ψ N) (hsmooth : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (ψ l).function)
    (hN : ∀ l, N l ⊆ outerSourceBox (n := n) r (receptionTime p r q) ε) (l : ℕ)
    (u : PositiveIndex → Space n × ℝ → ℝ) (v : Space n × ℝ → ℝ)
    (μ : Measure (continuation d.domain d.bottom))
    (hv : IsObstaclePotential p A d.toReferenceCylinder (ψ l) v ∧ IsRieszMeasure p A _ v μ)
    (Cstar c₀ η : ℝ) (hC : 0 < Cstar) (hc₀ : 0 < c₀ ∧ c₀ ≤ 1) (hη : 0 < η ∧ η < 1/4)
    (hlim : TendstoLocallyUniformlyOn u v atTop (continuation d.domain d.bottom))
    (hm : Tendsto (fun k => ∫ z in continuation d.domain d.bottom, penaltySource k (ψ l).function (u k) z)
      atTop (𝓝 ((μ (Subtype.val ⁻¹' cylinder d.toReferenceCylinder)).toReal)))
    (hlower : ∀ k, Cstar*q*r^n <
      (fun k => ∫ z in continuation d.domain d.bottom, penaltySource k (ψ l).function (u k) z) k →
      (2 < p.val → (∀ z ∈ (quantitativePhysicalBall (0 : Space n) (L * r) ×ˢ
        Icc (-(receptionTime p r q)) ((receptionTime p r q) / 2)), q ≤ (u k) z)) ∧
      (p.val < 2 → (∀ z ∈ (quantitativePhysicalBall (0 : Space n) (r) ×ˢ
        Icc (-(η * (receptionTime p r q))) (η * (receptionTime p r q))), c₀*q ≤ (u k) z))) :
    Cstar*q*r^n < (μ (Subtype.val ⁻¹' cylinder d.toReferenceCylinder)).toReal →
      (2 < p.val → (∀ z ∈ (quantitativePhysicalBall (0 : Space n) (L * r) ×ˢ
        Icc (-(receptionTime p r q)) ((receptionTime p r q) / 2)), q ≤ v z)) ∧
      (p.val < 2 → (∀ z ∈ (quantitativePhysicalBall (0 : Space n) (r) ×ˢ
        Icc (-(η * (receptionTime p r q))) (η * (receptionTime p r q))), c₀ * q ≤ v z)) := by
  intro hmass
  have : Nonempty PositiveIndex := ⟨⟨1, Nat.one_pos⟩⟩
  have hmassEventually := hm.eventually_const_lt hmass
  let s := receptionTime p r q
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  have hLr : 0 < L * r := mul_pos (by linarith only [hL]) hr
  have hrad : L * r < 8 * L * r := by
    rw [mul_assoc]
    linarith only [hLr]
  have hsmall : r ≤ L * r :=
    le_mul_of_one_le_left hr.le (by linarith only [hL])
  have htime : -s ≤ -(η * s) :=
    neg_le_neg (mul_le_of_le_one_left hs.le (by linarith only [hη.2]))
  have hfit {R : ℝ} (hR : R ≤ L * r) {z : Space n × ℝ}
      (hx : z.1 ∈ quantitativePhysicalBall (0 : Space n) R) (ht : -s ≤ z.2) :
      z ∈ continuation d.domain d.bottom := by
    refine ⟨?_, ?_⟩
    · rw [FunctionSpaces.Internal.quantitativePhysicalBall_zero] at hx
      rw [hd.1]
      exact lt_trans hx (hR.trans_lt hrad)
    · change d.bottom < z.2
      rw [hd.2.1]
      exact (show -5 * s < -s by linarith only [hs]).trans_le ht
  constructor
  · intro hdeg z hz
    apply ge_of_tendsto (hlim.tendsto_at (hfit le_rfl hz.1 hz.2.1))
    filter_upwards [hmassEventually] with k hk
    exact (hlower k hk).1 hdeg z hz
  · intro hsing z hz
    apply ge_of_tendsto (hlim.tendsto_at (hfit hsmall hz.1 (htime.trans hz.2.1)))
    filter_upwards [hmassEventually] with k hk
    exact (hlower k hk).2 hsing z hz

set_option linter.unusedVariables false in
/-- Strict compact capacity transfers the fixed-obstacle lower bounds to
the compact potential on both closed receiving windows. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionCompactTransfer
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (ε : ℝ) (hε₀ : 0 < ε) (hε₁ : ε < 1/4) (L r q : ℝ) (hL : 4 < L) (hr : 0 < r)
    (hq : 0 < q) (d : PParabolic.Coefficient.CapacityDatum n) (hd : IsReceptionDatum p L r q d)
    (ψ : ℕ → ObstacleDatum d.domain d.bottom) (N : ℕ → Set (Space n × ℝ))
    (hψ : IsOuterObstacleFamily d ψ N) (hsmooth : ∀ l, ContDiff ℝ (⊤ : ℕ∞) (ψ l).function)
    (hN : ∀ l, N l ⊆ outerSourceBox (n := n) r (receptionTime p r q) ε)
    (v : ℕ → Space n × ℝ → ℝ) (μ : ℕ → Measure (continuation d.domain d.bottom))
    (hv : ∀ l, IsObstaclePotential p A d.toReferenceCylinder (ψ l) (v l) ∧
      IsRieszMeasure p A _ (v l) (μ l))
    (Cstar c₀ η : ℝ) (hC : 0 < Cstar) (hc₀ : 0 < c₀ ∧ c₀ ≤ 1) (hη : 0 < η ∧ η < 1/4)
    (hpos : ∀ l, Cstar*q*r^n < ((μ l) (Subtype.val ⁻¹' cylinder d.toReferenceCylinder)).toReal →
      (2 < p.val → (∀ z ∈ (quantitativePhysicalBall (0 : Space n) (L * r) ×ˢ
        Icc (-(receptionTime p r q)) ((receptionTime p r q) / 2)), q ≤ (v l) z)) ∧
      (p.val < 2 → (∀ z ∈ (quantitativePhysicalBall (0 : Space n) (r) ×ˢ
        Icc (-(η * (receptionTime p r q))) (η * (receptionTime p r q))), c₀ * q ≤ (v l) z))) :
    PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A (d) > Cstar*q*r^n →
    (2 < p.val → (∀ z : continuation d.domain d.bottom,
      z.val ∈ (quantitativePhysicalBall (0 : Space n) (L*r) ×ˢ
        Icc (-(receptionTime p r q)) ((receptionTime p r q)/2)) →
      q ≤ PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A (d) z)) ∧
    (p.val < 2 → (∀ z : continuation d.domain d.bottom,
      z.val ∈ (quantitativePhysicalBall (0 : Space n) (r) ×ˢ
        Icc (-(η*(receptionTime p r q))) (η*(receptionTime p r q))) →
      c₀ * q ≤ PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A (d) z)) := by
  intro hcapacity
  let U := continuation d.domain d.bottom
  let V := U \ N 0
  have hV : IsOpen V :=
    (isOpen_continuation _ _).sdiff (hψ.2.2.1 0).1.isClosed
  have hVU : V ⊆ U := sdiff_subset
  have hcontinuous (l : ℕ) : Continuous (ψ l).function := (hsmooth l).continuous
  obtain ⟨w, _, hw, _, _, hlim, _, hmass, _⟩ :=
    receptionCompactMass hn p hp ν Λ ν₁ A d ψ N hψ hcontinuous v μ hv
  have hlarge := hmass.eventually_const_lt hcapacity
  have hfamily (l : ℕ) : ContinuousOn (v l) V ∧
      (∀ z ∈ V, v l z ∈ Icc 0 d.height) ∧ Coefficient.IsWeakSolution p A V (v l) := by
    have hψN := (hψ.2.2.1 l).2.2.2.1
    obtain ⟨P⟩ := Internal.exists_capacityObstacleApproximation hn p hp ν Λ ν₁ A
      d.toReferenceCylinder d.height d.height_pos (ψ l) (hcontinuous l)
      (fun z => ((hψ.2.2.1 l).2.2.2.2 z).1) (hψN.trans (hψ.2.2.1 l).2.2.1)
    have heq : EqOn P.potential (v l) U := fun z hz =>
      EReal.coe_injective ((P.identifies ⟨z, hz⟩).trans ((hv l).1 ⟨z, hz⟩).symm)
    have hsupp : P.source.support ⊆ Subtype.val ⁻¹' N 0 :=
      P.support.trans (preimage_mono (hψN.trans (hψ.1 (Nat.zero_le l))))
    obtain ⟨G, hG⟩ := P.riesz.congr_on heq
    refine ⟨(P.continuous.mono hVU).congr (fun z hz => (heq (hVU hz)).symm),
      fun z hz => heq (hVU hz) ▸ P.bounded z (hVU hz), G, hG.1.restrict hV hVU, ?_⟩
    intro φ
    rw [integral_weakIntegrand_of_subset hVU φ, hG.2.2.2 (smoothTestOfSubset hVU φ)]
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    rw [← integral_zero U]
    apply integral_congr_ae
    filter_upwards [Internal.capacity_ae_mem_of_support P.source hsupp] with z hz
    exact image_eq_zero_of_notMem_tsupport (fun hzφ => (φ.property.2.2 hzφ).2 hz)
  have huniform := receptionSourceFreeCompactness hn p hp ν Λ ν₁ A d ψ N hψ v μ hv
    V ⟨hV, Subset.rfl⟩ w hw (fun l => (hfamily l).1) (fun l => (hfamily l).2.1)
    (fun l => (hfamily l).2.2) (ae_restrict_of_ae_restrict_of_subset hVU hlim)
  let s := receptionTime p r q
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  have hsep : (-2 + ε) * s < -s := by
    rw [← neg_one_mul s]
    exact mul_lt_mul_of_pos_right (by linarith only [hε₁]) hs
  have hreceiver (z : U) (hz : -s ≤ z.val.2) : z.val ∈ V :=
    ⟨z.property, fun hzN => (hsep.trans_le hz).not_ge (hN 0 hzN).2.2⟩
  have hsingStart : -s ≤ -(η * s) :=
    neg_le_neg (mul_le_of_le_one_left hs.le (by linarith only [hη.2]))
  constructor
  · intro hdeg z hz
    rw [← hw z]
    apply ge_of_tendsto (huniform.tendsto_at (hreceiver z hz.2.1))
    exact hlarge.mono fun l hl => (hpos l hl).1 hdeg z.val hz
  · intro hsing z hz
    rw [← hw z]
    apply ge_of_tendsto (huniform.tendsto_at (hreceiver z (hsingStart.trans hz.2.1)))
    exact hlarge.mono fun l hl => (hpos l hl).2 hsing z.val hz

/-- The actual reaction gives the forced equation on the full penalty ray. -/
private theorem reception_penalty_ray_solution {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (k : PositiveIndex)
    (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : HasPenaltyRay p A Q ψ k u G)
    (hc : ContinuousOn u (continuation Q.domain Q.bottom))
    (h₀ : ∀ z ∈ continuation Q.domain Q.bottom, 0 ≤ u z) :
    _root_.PParabolic.Coefficient.IsWeakSolutionWith p A (continuation Q.domain Q.bottom) u G
      (penaltySource k ψ.function u) := by
  let U := continuation Q.domain Q.bottom
  let f := penaltySource k ψ.function u
  have hU : IsOpen U := isOpen_continuation _ _
  have hfc : ContinuousOn f U :=
    continuousOn_const.mul ((hψ.continuousOn.sub hc).sup continuousOn_const)
  have hf₀ (z : Space n × ℝ) : 0 ≤ f z :=
    mul_nonneg (Nat.cast_nonneg k.val) (le_max_right _ _)
  have hf : MemLp f ∞ (volume.restrict U) := by
    apply memLp_top_of_bound (hfc.aestronglyMeasurable hU.measurableSet) ((k.val : ℝ) * a)
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    rw [Real.norm_of_nonneg (hf₀ z)]
    exact mul_le_mul_of_nonneg_left
      (max_le ((sub_le_self _ (h₀ z hz)).trans (hψa z)) ha) (Nat.cast_nonneg k.val)
  have hRiesz := Internal.penaltyRayRieszMeasureWith p (ν := ν) (Λ := Λ) A Q a ha
    ψ hψ hψa k u G hu hc h₀
  refine ⟨{ hRiesz.1 with source_memLp := hf }, fun φ => ?_⟩
  rw [hRiesz.2.2.2 φ]
  let ρ : Measure U := volume.comap Subtype.val
  have hfcont : Continuous fun z : U => f z.val := hfc.domRestrict
  change (∫ z : U, φ.val z.val ∂(ρ.withDensity fun z => ENNReal.ofReal (f z.val))) =
    ∫ z in U, f z * φ.val z
  rw [integral_withDensity_eq_integral_toReal_smul hfcont.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hf₀ _), smul_eq_mul]
  exact integral_subtype_comap hU.measurableSet (fun z => f z * φ.val z)

/-- The structural receiver survives the penalty limit and the decreasing compact-obstacle limit. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionJointTransfer {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ w : PParabolic.Coefficient.Internal.IntrinsicConstants, (p.val < 2 → w.L = 9 * Real.sqrt n) ∧
      ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
        PParabolic.Coefficient.Internal.ReceptionAt p A w := by
  classical
  let ε : ℝ := 1/8
  have hε₀ : 0 < ε := by norm_num [ε]
  have hε₁ : ε < 1/4 := by norm_num [ε]
  obtain ⟨w, hwL, hreceive⟩ := receptionApproximateReceiver hn p hp ν Λ ν₁ ε hε₀ hε₁
  refine ⟨w, hwL, ?_⟩
  intro A inst q r hq hr hs K hK hstrip a ha
  let s := receptionTime p r q
  have hs_pos : 0 < s := hs
  let d := CapacityDatum.ofBall (Internal.intrinsicBallDatum w a r s ha hr hs K hK hstrip)
  change (∃ c, IsRealCapacity p A d c ∧ w.Cstar * (q * r ^ n) < c) →
    Internal.ReceivesOn p A w q r s d
  rintro ⟨c, hc, hstrict⟩
  have hd : IsReceptionDatum p w.L r q d := ⟨rfl, rfl, rfl, hstrip⟩
  let Q := d.toReferenceCylinder
  let U := continuation d.domain d.bottom
  have hU : IsOpen U := isOpen_continuation _ _
  have hcapGraph := ((parabolicCapacity_characterization hn p hp ν Λ ν₁ A d
    (parabolicCapacity hn p hp ν Λ ν₁ A d)).mpr rfl).1
  have hcapacity : w.Cstar * q * r^n < parabolicCapacity hn p hp ν Λ ν₁ A d := by
    rw [← hc.mass_eq hcapGraph, mul_assoc]
    exact hstrict
  obtain ⟨ψ, N, hψ, hN, hsmooth⟩ :=
    receptionOuterObstacles p ε hε₀ hε₁ w.L r q w.four_lt_L hr hq d hd
  have hψN (l : ℕ) : tsupport (ψ l).function ⊆ N l := (hψ.2.2.1 l).2.2.2.1
  have hψa (l : ℕ) (z : Space n × ℝ) : (ψ l).function z ≤ d.height :=
    ((hψ.2.2.1 l).2.2.2.2 z).1
  have happrox (l : ℕ) : Nonempty (Internal.CapacityObstacleApproximation p A Q (ψ l) d.height) :=
    Internal.exists_capacityObstacleApproximation hn p hp ν Λ ν₁ A Q d.height d.height_pos
      (ψ l) (hsmooth l).continuous (hψa l) ((hψN l).trans (hψ.2.2.1 l).2.2.1)
  let P (l : ℕ) := Classical.choice (happrox l)
  have hv (l : ℕ) := And.intro (P l).identifies (P l).riesz
  have hc₀ : 0 < w.c₀ ∧ w.c₀ ≤ 1 := ⟨w.c₀_pos, w.c₀_le_one⟩
  have hη : 0 < w.η ∧ w.η < 1/4 := ⟨w.η_pos, w.η_lt_quarter⟩
  have hfixed (l : ℕ) :=
    receptionFixedOuterPositivity hn p hp ν Λ ν₁ A ε hε₀ hε₁ w.L r q w.four_lt_L hr hq
      d hd ψ N hψ hsmooth hN l (P l).penalty (P l).potential (P l).source (hv l)
      w.Cstar w.c₀ w.η w.Cstar_pos hc₀ hη (P l).locallyUniform
      (receptionFixedOuterMass hn p hp ν Λ ν₁ A d ψ N hψ l (P l).penalty (P l).penaltyGradient
        (P l).potential (P l).source (hv l) (P l).penaltyRay (P l).converges
        (fun k => ((P l).penaltySupport k).trans (preimage_mono (hψN l)))).1
  have hcompact := receptionCompactTransfer hn p hp ν Λ ν₁ A ε hε₀ hε₁ w.L r q
    w.four_lt_L hr hq d hd ψ N hψ hsmooth hN (fun l => (P l).potential) (fun l => (P l).source) hv
    w.Cstar w.c₀ w.η w.Cstar_pos hc₀ hη
  have hpos := hcompact (fun l => hfixed l (by
    intro k hk
    let u := (P l).penalty k
    let G := (P l).penaltyGradient k
    let g := penaltySource k (ψ l).function u
    -- Extend the reaction by zero outside the ray to control its ambient support.
    let f := U.indicator g
    have hfg : EqOn f g U := fun z hz => indicator_of_mem hz _
    have hae : g =ᵐ[volume.restrict U] f :=
      (ae_restrict_mem hU.measurableSet).mono fun _ hz => (hfg hz).symm
    have hu := reception_penalty_ray_solution p (ν := ν) (Λ := Λ) A Q d.height d.height_pos.le
      (ψ l) (hsmooth l).continuous (hψa l) k u G ((P l).penaltyRay k) ((P l).penaltyContinuous k)
      (fun z hz => ((P l).penaltyBounded k z hz).1)
    have hweak : _root_.PParabolic.Coefficient.IsWeakSolutionWith p A U u G f :=
      Internal.penalty_weak_congr (ν := ν) (Λ := Λ) hu .rfl .rfl hae
    have hslabs (T : ℝ) (hT : d.bottom < T) : HasZeroSlabSolution p A d.domain hT u G f := by
      have hsub : spaceTimeCylinder d.domain.carrier d.bottom T ⊆ U :=
        fun _ hz => ⟨hz.1, hz.2.1⟩
      exact Internal.penalty_slab_congr (ν := ν) (Λ := Λ) ((P l).penaltyRay k T hT) .rfl .rfl
        (ae_mono (Measure.restrict_mono_set _ hsub) hae)
    have hf : ∀ᵐ z ∂volume.restrict U, 0 ≤ f z := hae.mono fun z hz => by
      rw [← hz]
      exact mul_nonneg (Nat.cast_nonneg k.val) (le_max_right _ _)
    have hsupp : tsupport f ⊆ tsupport (ψ l).function := by
      apply closure_minimal _ isClosed_closure
      intro z hz
      by_contra hzs
      apply hz
      by_cases hzU : z ∈ U
      · rw [hfg hzU]
        change (k.val : ℝ) * max ((ψ l).function z - u z) 0 = 0
        have hu₀ : 0 ≤ u z := ((P l).penaltyBounded k z hzU).1
        rw [image_eq_zero_of_notMem_tsupport hzs, max_eq_right (sub_nonpos.mpr hu₀), mul_zero]
      · exact indicator_of_notMem hzU _
    have hm : w.Cstar * q * r^n < ∫ z in U, f z := by
      rw [← integral_congr_ae hae]
      exact hk
    exact hreceive A r q hr hq d hd u G f hweak ((P l).penaltyBounded k) hf
      (hsupp.trans ((hψN l).trans (hN l))) ((P l).closedZero k)
      (fun T hT => (hslabs T hT).1.1.source_memLp) hslabs hm)) hcapacity
  have hfit {R : ℝ} (hR : R ≤ w.L * r) {x : Space n} {t : ℝ}
      (hx : x ∈ euclideanBall R) (ht₀ : -s ≤ t) (ht₁ : t < s) : (x,t) ∈ cylinder Q := by
    have hLr : 0 < w.L * r := mul_pos (by linarith only [w.four_lt_L]) hr
    change x ∈ d.domain.carrier ∧ t ∈ Ioo d.bottom d.top
    rw [hd.1, hd.2.1, hd.2.2.1]
    exact ⟨(show spatialLength x < R from hx).trans_le
      (hR.trans (by rw [mul_assoc]; linarith only [hLr])),
      (show -5 * s < -s by linarith only [hs_pos]).trans_le ht₀, ht₁⟩
  have heval (z : cylinder Q) :
      (compactPotential hn p hp ν Λ ν₁ A d (Q.rayInclusion z) : EReal) =
        Internal.cylinderReduction p A d z :=
    (((compactPotential_characterization hn p hp ν Λ ν₁ A d _).mpr rfl) (Q.rayInclusion z)).1
  constructor
  · intro hdeg x hx t ht
    have hz := hfit le_rfl hx ht.1 (ht.2.trans_lt (by linarith only [hs_pos]))
    refine ⟨hz, ?_⟩
    rw [← heval ⟨(x,t), hz⟩]
    exact EReal.coe_le_coe_iff.mpr (hpos.1 hdeg (Q.rayInclusion ⟨(x,t), hz⟩)
      ⟨by rwa [FunctionSpaces.Internal.quantitativePhysicalBall_zero], ht⟩)
  · intro hsing x hx t ht
    have hwindow : w.η * s < s :=
      mul_lt_of_lt_one_left hs_pos (w.η_lt_quarter.trans (by norm_num))
    have ht₀ : -(w.η * s) ≤ t := by simpa only [neg_mul] using ht.1
    have hR : r ≤ w.L * r := le_mul_of_one_le_left hr.le (by linarith only [w.four_lt_L])
    have hz := hfit hR hx ((neg_le_neg hwindow.le).trans ht₀) (ht.2.trans_lt hwindow)
    refine ⟨hz, ?_⟩
    rw [← EReal.coe_mul, ← heval ⟨(x,t), hz⟩]
    exact EReal.coe_le_coe_iff.mpr (hpos.2 hsing (Q.rayInclusion ⟨(x,t), hz⟩)
      ⟨by rwa [FunctionSpaces.Internal.quantitativePhysicalBall_zero], ht₀, ht.2⟩)

/-- Feed the selected real capacity into the joint witness on the given condenser. -/
private theorem receives_on_of_reception_datum {n : ℕ} (hn : 2 ≤ n) (p : Exponent)
    (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (w : Internal.IntrinsicConstants) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (hrec : Internal.ReceptionAt p A w) (r q : ℝ) (hr : 0 < r) (hq : 0 < q)
    (d : CapacityDatum n) (hd : IsReceptionDatum p w.L r q d)
    (hmass : w.Cstar * q * r ^ n < parabolicCapacity hn p hp ν Λ ν₁ A d) :
    Internal.ReceivesOn p A w q r (receptionTime p r q) d := by
  let s := receptionTime p r q
  have hs : 0 < s := mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _)
  have hstrip : d.compactSet ⊆ Internal.pastStrip n r s := hd.2.2.2
  let d' := CapacityDatum.ofBall
    (Internal.intrinsicBallDatum w d.height r s d.height_pos hr hs d.compactSet d.isCompact hstrip)
  have hdatum : d' = d := by
    obtain ⟨⟨⟨D, hDo, hDc, hDb, hDs⟩, b, t, hbt⟩, a, K, ha, hK, hsub⟩ := d
    obtain ⟨hD, hb, ht, _⟩ := hd
    change D = euclideanBall (8 * w.L * r) at hD
    change b = -5 * s at hb
    change t = s at ht
    subst D b t
    rfl
  have hreceive := hrec q r hq hr hs d.compactSet d.isCompact hstrip d.height d.height_pos
  change (∃ c, IsRealCapacity p A d' c ∧ w.Cstar * (q * r ^ n) < c) →
    Internal.ReceivesOn p A w q r s d' at hreceive
  rw [hdatum] at hreceive
  apply hreceive
  exact ⟨parabolicCapacity hn p hp ν Λ ν₁ A d,
    ((parabolicCapacity_characterization hn p hp ν Λ ν₁ A d _).mpr rfl).1,
    by simpa only [mul_assoc] using hmass⟩

/-- A lower bound on the finite-cylinder reduction gives the same real bound on the ray. -/
private theorem le_compact_potential_of_le_cylinder_reduction {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : CapacityDatum n) (z : continuation d.domain d.bottom) (c : ℝ)
    (hz : z.val ∈ cylinder d.toReferenceCylinder)
    (hc : (c : EReal) ≤ Internal.cylinderReduction p A d ⟨z.val, hz⟩) :
    c ≤ compactPotential hn p hp ν Λ ν₁ A d z := by
  have hpoint : d.toReferenceCylinder.rayInclusion ⟨z.val, hz⟩ = z := Subtype.ext rfl
  have hvalue := (((compactPotential_characterization hn p hp ν Λ ν₁ A d _).mpr rfl) z).1
  change (c : EReal) ≤ Internal.continuationReduction p A d
    (d.toReferenceCylinder.rayInclusion ⟨z.val, hz⟩) at hc
  rw [hpoint, ← hvalue] at hc
  exact EReal.coe_le_coe_iff.mp hc

set_option linter.unusedVariables false in
/-- The degenerate branch of reception on the given condenser. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionDegenerate {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (hp₂ : 2 < p.val) (w : PParabolic.Coefficient.Internal.IntrinsicConstants)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (hrec : PParabolic.Coefficient.Internal.ReceptionAt p A w) :
    ∀ (r q : ℝ) (hr : 0 < r) (hq : 0 < q) (d : PParabolic.Coefficient.CapacityDatum n)
      (hd : IsReceptionDatum p w.L r q d),
      w.Cstar*q*r^n < PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A (d) →
      (∀ z : continuation d.domain d.bottom,
        z.val ∈ (quantitativePhysicalBall (0 : Space n) (w.L*r) ×ˢ
          Icc (-(receptionTime p r q)) ((receptionTime p r q)/2)) →
        q ≤ PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A (d) z) := by
  intro r q hr hq d hd hmass z hz
  have hreceive := receives_on_of_reception_datum hn p hp ν Λ ν₁ w A hrec r q hr hq d hd hmass
  have hx : z.val.1 ∈ euclideanBall (w.L * r) := by
    simpa only [FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hz.1
  obtain ⟨hcyl, hbound⟩ := hreceive.1 hp₂ z.val.1 hx z.val.2 hz.2
  exact le_compact_potential_of_le_cylinder_reduction hn p hp ν Λ ν₁ A d z q hcyl hbound

set_option linter.unusedVariables false in
/-- The singular branch of reception on the given condenser. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionSingular {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ)
    (hp₂ : p.val < 2) (w : PParabolic.Coefficient.Internal.IntrinsicConstants)
    (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (hrec : PParabolic.Coefficient.Internal.ReceptionAt p A w) :
    ∀ (r q : ℝ) (hr : 0 < r) (hq : 0 < q) (d : PParabolic.Coefficient.CapacityDatum n)
      (hd : IsReceptionDatum p w.L r q d),
      w.Cstar*q*r^n < PParabolic.Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A (d) →
      (∀ z : continuation d.domain d.bottom,
        z.val ∈ (quantitativePhysicalBall (0 : Space n) (r) ×ˢ
          Icc (-(w.η*(receptionTime p r q))) (w.η*(receptionTime p r q))) →
        w.c₀ * q ≤ PParabolic.Coefficient.compactPotential hn p hp ν Λ ν₁ A (d) z) := by
  intro r q hr hq d hd hmass z hz
  have hreceive := receives_on_of_reception_datum hn p hp ν Λ ν₁ w A hrec r q hr hq d hd hmass
  have hx : z.val.1 ∈ euclideanBall r := by
    simpa only [FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hz.1
  obtain ⟨hcyl, hbound⟩ := hreceive.2 hp₂ z.val.1 hx z.val.2
    (by simpa only [neg_mul] using hz.2)
  exact le_compact_potential_of_le_cylinder_reduction hn p hp ν Λ ν₁ A d z (w.c₀ * q) hcyl hbound

/-- A successful capacity test gives reception on both guarded windows at one structural witness. -/
theorem _root_.PParabolic.Coefficient.Internal.reception {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ w : PParabolic.Coefficient.Internal.IntrinsicConstants, (p.val < 2 → w.L = 9 * Real.sqrt n) ∧
      ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
        PParabolic.Coefficient.Internal.ReceptionAt p A w := by
  exact receptionJointTransfer hn p hp ν Λ ν₁

/-- Choose the reception constants uniformly before the operator and condenser. -/
theorem _root_.PParabolic.Coefficient.Internal.receptionStructuralConstants {n : ℕ} (hn : 2 ≤ n)
    (p : Exponent) (hp : IsWienerExponent n p) (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) :
    ∃ w : PParabolic.Coefficient.Internal.IntrinsicConstants, (p.val < 2 → w.L = 9 * Real.sqrt n) ∧
      ∀ (A : StructureOperator n) [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A],
        PParabolic.Coefficient.Internal.ReceptionAt p A w := by
  exact reception hn p hp ν Λ ν₁

end PParabolic.Coefficient.Internal
