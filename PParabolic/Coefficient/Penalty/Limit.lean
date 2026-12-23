/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import PParabolic.Coefficient.Penalty.Definitions
import PParabolic.Coefficient.Obstacle.LowerPoisson
import PParabolic.Coefficient.Penalty.Basic

/-!
Identifies the pointwise supremum of the penalty solutions with the obstacle
potential and proves locally uniform convergence. The reaction measures
converge on compact tests to the Riesz measure of the potential.
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace PParabolic.Coefficient.Internal

set_option linter.unusedVariables false in
/-- In dimension at least two and the Wiener exponent range, a nonnegative bounded structural
superparabolic function that dominates a continuous bounded obstacle almost everywhere on the
reference continuation dominates it pointwise there, with the obstacle supported inside the
reference cylinder. -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyCanonicalDomination {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    (U : Space n × ℝ → ℝ)
    (hU : PParabolic.Coefficient.IsSuperparabolic p A (continuation Q.domain Q.bottom)
      (fun z => (U z : EReal)))
    (hb : ∀ z ∈ continuation Q.domain Q.bottom, U z ∈ Icc 0 a)
    (hdom : ∀ᵐ z ∂volume.restrict (continuation Q.domain Q.bottom), ψ.function z ≤ U z) :
    ∀ z ∈ continuation Q.domain Q.bottom, ψ.function z ≤ U z := by
  let Ω := continuation Q.domain Q.bottom
  have hΩ : IsOpen Ω := isOpen_continuation Q.domain Q.bottom
  have hlocal : Internal.locallyBoundedValues Ω U := by
    intro z hz
    refine ⟨a, eventually_mem_nhdsWithin.mono fun y hy => ?_⟩
    rw [abs_of_nonneg (hb y hy).1]
    exact (hb y hy).2
  intro z hz
  let zΩ : Ω := ⟨z, hz⟩
  have hrep := Internal.pastRepresentative hn p hp ν Λ ν₁ A Ω hΩ U hlocal hU zΩ
  apply le_of_forall_lt_imp_le_of_dense
  intro c hc
  let N := {y | c < ψ.function y}
  have hNopen : IsOpen N := isOpen_lt continuous_const hψ
  have hN : N ∈ 𝓝 z := hNopen.mem_nhds hc
  let S := N ∩ {y : Space n × ℝ | y.2 < z.2}
  have hS : MeasurableSet S :=
    (hNopen.inter (isOpen_lt continuous_snd continuous_const)).measurableSet
  have hcU : ∀ᵐ y ∂(volume.restrict Ω).restrict S, (c : EReal) ≤ (U y : EReal) := by
    filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae hdom] with y hy hyU
    exact EReal.coe_le_coe_iff.mpr (hy.1.le.trans hyU)
  apply EReal.coe_le_coe_iff.mp
  rw [hrep]
  exact (le_essInf_of_ae_le _ hcU).trans (le_iSup_of_le N (le_iSup_of_le hN le_rfl))

/-- The pointwise supremum of the continuous
penalty rays equals the balayage on the reference continuation (`lem:penalty`). -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyIdentifyLimit {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    (haPos : 0 < a) (u : PositiveIndex → Space n × ℝ → ℝ)
    (G : PositiveIndex → Space n × ℝ → HilbertVec n)
    (hu : ∀ k, HasPenaltyRay p A Q ψ k (u k) (G k))
    (hc : ∀ k T, Q.bottom < T → HasClosedZeroValues Q.domain Q.bottom T (u k)) :
    IsObstaclePotential p A Q ψ (fun z => ⨆ k, u k z) := by
  let Ω := continuation Q.domain Q.bottom
  let U (z : Space n × ℝ) := ⨆ k, u k z
  have hΩ : IsOpen Ω := isOpen_continuation Q.domain Q.bottom
  have hcont (k : PositiveIndex) : ContinuousOn (u k) Ω := by
    intro z hz
    let T := z.2 + 1
    have hzT : z.2 < T := lt_add_one _
    let S := spaceTimeCylinder Q.domain.carrier Q.bottom T
    have hzS : z ∈ S := ⟨hz.1, hz.2, hzT⟩
    have hS : IsOpen S := Q.domain.isOpen.prod isOpen_Ioo
    have huS : ContinuousOn (u k) S :=
      (hc k T (hz.2.trans hzT)).1.mono (Set.prod_mono subset_closure Ioo_subset_Icc_self)
    exact ((huS z hzS).continuousAt (hS.mem_nhds hzS)).continuousWithinAt
  obtain ⟨hb, hU⟩ :=
    penaltyMonotoneSuperparabolicLimit hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ u G hu hcont
  have hae :=
    (penaltyDeficitToZero hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ haPos u G hu).2.2
  have hdom := penaltyCanonicalDomination hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ U hU hb hae
  let v : Coefficient.Internal.pointwiseMajorants p A Ω ψ.function :=
    ⟨fun z => (U z : EReal), hU.2, fun z hz =>
      ⟨EReal.coe_nonneg.mpr (hb z hz).1, EReal.coe_le_coe_iff.mpr (hdom z hz)⟩⟩
  intro z
  change (U z.val : EReal) = balayage p A Q.domain Q.bottom ψ z
  apply le_antisymm
  · apply le_of_not_gt
    intro hlt
    obtain ⟨c, hPc, hcU⟩ := EReal.exists_between_coe_real hlt
    have hbound : U z.val ≤ c := by
      let : Nonempty PositiveIndex := ⟨⟨1, Nat.one_pos⟩⟩
      apply ciSup_le
      intro k
      have hk := penaltyBelowBalayage hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ
        k (u k) (G k) (hu k) (hc k) z
      exact EReal.coe_le_coe_iff.mp (hk.trans hPc.le)
    exact (not_le_of_gt hcU) (EReal.coe_le_coe_iff.mpr hbound)
  · have hminor := (Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Ω hΩ
      (Coefficient.Internal.pointwiseReduction p A Ω ψ.function)).2.1 z.val z.property
    exact hminor.trans (iInf_le
      (fun w : Coefficient.Internal.pointwiseMajorants p A Ω ψ.function => w.val z.val) v)

set_option linter.unusedVariables false in
/-- The continuous obstacle potential is the
locally uniform limit of the increasing penalty rays (`lem:penalty`). -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyLocallyUniform {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    (haPos : 0 < a) (u : PositiveIndex → Space n × ℝ → ℝ)
    (G : PositiveIndex → Space n × ℝ → HilbertVec n)
    (hu : ∀ k, HasPenaltyRay p A Q ψ k (u k) (G k))
    (hc : ∀ k, ContinuousOn (u k) (continuation Q.domain Q.bottom))
    (v : Space n × ℝ → ℝ) (hv : IsObstaclePotential p A Q ψ v)
    (hpoint : ∀ z ∈ continuation Q.domain Q.bottom,
      Tendsto (fun k => u k z) atTop (𝓝 (v z)))
    (horder : (∀ k z, z ∈ continuation Q.domain Q.bottom →
      0 ≤ u k z ∧ u k z ≤ u (⟨k.val + 1, Nat.succ_pos k.val⟩ : PositiveIndex) z ∧
        u (⟨k.val + 1, Nat.succ_pos k.val⟩ : PositiveIndex) z ≤ a)) :
    ContinuousOn v (continuation Q.domain Q.bottom) ∧
      TendstoLocallyUniformlyOn u v atTop (continuation Q.domain Q.bottom) := by
  obtain ⟨_, hw, hwc⟩ :=
    continuousObstacleInterior hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ
  have hvc : ContinuousOn v (continuation Q.domain Q.bottom) :=
    hwc.congr fun z hz => EReal.coe_injective ((hv ⟨z, hz⟩).trans (hw ⟨z, hz⟩).symm)
  refine ⟨hvc, Monotone.tendstoLocallyUniformlyOn_of_forall_tendsto hc ?_ hvc hpoint⟩
  intro z hz
  let i (j : ℕ) : PositiveIndex := ⟨j + 1, Nat.succ_pos j⟩
  have hm : Monotone (fun j => u (i j) z) :=
    monotone_nat_of_le_succ fun j => (horder (i j) z hz).2.1
  have hi (k : PositiveIndex) : i (k.val - 1) = k :=
    Subtype.ext (Nat.sub_add_cancel k.property)
  intro k l hkl
  simpa only [hi] using hm (Nat.sub_le_sub_right hkl 1)

/-- The signed equation on every finite horizon identifies the actual
reaction density with the Riesz measure of the penalty ray. -/
private theorem penalty_ray_riesz_measure_with {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom)
    (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a)
    (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : HasPenaltyRay p A Q ψ k u G)
    (hc : ContinuousOn u (continuation Q.domain Q.bottom))
    (h₀ : ∀ z ∈ continuation Q.domain Q.bottom, 0 ≤ u z) :
    IsRieszMeasureWith p A (continuation Q.domain Q.bottom) u G
      (penaltyMeasure Q (penaltySource k ψ.function u)) := by
  let Ω := continuation Q.domain Q.bottom
  let S (T : ℝ) := spaceTimeCylinder Q.domain.carrier Q.bottom T
  let f := penaltySource k ψ.function u
  let ρ : Measure Ω := volume.comap Subtype.val
  have hΩ : IsOpen Ω := isOpen_continuation Q.domain Q.bottom
  have htop (j : ℕ) : Q.bottom < Q.bottom + (j : ℝ) + 1 := by
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hraw : Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Ω u G := by
    refine ⟨hc.aestronglyMeasurable hΩ.measurableSet, ?_, ?_⟩
    · rw [show Ω = ⋃ j : ℕ, S (Q.bottom + (j : ℝ) + 1) from
        (Internal.penalty_slab_cover Q.domain Q.bottom).symm, aestronglyMeasurable_iUnion_iff]
      exact fun j => (hu _ (htop j)).1.1.rawEnergy.2.1
    · intro E hE hcE s t hst hsub
      let T := max Q.bottom t + 1
      have hbT : Q.bottom < T := (le_max_left _ _).trans_lt (lt_add_one _)
      have htT : t < T := (le_max_right _ _).trans_lt (lt_add_one _)
      exact (hu T hbT).1.1.rawEnergy.2.2 E hE hcE s t hst
        (fun z hz => ⟨(hsub hz).1, (hsub hz).2, hz.2.2.trans_lt htT⟩)
  have hfcont : Continuous fun z : Ω => f z.val :=
    (continuousOn_const.mul ((hψ.continuousOn.sub hc).sup continuousOn_const)).domRestrict
  have hf₀ (z : Space n × ℝ) : 0 ≤ f z :=
    mul_nonneg (Nat.cast_nonneg k.val) (le_max_right _ _)
  have hfa (z : Ω) : f z.val ≤ (k.val : ℝ) * a := by
    exact mul_le_mul_of_nonneg_left
      (max_le ((sub_le_self _ (h₀ z.val z.property)).trans (hψa z.val))
        ha) (Nat.cast_nonneg k.val)
  let : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let : IsFiniteMeasureOnCompacts (penaltyMeasure Q f) := by
    constructor
    intro K hK
    change (ρ.withDensity fun z => ENNReal.ofReal (f z.val)) K < ⊤
    rw [withDensity_apply _ hK.measurableSet]
    calc
      _ ≤ ∫⁻ _ in K, ENNReal.ofReal ((k.val : ℝ) * a) ∂ρ :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hfa z)
      _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply_univ,
          (MeasurableEmbedding.subtype_coe hΩ.measurableSet).comap_apply]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (hK.image continuous_subtype_val).measure_lt_top
  refine ⟨WeakData.of_rawEnergy (ν := ν) (Λ := Λ) hΩ hraw MemLp.zero,
    inferInstance, inferInstance, fun φ => ?_⟩
  obtain ⟨M, hM⟩ := (φ.property.2.1.isCompact.image continuous_snd).bddAbove
  let T := max Q.bottom M + 1
  have hbT : Q.bottom < T := (le_max_left _ _).trans_lt (lt_add_one _)
  have hMT : M < T := (le_max_right _ _).trans_lt (lt_add_one _)
  let φ' : Analysis.smoothTestSubmodule (S T) :=
    ⟨φ.val, φ.property.1, φ.property.2.1, fun z hz => ⟨(φ.property.2.2 hz).1,
      (φ.property.2.2 hz).2, (hM ⟨z, hz, rfl⟩).trans_lt hMT⟩⟩
  have hsub : S T ⊆ Ω := fun _ hz => ⟨hz.1, hz.2.1⟩
  have he : smoothTestOfSubset hsub φ' = φ := Subtype.ext rfl
  calc
    _ = ∫ z in Ω, f z * φ.val z := by
      rw [← he, ← integral_weakIntegrand_of_subset hsub, ← integral_source_of_subset hsub]
      exact (hu T hbT).1.2 φ'
    _ = ∫ z : Ω, φ.val z.val ∂penaltyMeasure Q f := by
      change _ = ∫ z : Ω, φ.val z.val ∂(ρ.withDensity fun z => ENNReal.ofReal (f z.val))
      rw [integral_withDensity_eq_integral_toReal_smul hfcont.measurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal (hf₀ _), smul_eq_mul]
      exact (integral_subtype_comap hΩ.measurableSet (fun z => f z * φ.val z)).symm

theorem _root_.PParabolic.Coefficient.Internal.penaltyRayRieszMeasureWith
    {n : ℕ} (p : Exponent) {ν Λ : ℝ}
    (A : StructureOperator n) [IsPStructure p ν Λ A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a) (ψ : ObstacleDatum Q.domain Q.bottom)
    (hψ : Continuous ψ.function) (hψa : ∀ z, ψ.function z ≤ a)
    (k : PositiveIndex) (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hu : HasPenaltyRay p A Q ψ k u G)
    (hc : ContinuousOn u (continuation Q.domain Q.bottom))
    (h₀ : ∀ z ∈ continuation Q.domain Q.bottom, 0 ≤ u z) :
    IsRieszMeasureWith p A (continuation Q.domain Q.bottom) u G
      (penaltyMeasure Q (penaltySource k ψ.function u)) :=
  PParabolic.Coefficient.Internal.penalty_ray_riesz_measure_with (ν := ν) (Λ := Λ) p A Q a ha ψ hψ hψa k u G hu hc h₀

/-- The reaction measures on the
continuation converge on compact tests to the obstacle potential's Riesz measure (`lem:penalty`). -/
theorem _root_.PParabolic.Coefficient.Internal.penaltyRieszConvergence {n : ℕ}
    (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (Q : ReferenceCylinder n) (a : ℝ) (ha : 0 ≤ a)
    (ψ : ObstacleDatum Q.domain Q.bottom) (hψ : Continuous ψ.function)
    (hψa : ∀ z, ψ.function z ≤ a) (hψQ : tsupport ψ.function ⊆ cylinder Q)
    (haPos : 0 < a) (u : PositiveIndex → Space n × ℝ → ℝ)
    (G : PositiveIndex → Space n × ℝ → HilbertVec n)
    (hu : ∀ k, HasPenaltyRay p A Q ψ k (u k) (G k))
    (hc : ∀ k, ContinuousOn (u k) (continuation Q.domain Q.bottom))
    (v : Space n × ℝ → ℝ) (hv : IsObstaclePotential p A Q ψ v) :
    ∃ m : Measure (continuation Q.domain Q.bottom), IsRieszMeasure p A _ v m ∧
      (∀ k, IsRieszMeasureWith p A _ (u k) (G k)
        ((fun k => penaltyMeasure Q (penaltySource k ψ.function (u k))) k)) ∧
      ConvergesOnCompactTests atTop (fun k => penaltyMeasure Q (penaltySource k ψ.function (u k))) m := by
  let Ω := continuation Q.domain Q.bottom
  let μ (k : PositiveIndex) := penaltyMeasure Q (penaltySource k ψ.function (u k))
  have hΩ : IsOpen Ω := isOpen_continuation Q.domain Q.bottom
  choose w hw hwclosed hwc hwb using fun k =>
    Internal.penalty_continuous_ray hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k (u k) (G k) (hu k)
  have hwu (k : PositiveIndex) : EqOn (w k) (u k) Ω := by
    obtain ⟨_, _, _, huniq, _⟩ :=
      penaltyContinuation hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ k
    exact Measure.eqOn_open_of_ae_eq
      ((huniq (w k) ⟨G k, hw k⟩).trans (huniq (u k) ⟨G k, hu k⟩).symm)
      hΩ (hwc k) (hc k)
  have hb (k : PositiveIndex) (z : Space n × ℝ) (hz : z ∈ Ω) : u k z ∈ Icc 0 a :=
    hwu k hz ▸ hwb k z hz
  have hinc (z : Space n × ℝ) (hz : z ∈ Ω) : Monotone (fun k => u k z) := by
    let T := z.2 + 1
    have hzT : z.2 < T := lt_add_one _
    have hsub : spaceTimeCylinder Q.domain.carrier Q.bottom T ⊆ Ω :=
      fun _ hy => ⟨hy.1, hy.2.1⟩
    exact Internal.penalty_order_on_slab hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ u G hu
      (hz.2.trans hzT) (fun k => (hc k).mono hsub)
      (fun k y hy => (hb k y (hsub hy)).1) z ⟨hz.1, hz.2, hzT⟩
  have hidentified :=
    penaltyIdentifyLimit hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ haPos w G hw hwclosed
  have hpoint (z : Space n × ℝ) (hz : z ∈ Ω) :
      Tendsto (fun k => u k z) atTop (𝓝 (v z)) := by
    have hsup : (⨆ k, u k z) = v z := by
      simp only [← hwu _ hz]
      exact EReal.coe_injective ((hidentified ⟨z, hz⟩).trans (hv ⟨z, hz⟩).symm)
    have hupper : BddAbove (range fun k => u k z) := ⟨a, by
      rintro _ ⟨k, rfl⟩
      exact (hb k z hz).2⟩
    simpa only [hsup] using tendsto_atTop_ciSup (hinc z hz) hupper
  obtain ⟨hvc, hlim⟩ :=
    penaltyLocallyUniform hn p hp ν Λ ν₁ A Q a ha ψ hψ hψa hψQ haPos u G hu hc v hv
      hpoint (fun k z hz => ⟨(hb k z hz).1, hinc z hz (Nat.le_succ k.val),
        (hb _ z hz).2⟩)
  have hμ (k : PositiveIndex) : IsRieszMeasureWith p A Ω (u k) (G k) (μ k) :=
    penalty_ray_riesz_measure_with (ν := ν) (Λ := Λ) p A Q a ha ψ hψ hψa k (u k) (G k)
      (hu k) (hc k) (fun z hz => (hb k z hz).1)
  obtain ⟨m, hm, hconv⟩ :=
    boundedRieszConvergence hn p hp ν Λ ν₁ A Ω hΩ a u v μ
      (fun k => ⟨G k, hμ k⟩) hb hinc hvc hlim
  exact ⟨m, hm, hμ, hconv⟩

end PParabolic.Coefficient.Internal
