/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Wiener.Definitions
public import PParabolic.Coefficient.Foundations.AffineReference
public import PParabolic.Boundary.Coefficient.Selection.IntrinsicWitness
public import PParabolic.Coefficient.Capacity.ParabolicCapacity
public import PParabolic.Coefficient.Capacity.CompactPotential
import PParabolic.Coefficient.Capacity.ParabolicCapacityCharacterization
import PParabolic.Coefficient.Capacity.CompactPotentialCharacterization
import PParabolic.Coefficient.Capacity.Reference
import PParabolic.Coefficient.Reception.OuterObstacles
import PParabolic.Coefficient.Equation.Scaling

/-! Comparisons, intrinsic scaling, and reception for the coefficient Wiener test. -/

public section

open Set Filter MeasureTheory
open scoped ENNReal Topology
open PParabolic.Coefficient.Internal (IntrinsicConstants ReceptionAt intrinsicCapacityData)

namespace PParabolic.Coefficient.Internal

open Equation.LocalEnergy.Scaling (affineSpaceTime affineSpaceTimeHomeomorph)

variable {n : ℕ}

/-- Capacity increases with the compact set in `eq:set-monotonicity`. -/
theorem capacityMonoSet (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d₁ d₂ : CapacityDatum n)
    (hQ : d₁.toReferenceCylinder = d₂.toReferenceCylinder) (ha : d₁.height = d₂.height)
    (hK : d₁.compactSet ⊆ d₂.compactSet) :
    Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d₁ ≤
      Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d₂ := by
  have hc₁ := (parabolicCapacity_characterization hn p hp ν Λ ν₁ A d₁ _).mpr rfl
  have hc₂ := (parabolicCapacity_characterization hn p hp ν Λ ν₁ A d₂ _).mpr rfl
  apply (ENNReal.ofReal_le_ofReal_iff hc₂.1.1).mp
  rw [hc₁.2.1, hc₂.2.1]
  have hsub : (Subtype.val ⁻¹' d₁.compactSet : Set (continuation d₁.domain d₁.bottom)) ⊆
      Subtype.val ⁻¹' d₂.compactSet := preimage_mono hK
  cases d₁
  cases d₂
  cases hQ
  cases ha
  apply sSup_le
  rintro m ⟨μ, ⟨hs, hu⟩, rfl⟩
  exact (measure_mono (μ := μ) hsub).trans (le_sSup ⟨μ, ⟨hs.trans hsub, hu⟩, rfl⟩)

/-- Capacity increases with the height in `eq:cap-height-monotone`. -/
theorem capacityMonoHeight (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d₁ d₂ : CapacityDatum n)
    (hQ : d₁.toReferenceCylinder = d₂.toReferenceCylinder) (hK : d₁.compactSet = d₂.compactSet)
    (ha : d₁.height ≤ d₂.height) :
    Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d₁ ≤
      Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d₂ := by
  have hc₁ := (parabolicCapacity_characterization hn p hp ν Λ ν₁ A d₁ _).mpr rfl
  have hc₂ := (parabolicCapacity_characterization hn p hp ν Λ ν₁ A d₂ _).mpr rfl
  apply (ENNReal.ofReal_le_ofReal_iff hc₂.1.1).mp
  rw [hc₁.2.1, hc₂.2.1]
  cases d₁
  cases d₂
  cases hQ
  cases hK
  apply sSup_le_sSup
  rintro m ⟨μ, ⟨hs, u, hu, hμ, hzero⟩, rfl⟩
  exact ⟨μ, ⟨hs, u, fun z hz => ⟨(hu z hz).1, (hu z hz).2.trans ha⟩, hμ, hzero⟩, rfl⟩

/-- Enlarging the reference cylinder decreases capacity in `eq:domain-capacity`. -/
theorem capacityAntitoneReference (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d₁ d₂ : CapacityDatum n)
    (hQ : cylinder d₁.toReferenceCylinder ⊆ cylinder d₂.toReferenceCylinder)
    (hK : d₁.compactSet = d₂.compactSet) (ha : d₁.height = d₂.height) :
    Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d₂ ≤
      Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d₁ := by
  have hc₁ := (parabolicCapacity_characterization hn p hp ν Λ ν₁ A d₁ _).mpr rfl
  have hc₂ := (parabolicCapacity_characterization hn p hp ν Λ ν₁ A d₂ _).mpr rfl
  obtain ⟨μ, u, hu, hμ, hzero, hs, hmass⟩ := hc₂.2.2
  obtain ⟨hR, v, hv, hvzero, hvbound⟩ :=
    fixedSourceOnNestedReferences hn p hp ν Λ ν₁ A d₁ d₂ hQ hK ha μ u hμ hs hzero
      (fun z hz => (hu ⟨z, hz⟩).2)
  let i := Set.inclusion hR
  let K₁ : Set (continuation d₁.domain d₁.bottom) := Subtype.val ⁻¹' d₁.compactSet
  let K₂ : Set (continuation d₂.domain d₂.bottom) := Subtype.val ⁻¹' d₂.compactSet
  have hi : Topology.IsOpenEmbedding i :=
    .inclusion hR ((isOpen_continuation d₁.domain d₁.bottom).preimage continuous_subtype_val)
  have hpre : i ⁻¹' K₂ = K₁ := by
    change Subtype.val ⁻¹' d₂.compactSet = Subtype.val ⁻¹' d₁.compactSet
    rw [hK]
  have himage : i '' K₁ = K₂ := by
    refine le_antisymm (by rw [← hpre]; exact image_preimage_subset i K₂) ?_
    intro z hz
    have hzK : z.val ∈ d₁.compactSet := hK.symm ▸ hz
    exact ⟨⟨z.val, cylinder_subset_continuation d₁.toReferenceCylinder (d₁.subset hzK)⟩,
      hzK, Subtype.ext rfl⟩
  have hnull : (μ.comap i) K₁ᶜ = 0 := by
    rw [hi.measurableEmbedding.comap_apply, ← hpre, ← preimage_compl]
    exact measure_mono_null (image_preimage_subset i K₂ᶜ)
      (measure_mono_null (compl_subset_compl.mpr hs) μ.measure_compl_support)
  have hclosed : IsClosed K₁ := d₁.isCompact.isClosed.preimage continuous_subtype_val
  have hadm : μ.comap i ∈ admissibleSources p A d₁ :=
    ⟨Measure.support_subset_of_isClosed hclosed (mem_ae_iff.mpr hnull), v,
      fun z hz => ⟨(hvbound z hz).1, (hvbound z hz).2.2⟩, hv, hvzero⟩
  have hcompactMass : (μ.comap i) K₁ = μ K₂ := by
    rw [hi.measurableEmbedding.comap_apply, himage]
  apply (ENNReal.ofReal_le_ofReal_iff hc₁.1.1).mp
  rw [hc₁.2.1, hmass, ← hcompactMass]
  exact le_sSup ⟨_, hadm, rfl⟩

set_option linter.unusedVariables false in
/-- Intrinsic normalization scales the selected mass in `eq:coefficient-scaling` (forthcoming
revision of arXiv:2610.26466). -/
theorem coefficientCapacityTransport (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (d : CapacityDatum n) (z₀ : Space n × ℝ) (r q : ℝ) (hr : 0 < r) (hq : 0 < q) :
    let s := q ^ (2 - p.val) * r ^ p.val
    let Φ := affineSpaceTime z₀.1 z₀.2 r s
    let B := rescaledOperator p A z₀ r q hr hq
    let hs : 0 < s := (by exact mul_pos (Real.rpow_pos_of_pos hq _) (Real.rpow_pos_of_pos hr _))
    let e := d.affinePreimage z₀ hr hq hs
    letI : IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) B :=
      (isWienerStructure_rescaledOperator p ν Λ (wienerMonotonicityConstant p ν₁) A z₀ r q hr hq)
    Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d =
      q * r ^ n * Coefficient.parabolicCapacity hn p hp ν Λ ν₁ B e := by
  intro s Φ B hs e
  let : IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) B :=
    isWienerStructure_rescaledOperator p ν Λ (wienerMonotonicityConstant p ν₁) A z₀ r q hr hq
  let R := continuation d.domain d.bottom
  let Rhat := continuation e.domain e.bottom
  obtain ⟨hR, _, _, hsource, _, _⟩ :=
    coefficientScalingReferenceTransport hn p hp ν Λ ν₁ A z₀ r q hr hq d
  let F : Rhat ≃ᵐ R := ((affineSpaceTimeHomeomorph z₀.1 z₀.2 hr hs).sets hR).toMeasurableEquiv
  have hk : 0 < q * r ^ n := mul_pos hq (pow_pos hr n)
  let k := ENNReal.ofReal (q * r ^ n)
  let K : Set R := Subtype.val ⁻¹' d.compactSet
  let Khat : Set Rhat := Subtype.val ⁻¹' e.compactSet
  let push (μ : Measure Rhat) : Measure R := k • Measure.map F μ
  have hmass (μ : Measure Rhat) : push μ K = k * μ Khat := by
    change (k • Measure.map F μ) K = k * μ Khat
    rw [Measure.smul_apply, smul_eq_mul, F.measurableEmbedding.map_apply]
    rfl
  have hsurj : Function.Surjective push := by
    intro η
    refine ⟨k⁻¹ • Measure.map F.symm η, ?_⟩
    change k • Measure.map F (k⁻¹ • Measure.map F.symm η) = η
    rw [Measure.map_smul, F.map_map_symm, smul_smul,
      ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hk).ne' ENNReal.ofReal_ne_top, one_smul]
    exact F.measurable.aemeasurable
  have hM : admissibleCapacityMasses p A d =
      (fun m => k * m) '' admissibleCapacityMasses p B e := by
    ext x
    constructor
    · rintro ⟨η, hη, rfl⟩
      obtain ⟨μ, rfl⟩ := hsurj η
      exact ⟨μ Khat, ⟨μ, (hsource μ).mpr hη, rfl⟩, (hmass μ).symm⟩
    · rintro ⟨m, ⟨μ, hμ, rfl⟩, rfl⟩
      exact ⟨push μ, (hsource μ).mp hμ, (hmass μ).symm⟩
  have hc := (parabolicCapacity_characterization hn p hp ν Λ ν₁ A d _).mpr rfl
  have hchat := (parabolicCapacity_characterization hn p hp ν Λ ν₁ B e _).mpr rfl
  apply (ENNReal.ofReal_eq_ofReal_iff hc.1.1 (mul_nonneg hk.le hchat.1.1)).mp
  rw [ENNReal.ofReal_mul hk.le, hc.2.1, hchat.2.1, hM, sSup_image, ENNReal.mul_sSup]

/-- A successful degenerate trial gives the pointwise lower bound in `eq:receiver`. -/
theorem receivesAtIntrinsicTrial (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (hplus : 2 < p.val) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A]
    (w : IntrinsicConstants) (hrec : ReceptionAt p A w) (Θ : Set (Space n × ℝ))
    (hΘ : IsOpen Θ) (a : ℝ) (ha : 0 < a) (j : {j : ℕ // 0 < j}) (q : ℝ)
    (hq : 0 < q) (hqa : q ≤ a) :
    let r := intrinsicRadius p j.val q hq
    let s := intrinsicTime j.val
    let d := CapacityDatum.ofBall (intrinsicCapacityData p Θ hΘ w.L w.four_lt_L a ha j q hq hqa)
    w.Cstar * q * r ^ n < Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d →
      ∀ z ∈ euclideanBall (w.L * r) ×ˢ Icc (-s) (s / 2),
        ∃ hz : z ∈ cylinder d.toReferenceCylinder,
          q ≤ Coefficient.compactPotential hn p hp ν Λ ν₁ A d
            (d.toReferenceCylinder.rayInclusion ⟨z, hz⟩) := by
  intro r s d hthreshold
  have hc := (parabolicCapacity_characterization hn p hp ν Λ ν₁ A d _).mpr rfl
  have htrial : q ∈ Internal.intrinsicTrialSet p A w Θ hΘ a ha j.val :=
    ⟨j.property, hq, hqa, _, hc.1, hthreshold⟩
  have hreceive : Internal.ReceivesOn p A w q r s d :=
    Internal.received_intrinsic_trial p A w hrec Θ hΘ a ha j.val q hq htrial
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  obtain ⟨hz, hqz⟩ := hreceive.1 hplus x hx t ht
  let ζ := d.toReferenceCylinder.rayInclusion ⟨(x, t), hz⟩
  have hv := ((compactPotential_characterization hn p hp ν Λ ν₁ A d _).mpr rfl ζ).1
  change (q : EReal) ≤ Internal.continuationReduction p A d ζ at hqz
  exact ⟨hz, EReal.coe_le_coe_iff.mp (hv ▸ hqz)⟩

/-- Decreasing compact sets eventually lie in every open neighborhood of their intersection. -/
private theorem eventually_compacts_subset (K : ℕ → Set (Space n × ℝ))
    (hcompact : ∀ i, IsCompact (K i)) (hdec : Antitone K) {V : Set (Space n × ℝ)}
    (hV : IsOpen V) (hKV : (⋂ i, K i) ⊆ V) :
    ∀ᶠ i in atTop, K i ⊆ V := by
  by_contra h
  have hn (i : ℕ) : (K i \ V).Nonempty := by
    by_contra hi
    have hsub : K i ⊆ V := fun z hz => by
      by_contra hzV
      exact hi ⟨z, hz, hzV⟩
    exact h (eventually_atTop.mpr ⟨i, fun j hij => (hdec hij).trans hsub⟩)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => K i \ V) (fun i => sdiff_subset_sdiff_left (hdec (Nat.le_succ i)))
    hn ((hcompact 0).diff hV) (fun i => (hcompact i).isClosed.sdiff hV)
  exact (mem_iInter.mp hz 0).2 (hKV (mem_iInter.mpr fun i => (mem_iInter.mp hz i).1))

/-- The selected capacity is continuous along decreasing compact obstacles
at a fixed reference cylinder and height. -/
theorem decreasingCompactCapacity (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : ℕ → CapacityDatum n)
    (e : CapacityDatum n)
    (href : ∀ i, (d i).toReferenceCylinder = e.toReferenceCylinder ∧ (d i).height = e.height)
    (hdec : Antitone (fun i => (d i).compactSet)) (hK : e.compactSet = ⋂ i, (d i).compactSet) :
    Antitone (fun i => Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A (d i)) ∧
      Tendsto (fun i => Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A (d i)) atTop
        (𝓝 (Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A e)) := by
  classical
  refine ⟨fun i j hij => capacityMonoSet hn p hp ν Λ ν₁ A (d j) (d i)
    ((href j).1.trans (href i).1.symm) ((href j).2.trans (href i).2.symm) (hdec hij), ?_⟩
  let K (i : ℕ) := (d i).compactSet
  let D (i : ℕ) : CapacityDatum n := { e with
    compactSet := K i
    isCompact := (d i).isCompact
    subset := by simpa only [(href i).1] using (d i).subset }
  have hD (i : ℕ) : d i = D i := by
    have hsame (a b : CapacityDatum n)
        (hQ : a.toReferenceCylinder = b.toReferenceCylinder) (ha : a.height = b.height)
        (hS : a.compactSet = b.compactSet) : a = b := by
      cases a
      cases b
      cases hQ
      cases ha
      cases hS
      rfl
    exact hsame (d i) (D i) (href i).1 (href i).2 rfl
  simp only [hD]
  let U := continuation e.domain e.bottom
  have hU : IsOpen U := isOpen_continuation _ _
  have hKe (i : ℕ) : e.compactSet ⊆ K i := hK ▸ iInter_subset K i
  have hc := (parabolicCapacity_characterization hn p hp ν Λ ν₁ A e _).mpr rfl
  have hci (i : ℕ) := (parabolicCapacity_characterization hn p hp ν Λ ν₁ A (D i) _).mpr rfl
  obtain ⟨μ, u, hu, hμ, _, hs, hmass⟩ := hc.2.2
  choose μi ui hui hμi _ hsi hmassi using fun i => (hci i).2.2
  obtain ⟨ψ, N, hfamily, hsmooth, _⟩ := Internal.generalOuterObstacles e
  have hcont (l : ℕ) : Continuous (ψ l).function := (hsmooth l).1.continuous
  let P (l : ℕ) : Internal.CapacityObstacleApproximation p A e.toReferenceCylinder (ψ l) e.height :=
    Classical.choice (Internal.exists_capacityObstacleApproximation hn p hp ν Λ ν₁ A
      e.toReferenceCylinder e.height e.height_pos (ψ l) (hcont l)
      (fun z => ((hfamily.2.2.1 l).2.2.2.2 z).1)
      ((hfamily.2.2.1 l).2.2.2.1.trans (hfamily.2.2.1 l).2.2.1))
  obtain ⟨w, _, hw, _, hwlim, _⟩ := Internal.outerObstacleConvergence hn p hp ν Λ ν₁ A
    e ψ N hfamily hcont (fun l => (P l).potential) (fun l => (P l).source)
    (fun l => ⟨(P l).identifies, (P l).riesz⟩)
  have hheight : (0 : (Space n × ℝ) → ℝ) ≤ fun _ => e.height :=
    fun _ => e.height_pos.le
  have hmono (z : U) : Antitone (fun i => ui i z.val) := by
    intro i j hij
    apply EReal.coe_le_coe_iff.mp
    rw [(hui j z).1, (hui i z).1]
    exact (reductionMonoObstacle (fun y _ => by
      exact indicator_le_indicator_of_subset (hdec hij) hheight y) z).2
  have hbelow (i : ℕ) (z : U) : u z.val ≤ ui i z.val := by
    apply EReal.coe_le_coe_iff.mp
    rw [(hu z).1, (hui i z).1]
    exact (reductionMonoObstacle (fun y _ => by
      exact indicator_le_indicator_of_subset (hKe i) hheight y) z).2
  have habove (l : ℕ) : ∃ i, ∀ z : U, ui i z.val ≤ (P l).potential z.val := by
    obtain ⟨i, hi⟩ := eventually_atTop.mp
      (eventually_compacts_subset K (fun j => (d j).isCompact) hdec isOpen_interior
        (hK ▸ (hsmooth l).2))
    refine ⟨i, fun z => EReal.coe_le_coe_iff.mp ?_⟩
    rw [(hui i z).1, (P l).identifies z]
    apply (reductionMonoObstacle (fun y _ => ?_) z).2
    change (K i).indicator (fun _ => e.height) y ≤ (ψ l).function y
    by_cases hy : y ∈ K i
    · exact (indicator_of_mem hy _).trans_le (interior_subset (hi i le_rfl hy)).ge
    · exact (indicator_of_notMem hy _).trans_le ((ψ l).nonneg y)
  have hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun i => ui i z) atTop (𝓝 (u z)) := by
    filter_upwards [ae_restrict_mem hU.measurableSet, hwlim] with z hz hwl
    let x : U := ⟨z, hz⟩
    have hbdd : BddBelow (range fun i => ui i z) := ⟨u z, by
      rintro _ ⟨i, rfl⟩
      exact hbelow i x⟩
    have hwi : w z = u z := EReal.coe_injective ((hw x).trans (hu x).1.symm)
    have hInf : (⨅ i, ui i z) = u z := by
      refine le_antisymm (ge_of_tendsto (hwi ▸ hwl) (Eventually.of_forall fun l => ?_))
        (le_ciInf fun i => hbelow i x)
      obtain ⟨i, hi⟩ := habove l
      exact (ciInf_le hbdd i).trans (hi x)
    exact hInf ▸ tendsto_atTop_ciInf (hmono x) hbdd
  obtain ⟨G, hG⟩ := hμ
  choose Gi hGi using hμi
  obtain ⟨H, hH, htests⟩ := Internal.boundedRieszPairingLimitAE hn p (ν := ν) (Λ := Λ) A
    hU e.height ui Gi μi hGi (fun i z hz => (hui i ⟨z, hz⟩).2) u hlim
  obtain ⟨m, hm, _⟩ := existsUnique_rieszMeasureWith hH
  have hm_eq : m = μ := hm.measure_eq hG
  have htest (φ : Analysis.smoothTestSubmodule U) :
      Tendsto (fun i => ∫ z : U, φ.val z.val ∂μi i) atTop (𝓝 (∫ z : U, φ.val z.val ∂μ)) := by
    rw [← hm_eq, ← hm.2.2.2 φ]
    exact (htests φ).congr (fun i => (hGi i).2.2.2 φ)
  have hmasslim := Internal.capacity_mass_convergence hU (d 0).isCompact
    ((D 0).subset.trans (cylinder_subset_continuation e.toReferenceCylinder))
    hG.2.1 (fun i => (hGi i).2.1)
    (fun z hz => hKe 0 (hs hz)) (fun i z hz => hdec (Nat.zero_le i) (hsi i hz)) htest
  have hmassU : ENNReal.ofReal (Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A e) = μ univ :=
    hmass.trans (Internal.capacity_mass_eq_univ μ hs)
  have hmassiU (i : ℕ) :
      ENNReal.ofReal (Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A (D i)) = μi i univ :=
    (hmassi i).trans (Internal.capacity_mass_eq_univ (μi i) (hsi i))
  have hfinite : μ univ ≠ ⊤ := hmassU ▸ ENNReal.ofReal_ne_top
  simpa only [Function.comp_def, ← hmassU, ← hmassiU, ENNReal.toReal_ofReal hc.1.1,
    fun i => ENNReal.toReal_ofReal (hci i).1.1] using (ENNReal.tendsto_toReal hfinite).comp hmasslim

end PParabolic.Coefficient.Internal
