/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Resolutivity.Corrections
public import PParabolic.Coefficient.Foundations.FieldExtension
public import PParabolic.Perron.Coefficient.Vocabulary
import PParabolic.Analysis.Geometry.NestedSpaceTimeBoxes
import PParabolic.Regularity.Continuity.Argument.CompactExhaustion

/-! The reference cylinder, coefficient field, and interior geometry in
`thm:coefficient-resolutivity` (forthcoming revision of arXiv:2610.26466). -/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory

namespace PParabolic.Coefficient.Internal

/-- Enclose the domain in the physical reference cylinder of
`thm:coefficient-resolutivity` (forthcoming revision of arXiv:2610.26466). -/
theorem exists_resolutivity_reference_cylinder {n : ℕ} (Θ : PerronDomain n) :
    ∃ b : ℝ, ∃ r T : ℝ, 0 < r ∧ 0 < T ∧ IsCompact (closure Θ.carrier) ∧
      closure Θ.carrier ⊆ spaceTimeCylinder (euclideanBall r) b (b + T) := by
  have hK : IsCompact (closure Θ.carrier) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, Θ.isBounded.closure⟩
  obtain ⟨r, b, c, hr, hbounds⟩ :=
    Analysis.Comparison.exists_spatial_and_time_bounds_of_isCompact _ hK (0, 0)
  have hbc := hbounds (0, 0) (Or.inr (mem_singleton _))
  refine ⟨b, r, c - b, hr, sub_pos.mpr (hbc.2.1.trans hbc.2.2), hK, ?_⟩
  rw [add_sub_cancel]
  exact fun z hz => hbounds z (Or.inl hz)

/-- In dimension at least one, a local resolutivity field on a nonempty open set U has an
ambient extension with Borel fixed-gradient sections, agreeing with the field on one
full-measure subset of U for all gradients and satisfying the same structural bounds, using the
Λ-weighted power flux off U. -/
theorem exists_powerFluxExtension_resolutivity {n : ℕ} (hn : 1 ≤ n) (p : Exponent)
    (ν Λ : ℝ) (U : Set (Space n × ℝ)) (hU : IsOpen U) (hne : U.Nonempty)
    (A : StructureOperator n) (hA : IsLocalResolutivityStructure p ν Λ U A) :
    ∃ B : StructureOperator n, (∀ ξ, Measurable (fun z => B z ξ)) ∧ FieldsAgree U A B ∧
      IsResolutivityStructure p ν Λ (powerFluxExtension p Λ U B) ∧
      FieldsAgree U A (powerFluxExtension p Λ U B) := by
  classical
  have hμ : (volume.restrict U) ≠ 0 := by
    intro hz
    have hu := hU.measure_pos (volume : Measure (Space n × ℝ)) hne
    rw [← Measure.restrict_apply_univ, hz] at hu
    simp at hu
  let : NeBot (ae (volume.restrict U)) := ae_neBot.2 hμ
  obtain ⟨z, hcoercive, hgrowth⟩ := (hA.coercive.and hA.growth).exists
  let ξ : HilbertVec n := EuclideanSpace.single ⟨0, hn⟩ 1
  have hξ : ‖ξ‖ = 1 := by simp [ξ, EuclideanSpace.single, PiLp.norm_single]
  have hνΛ : ν ≤ Λ := by
    simpa only [hξ, Real.one_rpow, mul_one] using
      (hcoercive ξ).trans ((real_inner_le_norm (A z ξ) ξ).trans
        (mul_le_mul_of_nonneg_right (hgrowth ξ) (norm_nonneg ξ)))
  obtain ⟨B, hBm, hAB⟩ := exists_borelRepresentative U A hA.measurable hA.continuous
  let P : StructureOperator n := Elliptic.Internal.weightedPLaplace p (fun _ => Λ)
  let hP : IsResolutivityStructure p ν Λ P :=
    Elliptic.Internal.isResolutivityStructure_weightedPLaplace measurable_const hA.ν_pos
      (fun _ => hνΛ) (fun _ => le_rfl)
  let E := powerFluxExtension p Λ U B
  have hE (property : (HilbertVec n → HilbertVec n) → Prop)
      (hinside : ∀ᵐ z ∂volume.restrict U, property (A z))
      (houtside : ∀ᵐ z ∂volume, property (P z)) :
      ∀ᵐ z ∂volume, property (E z) := by
    filter_upwards [(ae_restrict_iff' hU.measurableSet).1 (hinside.and hAB), houtside]
      with z hz hPz
    by_cases hzU : z ∈ U
    · have heq : A z = B z := funext (hz hzU).2
      have hEz : E z = B z := by
        funext ξ
        simp [E, powerFluxExtension, hzU]
      rw [hEz, ← heq]
      exact (hz hzU).1
    · have hEz : E z = P z := by
        funext ξ
        simp [E, powerFluxExtension, hzU, P, Elliptic.Internal.weightedPLaplace]
      rwa [hEz]
  refine ⟨B, hBm, hAB, ?_, ?_⟩
  · refine {
      ν_pos := hA.ν_pos
      Λ_pos := hA.Λ_pos
      measurable := fun ξ => by
        have hm : Measurable (U.piecewise (fun z => B z ξ) (fun _ => Λ • Equation.pFlux p ξ)) :=
          (hBm ξ).piecewise hU.measurableSet measurable_const
        convert hm using 1
        funext z
        by_cases hz : z ∈ U <;> simp [powerFluxExtension, Set.piecewise, hz]
      continuous := hE Continuous hA.continuous hP.continuous
      coercive := hE (fun F => ∀ ξ, ν * ‖ξ‖ ^ p.val ≤ inner ℝ (F ξ) ξ)
        hA.coercive hP.coercive
      growth := hE (fun F => ∀ ξ, ‖F ξ‖ ≤ Λ * ‖ξ‖ ^ (p.val - 1)) hA.growth hP.growth
      strictMono := hE (fun F => ∀ ξ η, ξ ≠ η → 0 < inner ℝ (F ξ - F η) (ξ - η))
        hA.strictMono hP.strictMono
      odd := hE (fun F => ∀ ξ, F (-ξ) = -F ξ) hA.odd hP.odd
      uniformContinuous := ?_ }
    intro ε hε
    obtain ⟨C, hC⟩ := hA.uniformContinuous ε hε
    obtain ⟨D, hD⟩ := hP.uniformContinuous ε hε
    let property (F : HilbertVec n → HilbertVec n) : Prop :=
      ∀ ξ η, ‖F ξ - F η‖ ≤ ε * (‖ξ‖ + ‖η‖) ^ (p.val - 1) +
        max C D * ‖ξ - η‖ ^ (p.val - 1)
    refine ⟨max C D, hE property ?_ ?_⟩
    · exact hC.mono fun z hz ξ η => (hz ξ η).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_max_left C D)
          (Real.rpow_nonneg (norm_nonneg _) _)))
    · exact hD.mono fun z hz ξ η => (hz ξ η).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (le_max_right C D)
          (Real.rpow_nonneg (norm_nonneg _) _)))
  · filter_upwards [hAB, ae_restrict_mem hU.measurableSet] with z hz hzU ξ
    simpa only [powerFluxExtension, if_pos hzU] using hz ξ

open Analysis.Comparison (comparisonBox spatialBox comparisonBox_eq_prod_Ioo)
open Equation.Internal.Comparison (comparisonBox_closure spatialBox_isOpen)

/-- Sort the distinct box endpoints together with the reference endpoints in the interior exhaustion
of `thm:coefficient-resolutivity` (forthcoming revision of arXiv:2610.26466). -/
private theorem exists_partition_of_boxes {n N : ℕ} {b c : ℝ} (hbc : b < c)
    (lo hi : Fin N → Space n) (bottom top : Fin N → ℝ)
    (hspatial : ∀ j i, lo j i < hi j i) (htime : ∀ j, bottom j < top j)
    (hlower : ∀ j, b ≤ bottom j) (hupper : ∀ j, top j ≤ c) :
    ∃ O : CorrectionPartition b c n,
      O.carrier = ⋃ j, comparisonBox (lo j) (hi j) (bottom j) (top j) := by
  classical
  let S : Finset ℝ := insert b (insert c
    ((Finset.univ.image bottom) ∪ (Finset.univ.image top)))
  have hb : b ∈ S := by simp [S]
  have hc : c ∈ S := by simp [S]
  have hcard : S.card = (S.card - 1) + 1 := by
    have := Finset.card_pos.mpr ⟨b, hb⟩
    omega
  let time := S.orderEmbOfFin hcard
  have hrange : range time = (S : Set ℝ) := S.range_orderEmbOfFin hcard
  have hbounds : ∀ x ∈ S, b ≤ x ∧ x ≤ c := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    rcases hx with rfl | rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨le_rfl, hbc.le⟩
    · exact ⟨hbc.le, le_rfl⟩
    · exact ⟨hlower j, (htime j).le.trans (hupper j)⟩
    · exact ⟨(hlower j).trans (htime j).le, hupper j⟩
  refine ⟨{
    boxCount := N
    lo := lo
    hi := hi
    bottom := bottom
    top := top
    spatialStrict := hspatial
    temporalStrict := htime
    slabCount := S.card - 1
    time := time
    timeStrict := time.strictMono
    bottom_eq := ?_
    top_eq := ?_
    bottom_mem := ?_
    top_mem := ?_ }, rfl⟩
  · have hb' : b ∈ range time := hrange.symm ▸ hb
    obtain ⟨j, hj⟩ := hb'
    exact le_antisymm (hj ▸ time.monotone j.zero_le)
      (hbounds _ (S.orderEmbOfFin_mem hcard 0)).1
  · have hc' : c ∈ range time := hrange.symm ▸ hc
    obtain ⟨j, hj⟩ := hc'
    exact le_antisymm (hbounds _ (S.orderEmbOfFin_mem hcard (Fin.last _))).2
      (hj ▸ time.monotone j.le_last)
  · intro j
    rw [hrange]
    simp [S]
  · intro j
    rw [hrange]
    simp [S]

/-- On an open slab in `thm:coefficient-resolutivity` (forthcoming revision of arXiv:2610.26466),
any box meeting the slab covers its whole time interval. -/
private theorem correction_partition_slab {n : ℕ} {b c : ℝ}
    (O : CorrectionPartition b c n) (i : Fin O.slabCount) :
    O.carrier ∩ (univ ×ˢ Ioo (O.time i.castSucc) (O.time i.succ)) =
      spaceTimeCylinder (O.sectionAt i) (O.time i.castSucc) (O.time i.succ) := by
  ext z
  constructor
  · intro hz
    obtain ⟨j, hzbox⟩ := mem_iUnion.mp hz.1
    have hzslab : z.2 ∈ Ioo (O.time i.castSucc) (O.time i.succ) := hz.2.2
    have hlower : O.bottom j ≤ O.time i.castSucc := by
      obtain ⟨k, hk⟩ := O.bottom_mem j
      rcases Fin.succ_le_or_le_castSucc k i with h | h
      · exact False.elim ((hzbox.2.1.trans hzslab.2).not_ge (hk ▸ O.timeStrict.monotone h))
      · exact hk ▸ O.timeStrict.monotone h
    have hupper : O.time i.succ ≤ O.top j := by
      obtain ⟨k, hk⟩ := O.top_mem j
      rcases Fin.succ_le_or_le_castSucc k i with h | h
      · exact hk ▸ O.timeStrict.monotone h
      · exact False.elim ((hzslab.1.trans hzbox.2.2).not_ge (hk ▸ O.timeStrict.monotone h))
    exact ⟨mem_iUnion.mpr ⟨⟨j, hlower, hupper⟩, hzbox.1⟩, hzslab⟩
  · intro hz
    obtain ⟨⟨j, hlower, hupper⟩, hx⟩ := mem_iUnion.mp hz.1
    exact ⟨mem_iUnion.mpr ⟨j, hx, hlower.trans_lt hz.2.1, hz.2.2.trans_le hupper⟩,
      mem_univ _, hz.2⟩

/-- Cover a compact subset by an interior finite union of boxes, as in the
exhaustion in `thm:coefficient-resolutivity` (forthcoming revision of arXiv:2610.26466). -/
private theorem exists_correction_partition_cover {n : ℕ} {b c : ℝ} (hbc : b < c)
    (D : Set (Space n)) (U : Set (Space n × ℝ)) (hU : IsOpen U)
    (hUQ : U ⊆ spaceTimeCylinder D b c) (K : Set (Space n × ℝ))
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ O : CorrectionPartition b c n, (IsCompact (closure O.carrier) ∧ closure O.carrier ⊆ U) ∧
      K ⊆ O.carrier := by
  classical
  choose lo hi bottom top hspatial htime hmem hwithin hcompact using
    fun z : U => Analysis.Internal.Comparison.exists_comparisonBox_cover U hU z z.property
  let box (z : U) := comparisonBox (lo z) (hi z) (bottom z) (top z)
  have hopen (z : U) : IsOpen (box z) := by
    change IsOpen (comparisonBox (lo z) (hi z) (bottom z) (top z))
    rw [comparisonBox_eq_prod_Ioo]
    exact (spatialBox_isOpen _ _).prod isOpen_Ioo
  have hcover : K ⊆ ⋃ z, box z :=
    fun z hz => mem_iUnion.mpr ⟨⟨z, hKU hz⟩, hmem _⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover box hopen hcover
  let e (j : Fin (Fintype.card s)) : U := ((Fintype.equivFin s).symm j).val
  have htimeBounds (z : U) : b ≤ bottom z ∧ top z ≤ c := by
    let x : Space n := fun i => (lo z i + hi z i) / 2
    have hx : x ∈ spatialBox (lo z) (hi z) := by
      intro i
      have h := hspatial z i
      change lo z i < (lo z i + hi z i) / 2 ∧ (lo z i + hi z i) / 2 < hi z i
      constructor <;> linarith
    have hend : closure (box z) = closure (spatialBox (lo z) (hi z)) ×ˢ Icc (bottom z) (top z) :=
      comparisonBox_closure _ _ (htime z)
    have hsub : closure (box z) ⊆ spaceTimeCylinder D b c := (hwithin z).trans hUQ
    have hb := hsub (show (x, bottom z) ∈ closure (box z) from
      hend ▸ ⟨subset_closure hx, le_rfl, (htime z).le⟩)
    have hc := hsub (show (x, top z) ∈ closure (box z) from
      hend ▸ ⟨subset_closure hx, (htime z).le, le_rfl⟩)
    exact ⟨hb.2.1.le, hc.2.2.le⟩
  obtain ⟨O, hO⟩ := exists_partition_of_boxes hbc (lo ∘ e) (hi ∘ e) (bottom ∘ e)
    (top ∘ e) (fun j => hspatial (e j)) (fun j => htime (e j))
    (fun j => (htimeBounds (e j)).1) (fun j => (htimeBounds (e j)).2)
  have hcarrier : O.carrier = ⋃ j, box (e j) := hO
  refine ⟨O, ?_, ?_⟩
  · rw [hcarrier, closure_iUnion_of_finite]
    exact ⟨isCompact_iUnion fun j => hcompact (e j), iUnion_subset fun j => hwithin (e j)⟩
  · rw [hcarrier]
    intro z hz
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion.mpr ⟨Fintype.equivFin s ⟨y, hy⟩, by simpa [e] using hzy⟩

/-- Exhaust the domain in `thm:coefficient-resolutivity` (forthcoming revision of arXiv:2610.26466)
by nested finite unions of interior boxes with a partition at every time endpoint. -/
theorem exists_correction_partition_exhaustion {n : ℕ} (D₀ : Set (Space n)) (b T : ℝ)
    (hD₀ : ∃ r : ℝ, 0 < r ∧ D₀ = euclideanBall r) (hT : 0 < T) (Θ : PerronDomain n)
    (hΘ : closure Θ.carrier ⊆ (spaceTimeCylinder D₀ b (b + T))) :
    ∃ O : ℕ → CorrectionPartition b (b + T) n,
      (∀ j, IsCompact (closure (O j).carrier) ∧ closure (O j).carrier ⊆ Θ.carrier) ∧
      Monotone (fun j => (O j).carrier) ∧ (⋃ j, (O j).carrier) = Θ.carrier ∧
      (∀ j i, (O j).carrier ∩ (univ ×ˢ Ioo ((O j).time i.castSucc) ((O j).time i.succ)) =
        spaceTimeCylinder ((O j).sectionAt i) ((O j).time i.castSucc) ((O j).time i.succ)) ∧
      ∀ K : Set (Space n × ℝ), IsCompact K → K ⊆ Θ.carrier →
        ∃ N : ℕ, ∀ j ≥ N, K ⊆ (O j).carrier := by
  obtain ⟨r, _, rfl⟩ := hD₀
  obtain ⟨K, hK, hKΘ, _, hcofinal⟩ :=
    Regularity.Internal.Resolutivity.exists_compact_exhaustion Θ.carrier Θ.isOpen
  let Stage := {O : CorrectionPartition b (b + T) n //
    IsCompact (closure O.carrier) ∧ closure O.carrier ⊆ Θ.carrier}
  have hstage (j : ℕ) (E : Set (Space n × ℝ)) (hE : IsCompact E) (hEΘ : E ⊆ Θ.carrier) :
      ∃ S : Stage, K j ∪ E ⊆ S.val.carrier := by
    obtain ⟨O, hO, hcover⟩ := exists_correction_partition_cover
      (lt_add_of_pos_right _ hT) (euclideanBall r) Θ.carrier Θ.isOpen (subset_closure.trans hΘ)
      (K j ∪ E) ((hK j).union hE) (union_subset (hKΘ j) hEΘ)
    exact ⟨⟨O, hO⟩, hcover⟩
  let first := hstage 0 ∅ isCompact_empty (empty_subset _)
  let next (j : ℕ) (S : Stage) :=
    hstage (j + 1) (closure S.val.carrier) S.property.1 S.property.2
  let stages : ℕ → Stage :=
    Nat.rec (Classical.choose first) (fun j S => Classical.choose (next j S))
  let O (j : ℕ) := (stages j).val
  have hKcover (j : ℕ) : K j ⊆ (O j).carrier := by
    cases j with
    | zero => exact subset_union_left.trans (Classical.choose_spec first)
    | succ j => exact subset_union_left.trans (Classical.choose_spec (next j (stages j)))
  have hmono : Monotone (fun j => (O j).carrier) :=
    monotone_nat_of_le_succ (fun j => subset_closure.trans
      (subset_union_right.trans (Classical.choose_spec (next j (stages j)))))
  have hfinal (E : Set (Space n × ℝ)) (hE : IsCompact E) (hEΘ : E ⊆ Θ.carrier) :
      ∃ N : ℕ, ∀ j ≥ N, E ⊆ (O j).carrier := by
    obtain ⟨N, hN⟩ := hcofinal E hE hEΘ
    exact ⟨N, fun j hj => hN.trans (interior_subset.trans ((hKcover N).trans (hmono hj)))⟩
  refine ⟨O, (fun j => (stages j).property), hmono, ?_,
    (fun j => correction_partition_slab (O j)), hfinal⟩
  apply Subset.antisymm
  · exact iUnion_subset (fun j => subset_closure.trans (stages j).property.2)
  · intro z hz
    obtain ⟨N, hN⟩ := hfinal {z} isCompact_singleton (singleton_subset_iff.mpr hz)
    exact mem_iUnion.mpr ⟨N, hN N le_rfl (mem_singleton _)⟩

end PParabolic.Coefficient.Internal
