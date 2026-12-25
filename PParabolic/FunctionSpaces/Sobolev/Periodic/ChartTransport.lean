/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.PhysicalTorus
import Mathlib.Topology.Covering.AddCircle
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

@[expose] public section

open MeasureTheory Set Topology

namespace PParabolic.FunctionSpaces.Internal.Periodic

theorem isOpen_cube {n : ℕ} (ℓ : ℝ) (c : Space n) :
    IsOpen (cube ℓ c) := by
  rw [cube]
  have hset : {x : Space n | ∀ i, x i ∈ Ioo (c i - ℓ / 2) (c i + ℓ / 2)} =
      univ.pi (fun i => Ioo (c i - ℓ / 2) (c i + ℓ / 2)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
  rw [hset]
  exact isOpen_set_pi Set.finite_univ fun i _ =>
    (isOpen_Ioo : IsOpen (Ioo (c i - ℓ / 2) (c i + ℓ / 2)))

theorem quotient_openEmbedding_cube {n : ℕ} (ℓ : ℝ) [Fact (0 < ℓ)] (c : Space n) :
    Topology.IsOpenEmbedding (fun x : cube ℓ c => quotient ℓ x.1) := by
  let q : Space n → FlatTorus n ℓ := fun x i => (x i : AddCircle ℓ)
  have hq_cont : Continuous q := by
    exact continuous_pi fun i =>
      (AddCircle.isLocalHomeomorph_coe ℓ).continuous.comp (continuous_apply i)
  have hq_open : IsOpenMap q := by
    have hcoord (i : Fin n) : IsOpenMap (fun x : ℝ => (x : AddCircle ℓ)) :=
      (AddCircle.isLocalHomeomorph_coe ℓ).isOpenMap
    have hsurj : ∀ᶠ i : Fin n in Filter.cofinite,
        Function.Surjective (fun x : ℝ => (x : AddCircle ℓ)) :=
      Filter.Eventually.of_forall fun _ z =>
        ⟨(AddCircle.equivIoc ℓ (0 : ℝ) z).1, AddCircle.coe_equivIoc⟩
    change IsOpenMap (Pi.map (fun _ : Fin n => (fun x : ℝ => (x : AddCircle ℓ))))
    exact IsOpenMap.piMap hcoord hsurj
  have hinj : Function.Injective ((cube ℓ c).domRestrict q) := by
    intro x y h
    apply Subtype.ext
    funext i
    have hi := congrFun h i
    have hx : x.1 i ∈ Ioc (c i - ℓ / 2) (c i + ℓ / 2) :=
      ⟨(x.2 i).1, le_of_lt (x.2 i).2⟩
    have hy : y.1 i ∈ Ioc (c i - ℓ / 2) (c i + ℓ / 2) :=
      ⟨(y.2 i).1, le_of_lt (y.2 i).2⟩
    have hright : c i - ℓ / 2 + ℓ = c i + ℓ / 2 := by ring
    have hx' : x.1 i ∈ Ioc (c i - ℓ / 2) ((c i - ℓ / 2) + ℓ) := by
      rw [hright]
      exact hx
    have hy' : y.1 i ∈ Ioc (c i - ℓ / 2) ((c i - ℓ / 2) + ℓ) := by
      rw [hright]
      exact hy
    exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc
      (a := c i - ℓ / 2) (p := ℓ) hx' hy').mp hi
  have hopen : IsOpenMap ((cube ℓ c).domRestrict q) := hq_open.domRestrict (isOpen_cube ℓ c)
  change IsOpenEmbedding ((cube ℓ c).domRestrict q)
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap
    hq_cont.continuousOn.domRestrict hinj hopen

theorem measurePreserving_quotient_chart {n : ℕ} (ℓ : ℝ) [Fact (0 < ℓ)]
    (c : Space n) {U : Set (Space n)} (hU : MeasurableSet U) (hsub : U ⊆ cube ℓ c) :
    MeasurePreserving (quotient ℓ) (volume.restrict U)
      ((torusVolume n ℓ).restrict (quotient ℓ '' U)) := by
  have hchart : MeasurableEmbedding (fun x : cube ℓ c => quotient ℓ x.1) :=
    (quotient_openEmbedding_cube ℓ c).measurableEmbedding
  let V : Set (cube ℓ c) := (Subtype.val : cube ℓ c → Space n) ⁻¹' U
  have hV : MeasurableSet V := hU.preimage measurable_subtype_coe
  have himage_eq : (fun x : cube ℓ c => quotient ℓ x.1) '' V = quotient ℓ '' U := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hsub hx⟩, hx, rfl⟩
  have himage : MeasurableSet (quotient ℓ '' U) := by
    rw [← himage_eq]
    exact hchart.measurableSet_image.mpr hV
  have hset : cell ℓ c ∩ quotient ℓ ⁻¹' (quotient ℓ '' U) = U := by
    ext x
    constructor
    · rintro ⟨hx, ⟨y, hy, hxy⟩⟩
      have hxy' : quotient ℓ x = quotient ℓ y := hxy.symm
      have hcoord (i : Fin n) : x i = y i := by
        have hyIoc : y i ∈ Ioc (c i - ℓ / 2) (c i + ℓ / 2) :=
          ⟨(hsub hy i).1, le_of_lt (hsub hy i).2⟩
        have hright : c i - ℓ / 2 + ℓ = c i + ℓ / 2 := by ring
        have hx' : x i ∈ Ioc (c i - ℓ / 2) ((c i - ℓ / 2) + ℓ) := by
          rw [hright]
          exact hx i
        have hy' : y i ∈ Ioc (c i - ℓ / 2) ((c i - ℓ / 2) + ℓ) := by
          rw [hright]
          exact hyIoc
        exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc
          (a := c i - ℓ / 2) (p := ℓ) hx' hy').mp (congrFun hxy' i)
      have : x = y := funext hcoord
      simpa [this] using hy
    · intro hx
      refine ⟨?_, ⟨x, hx, rfl⟩⟩
      intro i
      exact ⟨(hsub hx i).1, le_of_lt (hsub hx i).2⟩
  have hpremeas : MeasurableSet (quotient ℓ ⁻¹' (quotient ℓ '' U)) :=
    himage.preimage (measurePreserving_quotient_cell ℓ c).measurable
  have hcell := measurePreserving_quotient_cell ℓ c
  have h := hcell.restrict_preimage himage
  rw [Measure.restrict_restrict hpremeas] at h
  rw [torusVolume]
  convert h using 1
  rw [inter_comm, hset]

theorem quasiMeasurePreserving_quotient {n : ℕ} (ℓ : ℝ) [Fact (0 < ℓ)] :
    Measure.QuasiMeasurePreserving (quotient (n := n) ℓ) volume (torusVolume n ℓ) := by
  let hq : Measurable (quotient (n := n) ℓ) :=
    (measurePreserving_quotient_cell ℓ (0 : Space n)).measurable
  refine ⟨hq.aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro A hA hA0
  have hℓ : 0 < ℓ := Fact.out
  have hcover (x : Space n) :
      ∃ c : Fin n → ℚ, x ∈ cube ℓ (fun i => (c i : ℝ)) := by
    have hrat (i : Fin n) :
        ∃ q : ℚ, x i - ℓ / 2 < (q : ℝ) ∧ (q : ℝ) < x i + ℓ / 2 := by
      apply exists_rat_btwn
      linarith [hℓ]
    choose c hc₁ hc₂ using hrat
    refine ⟨c, ?_⟩
    intro i
    constructor <;> dsimp
    · linarith [hc₂ i]
    · linarith [hc₁ i]
  have hdecomp : quotient ℓ ⁻¹' A =
      ⋃ c : Fin n → ℚ, quotient ℓ ⁻¹' A ∩ cube ℓ (fun i => (c i : ℝ)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := hcover x
      exact Set.mem_iUnion.mpr ⟨c, ⟨hx, hc⟩⟩
    · simp only [Set.mem_iUnion]
      rintro ⟨c, hx, _⟩
      exact hx
  have hlocal (c : Fin n → ℚ) :
      volume (quotient ℓ ⁻¹' A ∩ cube ℓ (fun i => (c i : ℝ))) = 0 := by
    let center : Space n := fun i => (c i : ℝ)
    let U : Set (Space n) := quotient ℓ ⁻¹' A ∩ cube ℓ center
    have hU : MeasurableSet U := hA.preimage hq |>.inter (isOpen_cube ℓ center).measurableSet
    have hsub : U ⊆ cube ℓ center := inter_subset_right
    have hMP := measurePreserving_quotient_chart ℓ center hU hsub
    have himage_sub : quotient ℓ '' U ⊆ A :=
      Set.image_subset_iff.mpr fun x hx => hx.1
    have hvol : volume U = torusVolume n ℓ (quotient ℓ '' U) := by
      have h := congrArg (fun μ : Measure (FlatTorus n ℓ) => μ univ) hMP.map_eq
      rw [Measure.map_apply hMP.measurable MeasurableSet.univ] at h
      simpa [Measure.restrict_apply, inter_comm] using h
    have himage0 : torusVolume n ℓ (quotient ℓ '' U) = 0 :=
      measure_mono_null himage_sub hA0
    change volume U = 0
    rw [hvol]
    exact himage0
  rw [Measure.map_apply hq hA, hdecomp]
  exact measure_iUnion_null hlocal

theorem memLp_quotient_restrict_of_isBounded {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {E : Type*} [NormedAddCommGroup E] {q : ENNReal} {f : FlatTorus n ℓ → E}
    (hf : MemLp f q (torusVolume n ℓ)) {U : Set (Space n)} (hU : Bornology.IsBounded U) :
    MemLp (f ∘ quotient ℓ) q (volume.restrict U) := by
  let K : Set (Space n) := closure U
  have hℓ : 0 < ℓ := Fact.out
  have hK : IsCompact K := hU.isCompact_closure
  have hcover : K ⊆ ⋃ c : Space n, cube ℓ c := by
    intro x hx
    rw [Set.mem_iUnion]
    refine ⟨x, ?_⟩
    intro i
    change x i ∈ Ioo (x i - ℓ / 2) (x i + ℓ / 2)
    constructor <;> linarith [hℓ]
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun c : Space n => cube ℓ c) (fun c => isOpen_cube ℓ c) hcover
  let V : t → Set (Space n) := fun j => K ∩ cube ℓ j.1
  have hVcover : K = ⋃ j : t, V j := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.mp (ht hx)
      exact Set.mem_iUnion.mpr ⟨⟨c, hct⟩, hx, hxc⟩
    · intro x hx
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
      exact hxj.1
  have hmeasure : volume.restrict K ≤ Measure.sum (fun j : t => volume.restrict (V j)) := by
    calc
      volume.restrict K ≤ volume.restrict (⋃ j : t, V j) :=
        Measure.restrict_mono_set volume (by rw [hVcover])
      _ ≤ Measure.sum (fun j : t => volume.restrict (V j)) := Measure.restrict_iUnion_le
  let hq : Measurable (quotient (n := n) ℓ) :=
    (measurePreserving_quotient_cell ℓ (0 : Space n)).measurable
  have hmap : Measure.map (quotient ℓ) (volume.restrict K) ≤
      (Fintype.card t : ENNReal) • torusVolume n ℓ := by
    have hmapK := Measure.map_mono hmeasure hq
    rw [Measure.map_sum hq.aemeasurable] at hmapK
    have hsum : Measure.sum (fun j : t => Measure.map (quotient ℓ) (volume.restrict (V j))) ≤
        (Fintype.card t : ENNReal) • torusVolume n ℓ := by
      apply Measure.le_iff.2
      intro A hA
      rw [Measure.sum_apply _ hA, Measure.smul_apply, tsum_fintype]
      calc
        ∑ j : t, Measure.map (quotient ℓ) (volume.restrict (V j)) A ≤
            ∑ j : t, torusVolume n ℓ A := by
              apply Finset.sum_le_sum
              intro j hj
              have hVj : MeasurableSet (V j) :=
                isClosed_closure.measurableSet.inter (isOpen_cube ℓ j.1).measurableSet
              have hchart := measurePreserving_quotient_chart ℓ j.1 hVj inter_subset_right
              rw [hchart.map_eq]
              exact Measure.restrict_apply_le _ _
        _ = (Fintype.card t : ENNReal) * torusVolume n ℓ A := by simp
    exact hmapK.trans hsum
  have hmapLp : MemLp f q (Measure.map (quotient ℓ) (volume.restrict K)) :=
    hf.of_measure_le_smul ENNReal.coe_ne_top hmap
  have hKLp : MemLp (f ∘ quotient ℓ) q (volume.restrict K) :=
    hmapLp.comp_of_map hq.aemeasurable
  exact hKLp.mono_measure (Measure.restrict_mono_set volume (subset_closure : U ⊆ K))

end PParabolic.FunctionSpaces.Internal.Periodic
