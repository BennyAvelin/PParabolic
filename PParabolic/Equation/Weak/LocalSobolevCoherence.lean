/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.Equation.Weak.AveragedResidual.FluxLimit
import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Equation.Weak.Basic.DownwardJump
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
public import PParabolic.Equation.Operator.Euler.FluxPairing
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Compactness.Lindelof

/-! Full local Sobolev profiles, nonnested overlap uniqueness, and a coherent
physical gradient on arbitrary open space-time sets. Precompact source cylinders
are constructed internally; compact test support supplies finite weak pairings. -/

public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.SobolevFoundations
open Wiener.LocalEnergy.Weak

/-- Literal local Bochner Sobolev membership for the original single measurable value. -/
@[expose] def _root_.PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ) : Prop :=
  AEStronglyMeasurable u ((volume : Measure (PParabolic.Space n × ℝ)).restrict Ω) ∧
    ∀ (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ), b < T →
      IsCompact (closure (PParabolic.spaceTimeCylinder D b T)) → closure (PParabolic.spaceTimeCylinder D b T) ⊆ Ω →
      ∃ z : ℝ → PParabolic.Sobolev p hD,
        MemLp z p.q (volume.restrict (Ioo b T)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo b T),
          ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t)

/-- The profile and raw physical gradient interpretations are equivalent from original data. -/
theorem _root_.PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (_hb : Bornology.IsBounded D)
    (b T : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
    (_hu : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) :
    (∃ z : ℝ → PParabolic.Sobolev p hD,
      MemLp z p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] fun x => u (x,t)) ↔
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G := by
  classical
  constructor
  · rintro ⟨z, hz, hzu⟩
    let μ : Measure (PParabolic.Space n) := volume.restrict D
    let ν : Measure ℝ := volume.restrict (Ioo b T)
    let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr _hb.measure_lt_top.ne
    let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    have hg : MemLp (fun t => (z t).val.snd) p.q ν :=
      ((WithLp.sndL p.q ℝ _ _).comp (PParabolic.FunctionSpaces.Internal.sobolevGraph p hD).subtypeL).comp_memLp' hz
    obtain ⟨e, _, he⟩ := PParabolic.FunctionSpaces.Internal.exists_productLp_equiv_iteratedLp_with_inverse
      (μ := μ) (ν := ν) (E := PParabolic.HilbertVec n) p
    let g : Lp (PParabolic.HilbertVec n) p.q (μ.prod ν) := e.symm (hg.toLp _)
    have hzg : ∀ᵐ t ∂ν,
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ] fun x => g (x,t) := by
      filter_upwards [he (hg.toLp _), hg.coeFn_toLp] with t ht hgt
      rw [hgt] at ht
      exact ht
    refine ⟨g, PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile hD _hb z hz _hu (Lp.aestronglyMeasurable g) ?_⟩
    filter_upwards [hzu, hzg] with t hut hgt
    exact ⟨hut, hgt⟩
  · rintro ⟨G, hG⟩
    obtain ⟨z, hz, hzs⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hG) hD _hb)
    refine ⟨z, hz, ?_⟩
    filter_upwards [hzs] with t ht
    exact ht.1



private theorem coherent_glue {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [Countable ι] (μ : Measure α)
    (C : ι → Set α) (hC : ∀ i, MeasurableSet (C i)) (f : ι → α → E)
    (hf : ∀ i, AEStronglyMeasurable (f i) (μ.restrict (C i)))
    (heq : ∀ i j, f i =ᵐ[μ.restrict (C i ∩ C j)] f j) :
    ∃ G : α → E, AEStronglyMeasurable G (μ.restrict (⋃ i, C i)) ∧
      ∀ i, G =ᵐ[μ.restrict (C i)] f i := by
  classical
  let G : α → E := fun y => if h : ∃ i, y ∈ C i then f h.choose y else 0
  have hG (j : ι) : G =ᵐ[μ.restrict (C j)] f j := by
    have hall : ∀ᵐ y ∂μ, ∀ i, y ∈ C j ∩ C i → f j y = f i y :=
      ae_all_iff.mpr (fun i => (ae_restrict_iff' ((hC j).inter (hC i))).mp (heq j i))
    apply (ae_restrict_iff' (hC j)).mpr
    filter_upwards [hall] with y hy hyj
    have hx : ∃ i, y ∈ C i := ⟨j, hyj⟩
    simp only [G, dif_pos hx]
    exact (hy hx.choose ⟨hyj, hx.choose_spec⟩).symm
  refine ⟨G, aestronglyMeasurable_iUnion_iff.mpr (fun i => (hf i).congr (hG i).symm), hG⟩

private theorem point_precompact_cylinder {n : ℕ} {Ω : Set (PParabolic.Space n × ℝ)}
    (hΩ : IsOpen Ω) {y : PParabolic.Space n × ℝ} (hy : y ∈ Ω) :
    ∃ (D : Set (PParabolic.Space n)) (b T : ℝ), IsOpen D ∧ b < T ∧
      IsCompact (closure (PParabolic.spaceTimeCylinder D b T)) ∧ closure (PParabolic.spaceTimeCylinder D b T) ⊆ Ω ∧
      y ∈ PParabolic.spaceTimeCylinder D b T := by
  obtain ⟨U, V, hU, hyU, hV, hyV, hUV⟩ := mem_nhds_prod_iff'.mp (hΩ.mem_nhds hy)
  obtain ⟨D, hD, hxD, hDU, hcD⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton : IsCompact ({y.1} : Set (PParabolic.Space n))) hU
    (singleton_subset_iff.mpr hyU)
  obtain ⟨a, c, ⟨hat, htc⟩, hacV⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds hyV)
  let b := (a + y.2) / 2
  let T := (y.2 + c) / 2
  have hb : b < y.2 := by dsimp [b]; linarith only [hat]
  have hT : y.2 < T := by dsimp [T]; linarith only [htc]
  have hclosed : closure (PParabolic.spaceTimeCylinder D b T) = closure D ×ˢ Icc b T := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo (hb.trans hT).ne]
  refine ⟨D, b, T, hD, hb.trans hT, ?_, ?_, ?_⟩
  · rw [hclosed]
    exact hcD.prod isCompact_Icc
  · rw [hclosed]
    intro z hz
    apply hUV
    refine ⟨hDU hz.1, hacV ?_⟩
    dsimp [b, T] at hz
    exact ⟨by linarith only [hat, hz.2.1], by linarith only [htc, hz.2.2]⟩
  · exact ⟨hxD (mem_singleton _), hb, hT⟩


private theorem cylinderMeasure_volume {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D b T) := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  rfl

private structure InteriorCylinder {n : ℕ} (Ω : Set (PParabolic.Space n × ℝ)) where
  D : Set (PParabolic.Space n)
  b : ℝ
  T : ℝ
  hD : IsOpen D
  hbT : b < T
  compact : IsCompact (closure (PParabolic.spaceTimeCylinder D b T))
  subset : closure (PParabolic.spaceTimeCylinder D b T) ⊆ Ω

private theorem InteriorCylinder.bounded {n : ℕ} {Ω : Set (PParabolic.Space n × ℝ)}
    (r : InteriorCylinder Ω) : Bornology.IsBounded r.D :=
  (r.compact.isBounded.subset subset_closure).fst_of_prod (nonempty_Ioo.mpr r.hbT)

private theorem eq_of_cover {α E ι : Type*} [MeasurableSpace α] [Countable ι]
    (μ : Measure α) {S : Set α} (C : ι → Set α) (hcover : S ⊆ ⋃ i, C i)
    {f g : α → E} (heq : ∀ i, f =ᵐ[μ.restrict (S ∩ C i)] g) :
    f =ᵐ[μ.restrict S] g := by
  have hu : f =ᵐ[μ.restrict (⋃ i, S ∩ C i)] g :=
    (ae_eq_restrict_iUnion_iff _ _ _).mpr heq
  apply hu.filter_mono (ae_mono (Measure.restrict_mono ?_ le_rfl))
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hy)
  exact mem_iUnion.mpr ⟨i, hy, hi⟩

private theorem overlap_memLp_sections {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {b T : ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hG : MemLp G p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => G (x,t)) p.q (volume.restrict D) := by
  have hq0 : p.q ≠ 0 := (ENNReal.ofReal_pos.mpr p.pos).ne'
  have hqt : p.q ≠ ∞ := ENNReal.ofReal_ne_top
  have henergy := hG.norm_rpow hq0 hqt
  have hint : Integrable (fun y => ‖G y‖ ^ p.q.toReal) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    memLp_one_iff_integrable.mp henergy
  filter_upwards [hG.aestronglyMeasurable.prodMk_right, hint.prod_left_ae]
    with t hsm ht
  have htmem : MemLp (fun x => ‖G (x,t)‖ ^ p.q.toReal) 1 (volume.restrict D) :=
    memLp_one_iff_integrable.mpr ht
  have htmem' : MemLp (fun x => ‖G (x,t)‖ ^ p.q.toReal) (p.q / p.q)
      (volume.restrict D) := by
    simpa only [ENNReal.div_self hq0 hqt] using htmem
  exact (memLp_norm_rpow_iff hsm hq0 hqt).mp htmem'

/-- Two independently selected local gradients agree on the actual nonnested overlap. -/
theorem _root_.PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique {n : ℕ} (p : PParabolic.Exponent)
    {D E : Set (PParabolic.Space n)} (_hD : IsOpen D) (_hE : IsOpen E)
    {b T a c : ℝ} (u : PParabolic.Space n × ℝ → ℝ)
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (_hG : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G) (_hH : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a c u H) :
    G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (D ∩ E) (max b a) (min T c)] H ∧
    ∀ φ : PParabolic.Space n × ℝ → ℝ,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (D ∩ E) (max b a) (min T c)]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ := by
  have hGD : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (D ∩ E) (max b a) (min T c) u G :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := _hG) inter_subset_left (fun _ ht =>
      ⟨(le_max_left b a).trans_lt ht.1, ht.2.trans_le (min_le_left T c)⟩))
  have hHE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (D ∩ E) (max b a) (min T c) u H :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := _hH) inter_subset_right (fun _ ht =>
      ⟨(le_max_right b a).trans_lt ht.1, ht.2.trans_le (min_le_right T c)⟩))
  have hsections : ∀ᵐ t ∂volume.restrict (Ioo (max b a) (min T c)),
      (fun x => G (x,t)) =ᵐ[volume.restrict (D ∩ E)] (fun x => H (x,t)) := by
    filter_upwards [Wiener.SobolevFoundations.overlap_memLp_sections p hGD.gradient_memLp,
      Wiener.SobolevFoundations.overlap_memLp_sections p hHE.gradient_memLp, hGD.weakGradient, hHE.weakGradient]
      with t hgt hht hwg hwh
    have hc := PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p (_hD.inter _hE)
      (fun i => hgt.eval_piLp i) (fun i => hht.eval_piLp i) hwg hwh
    filter_upwards [Filter.eventually_all.mpr hc] with x hx
    exact PiLp.ext hx
  let μ : Measure (PParabolic.Space n) := volume.restrict (D ∩ E)
  let ν : Measure ℝ := volume.restrict (Ioo (max b a) (min T c))
  have hg : AEStronglyMeasurable G (μ.prod ν) := hGD.gradient_memLp.aestronglyMeasurable
  have hh : AEStronglyMeasurable H (μ.prod ν) := hHE.gradient_memLp.aestronglyMeasurable
  have hmksections : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, hg.mk G (x,t) = hh.mk H (x,t) := by
    filter_upwards [hsections, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hg.ae_eq_mk,
      PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hh.ae_eq_mk] with t ht hgt hht
    filter_upwards [ht, hgt, hht] with x hx hgx hhx
    exact hgx.symm.trans (hx.trans hhx)
  have hmk : hg.mk G =ᵐ[μ.prod ν] hh.mk H := by
    have hm : MeasurableSet {y : PParabolic.Space n × ℝ | hg.mk G y = hh.mk H y} :=
      measurableSet_eq_fun hg.stronglyMeasurable_mk.measurable hh.stronglyMeasurable_mk.measurable
    exact (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hmksections)
  have heq : G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (D ∩ E) (max b a) (min T c)] H :=
    hg.ae_eq_mk.trans (hmk.trans hh.ae_eq_mk.symm)
  refine ⟨heq, ?_⟩
  intro φ
  filter_upwards [heq] with y hy
  simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]


private theorem coherent_local_energy {n : ℕ} (p : PParabolic.Exponent)
    {Ω : Set (PParabolic.Space n × ℝ)} (hΩ : IsOpen Ω) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω u) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      AEStronglyMeasurable G ((volume : Measure (PParabolic.Space n × ℝ)).restrict Ω) ∧
      ∀ r : InteriorCylinder Ω, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p r.D r.b r.T u G := by
  classical
  let C (r : InteriorCylinder Ω) := PParabolic.spaceTimeCylinder r.D r.b r.T
  have hCo (r : InteriorCylinder Ω) : IsOpen (C r) := r.hD.prod isOpen_Ioo
  have hCΩ (r : InteriorCylinder Ω) : C r ⊆ Ω := subset_closure.trans r.subset
  have hwhole : Ω ⊆ ⋃ r, C r := by
    intro y hy
    obtain ⟨D, b, T, hD, hbT, hc, hs, hym⟩ := point_precompact_cylinder hΩ hy
    exact mem_iUnion.mpr ⟨⟨D, b, T, hD, hbT, hc, hs⟩, hym⟩
  have hex (r : InteriorCylinder Ω) : ∃ G, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p r.D r.b r.T u G := by
    apply (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy p r.hD r.bounded r.b r.T u ?_).mp
    · exact hu.2 r.D r.hD r.b r.T r.hbT r.compact r.subset
    · rw [cylinderMeasure_volume]
      exact hu.1.mono_measure (Measure.restrict_mono (hCΩ r) le_rfl)
  choose f hf using hex
  obtain ⟨s, hs, hsub⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover
    C hCo hwhole
  let I := s
  let : Countable I := hs.to_subtype
  have hcover : Ω = ⋃ i : I, C i.val := by
    apply subset_antisymm
    · intro y hy
      obtain ⟨r, hr⟩ := mem_iUnion.mp (hsub hy)
      obtain ⟨hrs, hyr⟩ := mem_iUnion.mp hr
      exact mem_iUnion.mpr ⟨⟨r, hrs⟩, hyr⟩
    · exact iUnion_subset (fun i => hCΩ i.val)
  have hover (r q : InteriorCylinder Ω) :
      f r =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict (C r ∩ C q)] f q := by
    have h := (PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique p r.hD q.hD u (f r) (f q) (hf r) (hf q)).1
    rw [cylinderMeasure_volume] at h
    simpa only [C, PParabolic.spaceTimeCylinder, prod_inter_prod, Ioo_inter_Ioo] using h
  obtain ⟨G, hGm, hGs⟩ := coherent_glue (volume : Measure (PParabolic.Space n × ℝ))
    (fun i : I => C i.val) (fun i => (hCo i.val).measurableSet) (fun i => f i.val)
    (fun i => by change AEStronglyMeasurable _ (volume.restrict (PParabolic.spaceTimeCylinder _ _ _)); rw [← cylinderMeasure_volume]; exact (hf i.val).gradient_memLp.aestronglyMeasurable)
    (fun i j => hover i.val j.val)
  refine ⟨G, by rwa [← hcover] at hGm, ?_⟩
  intro r
  have hGeq : G =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict (C r)] f r := by
    apply eq_of_cover _ (fun i : I => C i.val) ((hCΩ r).trans hcover.subset)
    intro i
    exact (hGs i).filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)) |>.trans
      (hover r i.val).symm
  apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hf r)) EventuallyEq.rfl)
  simpa only [cylinderMeasure_volume] using hGeq.symm


private theorem cylinder_local_ae_global {n : ℕ} {Ω : Set (PParabolic.Space n × ℝ)}
    (hΩ : IsOpen Ω) {E : Type*} {f g : PParabolic.Space n × ℝ → E}
    (heq : ∀ r : InteriorCylinder Ω,
      f =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure r.D r.b r.T] g) :
    f =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict Ω] g := by
  classical
  let C (r : InteriorCylinder Ω) := PParabolic.spaceTimeCylinder r.D r.b r.T
  have hwhole : Ω ⊆ ⋃ r, C r := by
    intro y hy
    obtain ⟨D, b, T, hD, hbT, hc, hs, hym⟩ := point_precompact_cylinder hΩ hy
    exact mem_iUnion.mpr ⟨⟨D, b, T, hD, hbT, hc, hs⟩, hym⟩
  obtain ⟨s, hs, hsub⟩ := (HereditarilyLindelofSpace.isLindelof Ω).elim_countable_subcover
    C (fun r => r.hD.prod isOpen_Ioo) hwhole
  let I := s
  let : Countable I := hs.to_subtype
  apply eq_of_cover _ (fun i : I => C i.val) ?_ ?_
  · intro y hy
    obtain ⟨r, hr⟩ := mem_iUnion.mp (hsub hy)
    obtain ⟨hrs, hyr⟩ := mem_iUnion.mp hr
    exact mem_iUnion.mpr ⟨⟨r, hrs⟩, hyr⟩
  · intro i
    have h := heq i.val
    rw [cylinderMeasure_volume] at h
    exact h.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))

private theorem coherent_pairing_integrable {n : ℕ} (p : PParabolic.Exponent)
    {Ω : Set (PParabolic.Space n × ℝ)} (hΩ : IsOpen Ω) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : ∀ r : InteriorCylinder Ω, PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p r.D r.b r.T u G)
    {φ : PParabolic.Space n × ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ)
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict Ω) := by
  have hloc : LocallyIntegrableOn (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) Ω volume := by
    intro y hy
    obtain ⟨D, b, T, hD, hbT, hcomp, hsub, hym⟩ := point_precompact_cylinder hΩ hy
    let r : InteriorCylinder Ω := ⟨D, b, T, hD, hbT, hcomp, hsub⟩
    refine ⟨PParabolic.spaceTimeCylinder D b T, nhdsWithin_le_nhds ((hD.prod isOpen_Ioo).mem_nhds hym), ?_⟩
    rw [IntegrableOn, ← cylinderMeasure_volume]
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := (hE r)) r.bounded hφ hc)
  have hi : IntegrableOn (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) (tsupport φ) volume :=
    hloc.integrableOn_compact_subset hs hc
  have hsupport : Function.support (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) ⊆ tsupport φ := by
    intro y hy
    by_contra hny
    exact hy (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ hny)
  have hg : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hi
  exact hg.mono_measure Measure.restrict_le_self

/-- Global coherent gradient and finite, representative-independent weak pairings. -/
theorem _root_.PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient {n : ℕ} (p : PParabolic.Exponent)
    {Ω : Set (PParabolic.Space n × ℝ)} (_hΩ : IsOpen Ω) (u : PParabolic.Space n × ℝ → ℝ)
    (_hu : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω u) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      AEStronglyMeasurable G ((volume : Measure (PParabolic.Space n × ℝ)).restrict Ω) ∧
      (∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (b T : ℝ), b < T →
        IsCompact (closure (PParabolic.spaceTimeCylinder D b T)) → closure (PParabolic.spaceTimeCylinder D b T) ⊆ Ω →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G ∧
        MemLp (fun y => PParabolic.Equation.pFlux p (G y)) (ENNReal.ofReal p.conjugate) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) ∧
      (∀ (φ : PParabolic.Space n × ℝ → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ) ((volume : Measure (PParabolic.Space n × ℝ)).restrict Ω)) ∧
      ∀ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        AEStronglyMeasurable H ((volume : Measure (PParabolic.Space n × ℝ)).restrict Ω) →
        (∀ (D : Set (PParabolic.Space n)) (_hD : IsOpen D) (b T : ℝ), b < T →
          IsCompact (closure (PParabolic.spaceTimeCylinder D b T)) → closure (PParabolic.spaceTimeCylinder D b T) ⊆ Ω →
          PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u H) →
        G =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict Ω] H ∧
        ∀ (φ : PParabolic.Space n × ℝ → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ) ((volume : Measure (PParabolic.Space n × ℝ)).restrict Ω) ∧
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict Ω]
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ ∧
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = ∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ y := by
  obtain ⟨G, hGm, hGE⟩ := Wiener.SobolevFoundations.coherent_local_energy p _hΩ u _hu
  refine ⟨G, hGm, ?_, ?_, ?_⟩
  · intro D hD b T hbT hc hs
    let r : Wiener.SobolevFoundations.InteriorCylinder Ω := ⟨D, b, T, hD, hbT, hc, hs⟩
    exact ⟨hGE r, PParabolic.Equation.Internal.memLp_pFlux p (hGE r).gradient_memLp⟩
  · intro φ hφ hc hs
    exact Wiener.SobolevFoundations.coherent_pairing_integrable p _hΩ u G hGE hφ hc hs
  · intro H _hHm hHE
    have hGH : G =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict Ω] H := by
      apply Wiener.SobolevFoundations.cylinder_local_ae_global _hΩ
      intro r
      have hH := hHE (Wiener.SobolevFoundations.InteriorCylinder.D (self := r)) (Wiener.SobolevFoundations.InteriorCylinder.hD (self := r)) (Wiener.SobolevFoundations.InteriorCylinder.b (self := r)) (Wiener.SobolevFoundations.InteriorCylinder.T (self := r)) (Wiener.SobolevFoundations.InteriorCylinder.hbT (self := r)) (Wiener.SobolevFoundations.InteriorCylinder.compact (self := r)) (Wiener.SobolevFoundations.InteriorCylinder.subset (self := r))
      have heq := (PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique p (Wiener.SobolevFoundations.InteriorCylinder.hD (self := r)) (Wiener.SobolevFoundations.InteriorCylinder.hD (self := r)) u G H (hGE r) hH).1
      simpa only [inter_self, max_self, min_self] using heq
    refine ⟨hGH, ?_⟩
    intro φ hφ hc hs
    have hpair : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ =ᵐ[(volume : Measure (PParabolic.Space n × ℝ)).restrict Ω]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ := by
      filter_upwards [hGH] with y hy
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
    refine ⟨Wiener.SobolevFoundations.coherent_pairing_integrable p _hΩ u H (fun r =>
      hHE (Wiener.SobolevFoundations.InteriorCylinder.D (self := r)) (Wiener.SobolevFoundations.InteriorCylinder.hD (self := r)) (Wiener.SobolevFoundations.InteriorCylinder.b (self := r)) (Wiener.SobolevFoundations.InteriorCylinder.T (self := r)) (Wiener.SobolevFoundations.InteriorCylinder.hbT (self := r)) (Wiener.SobolevFoundations.InteriorCylinder.compact (self := r)) (Wiener.SobolevFoundations.InteriorCylinder.subset (self := r))) hφ hc hs, hpair, ?_⟩
    exact integral_congr_ae hpair


end Wiener.SobolevFoundations


namespace PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal

/-- Countable exhaustion extends gradient locality for a difference from bounded cylinders to the whole spatial domain. -/
theorem gradient_sub_eq_zero_of_value_sub_eq_zero_univ
    {n : ℕ} {p : PParabolic.Exponent} {b c : ℝ}
    (u v : PParabolic.Space n × ℝ → ℝ)
    (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b c u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p Set.univ b c v Gv) :
    ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
      (Set.univ : Set (PParabolic.Space n)) b c,
      u y - v y = 0 → Gu y - Gv y = 0 := by
  classical
  let B : ℕ → Set (PParabolic.Space n) := fun k =>
    PParabolic.euclideanBall ((k : ℝ) + 1)
  let C : ℕ → Set (PParabolic.Space n × ℝ) := fun k =>
    B k ×ˢ Set.Ioo b c
  have hB_open (k : ℕ) : IsOpen (B k) :=
    PParabolic.Analysis.isOpen_euclideanBall _
  have hB_bounded (k : ℕ) : Bornology.IsBounded (B k) :=
    PParabolic.Analysis.isBounded_euclideanBall _
  have hcover : (⋃ k, C k) =
      (Set.univ : Set (PParabolic.Space n)) ×ˢ Set.Ioo b c := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_prod]
    constructor
    · rintro ⟨k, hx, ht⟩
      exact ⟨Set.mem_univ _, ht⟩
    · rintro ⟨_, ht⟩
      obtain ⟨k, hk⟩ := exists_nat_gt (PParabolic.spatialLength y.1)
      refine ⟨k, ?_, ht⟩
      change PParabolic.spatialLength y.1 < (k : ℝ) + 1
      linarith
  have hlocal (k : ℕ) :
      ∀ᵐ y ∂((volume.prod volume).restrict (C k)),
        u y - v y = 0 → Gu y - Gv y = 0 := by
    have hku : B k ⊆ (Set.univ : Set (PParabolic.Space n)) := Set.subset_univ _
    have hu' : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (B k) b c u Gu :=
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict hu hku subset_rfl
    have hv' : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (B k) b c v Gv :=
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict hv hku subset_rfl
    have hdiff := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.sub_value_gradient
      (hB_open k) (hB_bounded k) hu' hv'
    have hzero := PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.gradient_zero_on_level
      hdiff (hB_open k) (hB_bounded k) 0
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, C,
      Measure.prod_restrict] using hzero
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
    ← hcover]
  exact (ae_restrict_iUnion_iff (μ := volume.prod volume) C _).2 hlocal

end PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal
