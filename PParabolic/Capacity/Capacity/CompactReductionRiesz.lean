/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CompactReductionWeak
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
import PParabolic.Equation.Weak.CarrierAdapters
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open Set MeasureTheory Wiener
namespace Wiener.Capacity

theorem _root_.PParabolic.Capacity.Internal.Capacity.compact_reduction_riesz_mass_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) :
    ∃! μ : Measure (PParabolic.Capacity.continuation d),
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d)
          (fun z =>
            (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal) G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
          Integrable
            (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z =>
                (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)
              G φ) (volume.restrict (PParabolic.Capacity.continuation d)) ∧
          (∫ z in PParabolic.Capacity.continuation d,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
              (fun z =>
                (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal)
              G φ z) =
            ∫ z : PParabolic.Capacity.continuation d, φ.val z.val ∂μ) ∧
      μ (Subtype.val ⁻¹' d.compactSet) < ⊤ := by
  classical
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Capacity.continuation d
  have hU : IsOpen U := by
    change IsOpen (PParabolic.euclideanBall d.radius ×ˢ Ioi d.bottom)
    exact (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  obtain ⟨_hsuper, u, huRep, huWeak, _hcanonical⟩ :=
    PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_weak hn p hp d
  have hredBounds (z : U) :
      0 ≤ PParabolic.Capacity.reducedContinuation p d z ∧ PParabolic.Capacity.reducedContinuation p d z ≤ (d.height : EReal) :=
    (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 z
  have hredCoe (z : U) :
      ((PParabolic.Capacity.reducedContinuation p d z).toReal : EReal) = PParabolic.Capacity.reducedContinuation p d z := by
    apply EReal.coe_toReal
    · exact ne_top_of_le_ne_top (EReal.coe_ne_top d.height) (hredBounds z).2
    · exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hredBounds z).1)
  let realPotential : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have huPotential (z : U) : (u z.val : EReal) = (realPotential z.val : EReal) := by
    calc
      (u z.val : EReal) = PParabolic.Capacity.reducedContinuation p d z := huRep z
      _ = (realPotential z.val : EReal) := by
        simpa only [realPotential, PParabolic.Capacity.reducedContinuation] using (hredCoe z).symm
  have huReal (z : U) : u z.val = realPotential z.val := by
    apply le_antisymm
    · apply EReal.coe_le_coe_iff.mp
      rw [huPotential z]
    · apply EReal.coe_le_coe_iff.mp
      rw [← huPotential z]
  have huAE : u =ᵐ[volume.restrict U] realPotential := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
    exact huReal ⟨z, hz⟩
  have huRealWeak : PParabolic.IsWeakSupersolution p U realPotential :=
    PParabolic.IsWeakSupersolution.congr_ae_open
      p U hU u realPotential huWeak huAE
  obtain ⟨μ, hμ, hμunique⟩ :=
    PParabolic.existsUnique_rieszMeasure p U hU realPotential huRealWeak
  let Ksub : Set U := Subtype.val ⁻¹' d.compactSet
  have hKcont : d.compactSet ⊆ U := by
    intro z hz
    have hzQ := d.subset hz
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ z.2 ∈ Ioo d.bottom d.top at hzQ
    change z.1 ∈ PParabolic.euclideanBall d.radius ∧ d.bottom < z.2
    exact ⟨hzQ.1, hzQ.2.1⟩
  let f : d.compactSet → U := fun z => ⟨z.val, hKcont z.property⟩
  have hf : Continuous f := by fun_prop
  have hrange : Set.range f = Ksub := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact x.property
    · intro hz
      refine ⟨⟨z.val, hz⟩, ?_⟩
      exact Subtype.ext rfl
  have hKsubCompact : IsCompact Ksub := by
    rw [← hrange]
    exact @isCompact_range d.compactSet U inferInstance inferInstance
      (isCompact_iff_compactSpace.mp d.isCompact) f hf
  have hlocal (x : U) : ∃ V : Set U, IsOpen V ∧ x ∈ V ∧ μ V < ⊤ := by
    obtain ⟨s, hs, hsfinite⟩ :=
      @IsLocallyFiniteMeasure.finiteAtNhds U _ _ μ hμ.1 x
    obtain ⟨V, hVs, hVopen, hxV⟩ := mem_nhds_iff.mp hs
    exact ⟨V, hVopen, hxV, (measure_mono hVs).trans_lt hsfinite⟩
  choose V hVopen hxV hVfinite using hlocal
  have hKcover : Ksub ⊆ ⋃ x : U, V x := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨x, hxV x⟩
  obtain ⟨t, ht⟩ := hKsubCompact.elim_finite_subcover V hVopen hKcover
  have hfiniteUnion (t : Finset U) : μ (⋃ x ∈ t, V x) < ⊤ := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert x t hxt ih =>
      rw [Finset.set_biUnion_insert]
      exact lt_of_le_of_lt (measure_union_le (V x) (⋃ y ∈ t, V y))
        (ENNReal.add_lt_top.mpr ⟨hVfinite x, ih⟩)
  have hmass : μ Ksub < ⊤ :=
    (measure_mono ht).trans_lt (hfiniteUnion t)
  refine ⟨μ, ⟨hμ.1, hμ.2.1, hμ.2.2, hmass⟩, ?_⟩
  intro ν hν
  apply hμunique ν
  exact ⟨hν.1, hν.2.1, hν.2.2.1⟩

end Wiener.Capacity
