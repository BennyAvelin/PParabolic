/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialProperties
import PParabolic.Capacity.Infrastructure.Necessity.BoxContact
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem source_balayage_mono {n : ℕ} (p : PParabolic.Exponent)
    (R b : ℝ) (ψ₁ ψ₂ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ z, ψ₁ z ≤ ψ₂ z) (z : PParabolic.Space n × ℝ) :
    PParabolic.balayage p R b ψ₁ z ≤
      PParabolic.balayage p R b ψ₂ z := by
  let U : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hred (y : PParabolic.Space n × ℝ) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ₁ y ≤
        PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ₂ y := by
    change (⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ₁, v.val y) ≤ _
    apply le_iInf
    intro v
    apply iInf_le_of_le
      (⟨v.val, v.property.1, fun q hq =>
        ⟨(v.property.2 q hq).1,
          (EReal.coe_le_coe_iff.mpr (hψ q)).trans (v.property.2 q hq).2⟩⟩ :
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ₁)
    exact le_rfl
  change PParabolic.Analysis.Comparison.lowerRegularization U
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ₁) z ≤ _
  apply iSup_le
  intro r
  apply le_iSup_of_le r
  unfold PParabolic.Analysis.Internal.Comparison.ballInfimum
  apply le_iInf
  intro y
  exact (iInf_le _ y).trans (hred y.val)

/-- A source cube contained in the compact set forces the actual containing
potential to attain the obstacle height at every pre-top point of that cube. -/
private theorem compactPotential_contact_on_contained_cube_preTop
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (x0 : PParabolic.Space n) (r s T : ℝ)
    (hr : 0 < r) (hst : s < T)
    (hsub : (Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) ×ˢ Icc s T) ⊆
      d.compactSet) :
    ∀ x ∈ Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)),
      ∀ t ∈ Ioo s T,
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t)).toReal =
          d.height := by
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r))
  have hx0 : x0 ∈ C := by
    intro i _
    exact ⟨le_rfl,by linarith⟩
  have hbs : d.bottom < s := by
    have hzS : (x0,s) ∈ C ×ˢ Icc s T := ⟨hx0,⟨le_rfl,hst.le⟩⟩
    have hz := d.subset (hsub hzS)
    exact hz.2.1
  have hball : C ⊆ PParabolic.euclideanBall d.radius := by
    intro x hx
    have hzS : (x,s) ∈ C ×ˢ Icc s T := ⟨hx,⟨le_rfl,hst.le⟩⟩
    exact (d.subset (hsub hzS)).1
  have hCint : (interior C).Nonempty := by
    let y : PParabolic.Space n := fun i => x0 i + r/2
    refine ⟨y, ?_⟩
    rw [show C = Set.pi Set.univ (fun i : Fin n => Icc (x0 i) (x0 i+r)) from rfl,
      interior_pi_set (Set.toFinite _)]
    intro i _
    change y i ∈ interior (Icc (x0 i) (x0 i+r))
    rw [interior_Icc]
    dsimp [y]
    constructor <;> linarith
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Icc s T).indicator (fun _ => d.height)
  have hψ : ∀ z, ψ z ≤ PParabolic.Capacity.obstacle d z := by
    intro z
    by_cases hz : z ∈ C ×ˢ Icc s T
    · have hzK : z ∈ d.compactSet := hsub hz
      simp [ψ,PParabolic.Capacity.obstacle,hz,hzK]
    · by_cases hzK : z ∈ d.compactSet
      · simp [ψ,PParabolic.Capacity.obstacle,hz,hzK,d.height_pos.le]
      · simp [ψ,PParabolic.Capacity.obstacle,hz,hzK]
  have hcontact := PParabolic.Capacity.Internal.Necessity.box_contact_preTop_contact_from_source_data hn p (Or.inr hp)
    d.radius d.bottom s T d.height d.radius_pos hbs hst d.height_pos x0
    (fun i => x0 i+r) hCint hball
  intro x hx t ht
  have he : PParabolic.balayage p d.radius d.bottom ψ (x,t) = (d.height : EReal) :=
    hcontact (x,t) ⟨hx,ht⟩
  have hlower := source_balayage_mono p d.radius d.bottom ψ (PParabolic.Capacity.obstacle d) hψ (x,t)
  rw [he] at hlower
  have hz : (x,t) ∈ PParabolic.Capacity.continuation d := ⟨hball hx,hbs.trans ht.1⟩
  have hupper := (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨(x,t),hz⟩ |>.2
  change PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t) ≤
    (d.height : EReal) at hupper
  have heq := le_antisymm hupper hlower
  rw [heq,EReal.toReal_coe]
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- At a contact point, lower semicontinuity and the global height bound
make the actual compact-potential representative continuous. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_continuous_at_height_contact
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.CapacityDatum n) (z : PParabolic.Space n × ℝ)
    (hz : z ∈ PParabolic.Capacity.continuation d)
    (hcontact : (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal = d.height) :
    ContinuousAt (fun y => (PParabolic.balayage p d.radius d.bottom
      (PParabolic.Capacity.obstacle d) y).toReal) z := by
  let V : PParabolic.Space n × ℝ → EReal := PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d)
  let U := PParabolic.Capacity.continuation d
  have hU : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hbound : ∀ y ∈ U, (0 : EReal) ≤ V y ∧ V y ≤ (d.height : EReal) := by
    intro y hy
    exact (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).2.2.2.1 ⟨y,hy⟩
  have hcast : ∀ y ∈ U, ((V y).toReal : EReal) = V y := by
    intro y hy
    obtain ⟨h0,h1⟩ := hbound y hy
    exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) h1)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le h0))
  have hpoint : V z = (d.height : EReal) := by
    rw [← hcast z hz, hcontact]
  have hlsc : LowerSemicontinuousOn V U :=
    PParabolic.Supersolutions.Internal.Comparison.pointwiseBalayage_lsc p d.radius d.bottom d.radius_pos
      (PParabolic.Capacity.obstacle d) (PParabolic.Capacity.Internal.Legacy.Capacity.compact_reduction_bounds p d).1
  change Tendsto (fun y => (V y).toReal) (𝓝 z) (𝓝 (V z).toReal)
  rw [hcontact]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hgt : ((d.height - ε : ℝ) : EReal) < V z := by
    rw [hpoint]
    exact EReal.coe_lt_coe_iff.mpr (by linarith)
  have hlocal : ∀ᶠ y in 𝓝 z, ((d.height - ε : ℝ) : EReal) < V y := by
    have h := (lowerSemicontinuousWithinAt_iff.mp (hlsc z hz)) _ hgt
    simpa only [nhdsWithin_eq_nhds.mpr (hU.mem_nhds hz)] using h
  filter_upwards [hlocal,hU.mem_nhds hz] with y hy hyU
  have hbelow : d.height - ε < (V y).toReal := by
    apply EReal.coe_lt_coe_iff.mp
    simpa only [hcast y hyU] using hy
  have habove : (V y).toReal ≤ d.height := by
    apply EReal.coe_le_coe_iff.mp
    simpa only [hcast y hyU] using (hbound y hyU).2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith
end Wiener.Necessity
end

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- The actual compact potential of a finite cube union has spatially
continuous slices at almost every future time. Both bottom and top times
are discarded, so no terminal-slice measure assertion is needed. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_finite_cubes_ae_spatial_continuity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      ContinuousOn (fun x => (PParabolic.balayage p d.radius d.bottom
        (PParabolic.Capacity.obstacle d) (x,t)).toReal) (PParabolic.euclideanBall d.radius) := by
  let U := PParabolic.Capacity.continuation d
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hopen : IsOpen U := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioi
  have hOffOpen : IsOpen (U \ d.compactSet) := hopen.sdiff d.isCompact.isClosed
  have hOff : ContinuousOn P (U \ d.compactSet) :=
    (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.2.2.2.2.1.1
  have hsub (j : Fin N) :
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)) ⊆ d.compactSet := by
    intro z hz
    rw [hK]
    exact mem_iUnion.mpr ⟨j,hz⟩
  have hs : ∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ j, t ≠ s j := by
    apply ae_all_iff.mpr
    intro j
    rw [ae_iff]
    simpa only [not_ne_iff, ofPred_eq_eq_singleton] using
      (measure_singleton (s j) : (volume.restrict (Ioi d.bottom)) {s j} = 0)
  have ht : ∀ᵐ t ∂volume.restrict (Ioi d.bottom), ∀ j, t ≠ T j := by
    apply ae_all_iff.mpr
    intro j
    rw [ae_iff]
    simpa only [not_ne_iff, ofPred_eq_eq_singleton] using
      (measure_singleton (T j) : (volume.restrict (Ioi d.bottom)) {T j} = 0)
  filter_upwards [hs,ht,ae_restrict_mem measurableSet_Ioi] with t hns hnt htb
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hz : (x,t) ∈ U := ⟨hx,htb⟩
  have hAt : ContinuousAt P (x,t) := by
    by_cases hzK : (x,t) ∈ d.compactSet
    · rw [hK] at hzK
      obtain ⟨j,hj⟩ := mem_iUnion.mp hzK
      have htime : t ∈ Ioo (s j) (T j) :=
        ⟨lt_of_le_of_ne hj.2.1 (Ne.symm (hns j)), lt_of_le_of_ne hj.2.2 (hnt j)⟩
      have hval := Wiener.Necessity.compactPotential_contact_on_contained_cube_preTop hn p hp d
        (x0 j) (r j) (s j) (T j) (hr j) (hst j) (hsub j) x hj.1 t htime
      exact PParabolic.Capacity.Internal.Necessity.compactPotential_continuous_at_height_contact p d (x,t) hz hval
    · exact (hOff (x,t) ⟨hz,hzK⟩).continuousAt (hOffOpen.mem_nhds ⟨hz,hzK⟩)
  exact hAt.comp (x := x) (continuous_id.prodMk continuous_const).continuousAt
end Wiener.Necessity
end
