/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.ForwardAverageContinuity
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialTimeSection
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialCubeContinuity
namespace Wiener
end Wiener

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener

/-- A bounded kernel with continuous parameter and bounded almost-everywhere
continuous spatial slices gives a jointly continuous integral. -/
theorem _root_.PParabolic.Capacity.Internal.continuousOn_integral_bounded_kernel
    {X : Type*} [PseudoMetricSpace X] (D : Set X)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : X → α → ℝ) (k : ℝ → α → ℝ) (M L : ℝ)
    (hM : 0 ≤ M)
    (hfmeas : ∀ x ∈ D, AEStronglyMeasurable (f x) μ)
    (hkmeas : ∀ t, AEStronglyMeasurable (k t) μ)
    (hfbound : ∀ x ∈ D, ∀ᵐ s ∂μ, ‖f x s‖ ≤ M)
    (hkbound : ∀ t, ∀ᵐ s ∂μ, ‖k t s‖ ≤ L)
    (hspace : ∀ᵐ s ∂μ, ContinuousOn (fun x => f x s) D)
    (htime : ∀ᵐ s ∂μ, Continuous (fun t => k t s)) :
    ContinuousOn (fun z : X × ℝ => ∫ s, f z.1 s * k z.2 s ∂μ) (D ×ˢ univ) := by
  intro z hz
  have hzset : ∀ᶠ w in 𝓝[D ×ˢ univ] z, w.1 ∈ D :=
    (show ∀ᶠ w in 𝓝[D ×ˢ univ] z, w ∈ D ×ˢ univ from self_mem_nhdsWithin).mono
      (fun _ hw => hw.1)
  have hx : Tendsto Prod.fst (𝓝[D ×ˢ univ] z) (𝓝[D] z.1) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,hzset⟩
  have ht : Tendsto Prod.snd (𝓝[D ×ˢ univ] z) (𝓝 z.2) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hm : ∀ᶠ w in 𝓝[D ×ˢ univ] z,
      AEStronglyMeasurable (fun s => f w.1 s * k w.2 s) μ :=
    hzset.mono fun w hw => (hfmeas w.1 hw).mul (hkmeas w.2)
  have hb : ∀ᶠ w in 𝓝[D ×ˢ univ] z,
      ∀ᵐ s ∂μ, ‖f w.1 s * k w.2 s‖ ≤ M * L := by
    filter_upwards [hzset] with w hw
    filter_upwards [hfbound w.1 hw, hkbound w.2] with s hfs hks
    rw [norm_mul]
    exact mul_le_mul hfs hks (norm_nonneg _) hM
  have hl : ∀ᵐ s ∂μ, Tendsto (fun w : X × ℝ => f w.1 s * k w.2 s)
      (𝓝[D ×ˢ univ] z) (𝓝 (f z.1 s * k z.2 s)) := by
    filter_upwards [hspace, htime] with s hs ht'
    exact ((hs.continuousWithinAt hz.1).tendsto.comp hx).mul (ht'.continuousAt.tendsto.comp ht)
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => M * L)
    hm hb (integrable_const (M * L)) hl
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology
namespace Wiener.Necessity

/-- The actual compact potential integrated on a future finite slab against a
bounded continuous-parameter kernel is jointly continuous. -/
private theorem compactPotential_bounded_kernel_slab_continuity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (a c : ℝ) (hba : d.bottom < a) (k : ℝ → ℝ → ℝ) (L : ℝ)
    (hkmeas : ∀ t, AEStronglyMeasurable (k t) (volume.restrict (Ioo a c)))
    (hkbound : ∀ t, ∀ᵐ u ∂volume.restrict (Ioo a c), ‖k t u‖ ≤ L)
    (hktime : ∀ᵐ u ∂volume.restrict (Ioo a c), Continuous (fun t => k t u)) :
    ContinuousOn (fun z : PParabolic.Space n × ℝ => ∫ u in Ioo a c,
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (z.1,u)).toReal * k z.2 u)
      (PParabolic.euclideanBall d.radius ×ˢ univ) := by
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hsub : Ioo a c ⊆ Ioi d.bottom := fun _ ht => hba.trans ht.1
  have hmeas : ∀ x ∈ PParabolic.euclideanBall d.radius,
      AEStronglyMeasurable (fun u => P (x,u)) (volume.restrict (Ioo a c)) := by
    intro x hx
    exact (PParabolic.Capacity.Internal.Necessity.compactPotential_future_time_section_aestronglyMeasurable p d x hx).mono_measure
      (Measure.restrict_mono_set volume hsub)
  have hbound : ∀ x ∈ PParabolic.euclideanBall d.radius,
      ∀ᵐ u ∂volume.restrict (Ioo a c), ‖P (x,u)‖ ≤ d.height := by
    intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hb := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.1 (x,u) ⟨hx,hsub hu⟩
    change |(PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,u)).toReal| ≤ d.height
    rw [abs_of_nonneg hb.1]
    exact hb.2
  have hslice : ∀ᵐ u ∂volume.restrict (Ioo a c),
      ContinuousOn (fun x => P (x,u)) (PParabolic.euclideanBall d.radius) :=
    (PParabolic.Capacity.Internal.Necessity.compactPotential_finite_cubes_ae_spatial_continuity hn p hp d N x0 r s T hr hst hK).filter_mono
      (ae_mono (Measure.restrict_mono_set volume hsub))
  exact PParabolic.Capacity.Internal.continuousOn_integral_bounded_kernel (PParabolic.euclideanBall d.radius)
    (volume.restrict (Ioo a c)) (fun x u => P (x,u)) k d.height L d.height_pos.le
    hmeas hkmeas hbound hkbound hslice hktime
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener

/-- Two successive bounded temporal-kernel integrals preserve joint continuity. -/
private theorem continuousOn_double_integral_bounded_kernel
    {X : Type*} [PseudoMetricSpace X] (D : Set X)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : X → ℝ → ℝ) (k : ℝ → ℝ → ℝ) (M L : ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hfmeas : ∀ x ∈ D, AEStronglyMeasurable (f x) μ)
    (hkmeas : ∀ t, AEStronglyMeasurable (k t) μ)
    (hfbound : ∀ x ∈ D, ∀ᵐ s ∂μ, ‖f x s‖ ≤ M)
    (hkbound : ∀ t, ∀ᵐ s ∂μ, ‖k t s‖ ≤ L)
    (hspace : ∀ᵐ s ∂μ, ContinuousOn (fun x => f x s) D)
    (htime : ∀ᵐ s ∂μ, Continuous (fun t => k t s)) :
    ContinuousOn (fun z : X × ℝ => ∫ t,
      (∫ s, f z.1 s * k t s ∂μ) * k z.2 t ∂μ) (D ×ˢ univ) := by
  let F : X → ℝ → ℝ := fun x t => ∫ s, f x s * k t s ∂μ
  have hF := PParabolic.Capacity.Internal.continuousOn_integral_bounded_kernel D μ f k M L hM
    hfmeas hkmeas hfbound hkbound hspace htime
  have hFx : ∀ x ∈ D, Continuous (F x) := by
    intro x hx
    have hmap : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
    have hmaps : MapsTo (fun t : ℝ => (x,t)) univ (D ×ˢ univ) := by
      intro t _
      exact ⟨hx,mem_univ t⟩
    have h := hF.comp hmap.continuousOn hmaps
    exact continuousOn_univ.mp h
  have hFt : ∀ t, ContinuousOn (fun x => F x t) D := by
    intro t
    have hmap : Continuous (fun x : X => (x,t)) := continuous_id.prodMk continuous_const
    have hmaps : MapsTo (fun x : X => (x,t)) D (D ×ˢ univ) := by
      intro x hx
      exact ⟨hx,mem_univ t⟩
    exact hF.comp hmap.continuousOn hmaps
  have hbound : ∀ x ∈ D, ∀ᵐ t ∂μ, ‖F x t‖ ≤ (M*L) * μ.real univ := by
    intro x hx
    filter_upwards with t
    have hb : ∀ᵐ s ∂μ, ‖f x s * k t s‖ ≤ M*L := by
      filter_upwards [hfbound x hx,hkbound t] with s hs hk
      rw [norm_mul]
      exact mul_le_mul hs hk (norm_nonneg _) hM
    exact norm_integral_le_of_norm_le_const hb
  exact PParabolic.Capacity.Internal.continuousOn_integral_bounded_kernel D μ F k ((M*L) * μ.real univ) L
    (mul_nonneg (mul_nonneg hM hL) measureReal_nonneg)
    (fun x hx => (hFx x hx).aestronglyMeasurable)
    hkmeas hbound hkbound (Filter.Eventually.of_forall hFt) htime
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology
namespace Wiener.Necessity

/-- Two successive bounded kernel integrals of the actual compact potential
are jointly continuous on a ball and a finite future time slab. -/
private theorem compactPotential_double_kernel_slab_continuity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (a c : ℝ) (hba : d.bottom < a) (k : ℝ → ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hkmeas : ∀ t, AEStronglyMeasurable (k t) (volume.restrict (Ioo a c)))
    (hkbound : ∀ t, ∀ᵐ u ∂volume.restrict (Ioo a c), ‖k t u‖ ≤ L)
    (hktime : ∀ᵐ u ∂volume.restrict (Ioo a c), Continuous (fun t => k t u)) :
    ContinuousOn (fun z : PParabolic.Space n × ℝ => ∫ t in Ioo a c,
      (∫ u in Ioo a c,
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (z.1,u)).toReal * k t u)
          * k z.2 t) (PParabolic.euclideanBall d.radius ×ˢ univ) := by
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hsub : Ioo a c ⊆ Ioi d.bottom := fun _ ht => hba.trans ht.1
  have hmeas : ∀ x ∈ PParabolic.euclideanBall d.radius,
      AEStronglyMeasurable (fun u => P (x,u)) (volume.restrict (Ioo a c)) := by
    intro x hx
    exact (PParabolic.Capacity.Internal.Necessity.compactPotential_future_time_section_aestronglyMeasurable p d x hx).mono_measure
      (Measure.restrict_mono_set volume hsub)
  have hbound : ∀ x ∈ PParabolic.euclideanBall d.radius,
      ∀ᵐ u ∂volume.restrict (Ioo a c), ‖P (x,u)‖ ≤ d.height := by
    intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hb := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.1 (x,u) ⟨hx,hsub hu⟩
    change |(PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,u)).toReal| ≤ d.height
    rw [abs_of_nonneg hb.1]
    exact hb.2
  have hslice : ∀ᵐ u ∂volume.restrict (Ioo a c),
      ContinuousOn (fun x => P (x,u)) (PParabolic.euclideanBall d.radius) :=
    (PParabolic.Capacity.Internal.Necessity.compactPotential_finite_cubes_ae_spatial_continuity hn p hp d N x0 r s T hr hst hK).filter_mono
      (ae_mono (Measure.restrict_mono_set volume hsub))
  exact Wiener.continuousOn_double_integral_bounded_kernel (PParabolic.euclideanBall d.radius)
    (volume.restrict (Ioo a c)) (fun x u => P (x,u)) k d.height L d.height_pos.le hL
    hmeas hkmeas hbound hkbound hslice hktime
end Wiener.Necessity
end

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener

/-- Two successive possibly different bounded temporal-kernel integrals preserve joint continuity. -/
private theorem continuousOn_double_integral_two_bounded_kernels
    {X : Type*} [PseudoMetricSpace X] (D : Set X)
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : X → ℝ → ℝ) (k l : ℝ → ℝ → ℝ) (M L L₂ : ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hfmeas : ∀ x ∈ D, AEStronglyMeasurable (f x) μ)
    (hkmeas : ∀ t, AEStronglyMeasurable (k t) μ)
    (hfbound : ∀ x ∈ D, ∀ᵐ s ∂μ, ‖f x s‖ ≤ M)
    (hkbound : ∀ t, ∀ᵐ s ∂μ, ‖k t s‖ ≤ L)
    (hlmeas : ∀ t, AEStronglyMeasurable (l t) μ)
    (hlbound : ∀ t, ∀ᵐ s ∂μ, ‖l t s‖ ≤ L₂)
    (hlsmooth : ∀ᵐ s ∂μ, Continuous (fun t => l t s))
    (hspace : ∀ᵐ s ∂μ, ContinuousOn (fun x => f x s) D)
    (htime : ∀ᵐ s ∂μ, Continuous (fun t => k t s)) :
    ContinuousOn (fun z : X × ℝ => ∫ t,
      (∫ s, f z.1 s * k t s ∂μ) * l z.2 t ∂μ) (D ×ˢ univ) := by
  let F : X → ℝ → ℝ := fun x t => ∫ s, f x s * k t s ∂μ
  have hF := PParabolic.Capacity.Internal.continuousOn_integral_bounded_kernel D μ f k M L hM
    hfmeas hkmeas hfbound hkbound hspace htime
  have hFx : ∀ x ∈ D, Continuous (F x) := by
    intro x hx
    have hmap : Continuous (fun t : ℝ => (x,t)) := continuous_const.prodMk continuous_id
    have hmaps : MapsTo (fun t : ℝ => (x,t)) univ (D ×ˢ univ) := by
      intro t _
      exact ⟨hx,mem_univ t⟩
    have h := hF.comp hmap.continuousOn hmaps
    exact continuousOn_univ.mp h
  have hFt : ∀ t, ContinuousOn (fun x => F x t) D := by
    intro t
    have hmap : Continuous (fun x : X => (x,t)) := continuous_id.prodMk continuous_const
    have hmaps : MapsTo (fun x : X => (x,t)) D (D ×ˢ univ) := by
      intro x hx
      exact ⟨hx,mem_univ t⟩
    exact hF.comp hmap.continuousOn hmaps
  have hbound : ∀ x ∈ D, ∀ᵐ t ∂μ, ‖F x t‖ ≤ (M*L) * μ.real univ := by
    intro x hx
    filter_upwards with t
    have hb : ∀ᵐ s ∂μ, ‖f x s * k t s‖ ≤ M*L := by
      filter_upwards [hfbound x hx,hkbound t] with s hs hk
      rw [norm_mul]
      exact mul_le_mul hs hk (norm_nonneg _) hM
    exact norm_integral_le_of_norm_le_const hb
  exact PParabolic.Capacity.Internal.continuousOn_integral_bounded_kernel D μ F l ((M*L) * μ.real univ) L₂
    (mul_nonneg (mul_nonneg hM hL) measureReal_nonneg)
    (fun x hx => (hFx x hx).aestronglyMeasurable)
    hlmeas hbound hlbound (Filter.Eventually.of_forall hFt) hlsmooth
end Wiener
end

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology
namespace Wiener.Necessity

/-- Two successive possibly different bounded kernel integrals of the actual compact potential
are jointly continuous on a ball and a finite future time slab. -/
private theorem compactPotential_two_kernel_slab_continuity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (a c : ℝ) (hba : d.bottom < a) (k l : ℝ → ℝ → ℝ) (L L₂ : ℝ) (hL : 0 ≤ L)
    (hkmeas : ∀ t, AEStronglyMeasurable (k t) (volume.restrict (Ioo a c)))
    (hkbound : ∀ t, ∀ᵐ u ∂volume.restrict (Ioo a c), ‖k t u‖ ≤ L)
    (hlmeas : ∀ t, AEStronglyMeasurable (l t) (volume.restrict (Ioo a c)))
    (hlbound : ∀ t, ∀ᵐ u ∂volume.restrict (Ioo a c), ‖l t u‖ ≤ L₂)
    (hlsmooth : ∀ᵐ u ∂volume.restrict (Ioo a c), Continuous (fun t => l t u))
    (hktime : ∀ᵐ u ∂volume.restrict (Ioo a c), Continuous (fun t => k t u)) :
    ContinuousOn (fun z : PParabolic.Space n × ℝ => ∫ t in Ioo a c,
      (∫ u in Ioo a c,
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (z.1,u)).toReal * k t u)
          * l z.2 t) (PParabolic.euclideanBall d.radius ×ˢ univ) := by
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hsub : Ioo a c ⊆ Ioi d.bottom := fun _ ht => hba.trans ht.1
  have hmeas : ∀ x ∈ PParabolic.euclideanBall d.radius,
      AEStronglyMeasurable (fun u => P (x,u)) (volume.restrict (Ioo a c)) := by
    intro x hx
    exact (PParabolic.Capacity.Internal.Necessity.compactPotential_future_time_section_aestronglyMeasurable p d x hx).mono_measure
      (Measure.restrict_mono_set volume hsub)
  have hbound : ∀ x ∈ PParabolic.euclideanBall d.radius,
      ∀ᵐ u ∂volume.restrict (Ioo a c), ‖P (x,u)‖ ≤ d.height := by
    intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hb := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.1 (x,u) ⟨hx,hsub hu⟩
    change |(PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,u)).toReal| ≤ d.height
    rw [abs_of_nonneg hb.1]
    exact hb.2
  have hslice : ∀ᵐ u ∂volume.restrict (Ioo a c),
      ContinuousOn (fun x => P (x,u)) (PParabolic.euclideanBall d.radius) :=
    (PParabolic.Capacity.Internal.Necessity.compactPotential_finite_cubes_ae_spatial_continuity hn p hp d N x0 r s T hr hst hK).filter_mono
      (ae_mono (Measure.restrict_mono_set volume hsub))
  exact Wiener.continuousOn_double_integral_two_bounded_kernels (PParabolic.euclideanBall d.radius)
    (volume.restrict (Ioo a c)) (fun x u => P (x,u)) k l d.height L L₂ d.height_pos.le hL
    hmeas hkmeas hbound hkbound hlmeas hlbound hlsmooth hslice hktime
end Wiener.Necessity
end
