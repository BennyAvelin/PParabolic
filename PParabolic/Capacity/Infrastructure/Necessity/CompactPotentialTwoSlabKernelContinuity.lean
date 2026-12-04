/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialBoundedKernelContinuity
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace Wiener

/-- Two successive possibly different bounded temporal-kernel integrals preserve joint continuity. -/
theorem _root_.PParabolic.Capacity.Internal.continuousOn_double_integral_two_bounded_kernels_two_measures
    {X : Type*} [PseudoMetricSpace X] (D : Set X)
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (f : X → ℝ → ℝ) (k l : ℝ → ℝ → ℝ) (M L L₂ : ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hfmeas : ∀ x ∈ D, AEStronglyMeasurable (f x) μ)
    (hkmeas : ∀ t, AEStronglyMeasurable (k t) μ)
    (hfbound : ∀ x ∈ D, ∀ᵐ s ∂μ, ‖f x s‖ ≤ M)
    (hkbound : ∀ t, ∀ᵐ s ∂μ, ‖k t s‖ ≤ L)
    (hlmeas : ∀ t, AEStronglyMeasurable (l t) ν)
    (hlbound : ∀ t, ∀ᵐ s ∂ν, ‖l t s‖ ≤ L₂)
    (hlsmooth : ∀ᵐ s ∂ν, Continuous (fun t => l t s))
    (hspace : ∀ᵐ s ∂μ, ContinuousOn (fun x => f x s) D)
    (htime : ∀ᵐ s ∂μ, Continuous (fun t => k t s)) :
    ContinuousOn (fun z : X × ℝ => ∫ t,
      (∫ s, f z.1 s * k t s ∂μ) * l z.2 t ∂ν) (D ×ˢ univ) := by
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
  have hbound : ∀ x ∈ D, ∀ᵐ t ∂ν, ‖F x t‖ ≤ (M*L) * μ.real univ := by
    intro x hx
    filter_upwards with t
    have hb : ∀ᵐ s ∂μ, ‖f x s * k t s‖ ≤ M*L := by
      filter_upwards [hfbound x hx,hkbound t] with s hs hk
      rw [norm_mul]
      exact mul_le_mul hs hk (norm_nonneg _) hM
    exact norm_integral_le_of_norm_le_const hb
  exact PParabolic.Capacity.Internal.continuousOn_integral_bounded_kernel D ν F l ((M*L) * μ.real univ) L₂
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
theorem _root_.PParabolic.Capacity.Internal.Necessity.compactPotential_two_kernel_two_slabs_continuity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (a c a' c' : ℝ) (hba : d.bottom < a) (k l : ℝ → ℝ → ℝ) (L L₂ : ℝ) (hL : 0 ≤ L)
    (hkmeas : ∀ t, AEStronglyMeasurable (k t) (volume.restrict (Ioo a c)))
    (hkbound : ∀ t, ∀ᵐ u ∂volume.restrict (Ioo a c), ‖k t u‖ ≤ L)
    (hlmeas : ∀ t, AEStronglyMeasurable (l t) (volume.restrict (Ioo a' c')))
    (hlbound : ∀ t, ∀ᵐ u ∂volume.restrict (Ioo a' c'), ‖l t u‖ ≤ L₂)
    (hlsmooth : ∀ᵐ u ∂volume.restrict (Ioo a' c'), Continuous (fun t => l t u))
    (hktime : ∀ᵐ u ∂volume.restrict (Ioo a c), Continuous (fun t => k t u)) :
    ContinuousOn (fun z : PParabolic.Space n × ℝ => ∫ t in Ioo a' c',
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
  exact PParabolic.Capacity.Internal.continuousOn_double_integral_two_bounded_kernels_two_measures (PParabolic.euclideanBall d.radius)
    (volume.restrict (Ioo a c)) (volume.restrict (Ioo a' c')) (fun x u => P (x,u)) k l d.height L L₂ d.height_pos.le hL
    hmeas hkmeas hbound hkbound hlmeas hlbound hlsmooth hslice hktime
end Wiener.Necessity
end
