/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

/-- A.e. equal gradients have equal literal double temporal convolutions. -/
private theorem double_time_convolution_congr_ae
    {n : ℕ} {μ : Measure (PParabolic.Space n)} [SFinite μ]
    (F G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hFG : F =ᵐ[μ.prod volume] G)
    (κ : ℝ → ℝ) :
    (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, κ s • (∫ t : ℝ, κ t • F (z.1,z.2-s-t))) =ᵐ[μ.prod volume]
    fun z => ∫ s : ℝ, κ s • (∫ t : ℝ, κ t • G (z.1,z.2-s-t)) := by
  have hx : ∀ᵐ x ∂μ, ∀ᵐ t ∂volume, F (x,t) = G (x,t) :=
    Measure.ae_ae_of_ae_prod hFG
  have hall : ∀ᵐ x ∂μ, ∀ t : ℝ,
      (∫ s : ℝ, κ s • F (x,t-s)) = ∫ s : ℝ, κ s • G (x,t-s) := by
    filter_upwards [hx] with x hx
    intro t
    apply integral_congr_ae
    have hs := (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hx
    filter_upwards [hs] with s hs
    rw [hs]
  have hprod := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ))).ae hall
  filter_upwards [hprod] with z hz
  apply integral_congr_ae
  filter_upwards [] with s
  have hh := hz (z.2-s)
  simpa only [sub_sub] using congrArg (fun v => κ s • v) hh
/-- Equal continuation gradients have equal convolutions after zero extension in time. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.zeroExtended_double_time_gradient_congr_ae
    {n : ℕ} (B : Set (PParabolic.Space n)) (b : ℝ) (H J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hHJ : H =ᵐ[volume.restrict (B ×ˢ Ioi b)] J) (κ : ℝ → ℝ) :
    let EH : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if b < z.2 then H z else 0
    let EJ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => if b < z.2 then J z else 0
    (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, κ s • (∫ t : ℝ, κ t • EH (z.1,z.2-s-t))) =ᵐ[
      (volume.restrict B).prod volume]
    fun z => ∫ s : ℝ, κ s • (∫ t : ℝ, κ t • EJ (z.1,z.2-s-t)) := by
  dsimp only
  let μ : Measure (PParabolic.Space n × ℝ) := (volume.restrict B).prod volume
  let S : Set (PParabolic.Space n × ℝ) := univ ×ˢ Ioi b
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioi
  have hmeasure : μ.restrict S = volume.restrict (B ×ˢ Ioi b) := by
    have h1 : μ.restrict S = (volume.restrict B).prod (volume.restrict (Ioi b)) := by
      dsimp only [μ,S]
      rw [← Measure.prod_restrict (μ := (volume.restrict B))
        (ν := (volume : Measure ℝ)) (s := univ) (t := Ioi b)]
      simp only [Measure.restrict_univ]
    rw [h1, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have he : ∀ᵐ z ∂μ.restrict S, H z = J z := by
    rw [hmeasure]
    exact hHJ
  have he' : ∀ᵐ z ∂μ, z ∈ S → H z = J z := (ae_restrict_iff' hS).mp he
  have hext : (fun z : PParabolic.Space n × ℝ => if b < z.2 then H z else 0) =ᵐ[μ]
      fun z => if b < z.2 then J z else 0 := by
    filter_upwards [he'] with z hz
    by_cases ht : b < z.2
    · simp only [if_pos ht]
      exact hz ⟨trivial,ht⟩
    · simp [ht]
  exact Wiener.Necessity.double_time_convolution_congr_ae _ _ hext κ
end Wiener.Necessity
