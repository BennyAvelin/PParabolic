/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.DifferenceTruncation
public import PParabolic.Equation.Weak.Density.Nonnegative
public import PParabolic.Equation.Weak.AveragedResidual.Pairing
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak

public section
noncomputable section
open MeasureTheory Filter
namespace Wiener.LocalEnergy.Weak
/-- A.e. equal spacetime representatives have a.e. equal time convolutions. -/
private theorem joint_time_convolution_congr_ae
    {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure α) (f g : α × ℝ → X) (κ : ℝ → ℝ)
    (h : f =ᵐ[μ.prod volume] g) :
    (fun z : α × ℝ => ∫ s : ℝ, κ s • f (z.1,z.2-s)) =ᵐ[μ.prod volume]
      (fun z : α × ℝ => ∫ s : ℝ, κ s • g (z.1,z.2-s)) := by
  have hx := Measure.ae_ae_of_ae_prod h
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := (volume : Measure ℝ))).ae hx] with z hz
  apply integral_congr_ae
  filter_upwards [(volume.measurePreserving_sub_left z.2).quasiMeasurePreserving.ae hz] with s hs
  rw [hs]
/-- The same identification holds for a double time convolution. -/
private theorem joint_double_time_convolution_congr_ae
    {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure α) (f g : α × ℝ → X) (κ : ℝ → ℝ)
    (h : f =ᵐ[μ.prod volume] g) :
    (fun z : α × ℝ => ∫ s : ℝ, κ s • ∫ t : ℝ, κ t • f (z.1,z.2-s-t)) =ᵐ[μ.prod volume]
      (fun z : α × ℝ => ∫ s : ℝ, κ s • ∫ t : ℝ, κ t • g (z.1,z.2-s-t)) := by
  exact joint_time_convolution_congr_ae μ _ _ κ (joint_time_convolution_congr_ae μ f g κ h)
/-- Zero extension below a time boundary preserves a.e. equality from the future. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.joint_time_zero_extension_congr_ae
    {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure α) (f g : α × ℝ → X) (b : ℝ)
    (h : f =ᵐ[(μ.prod volume).restrict (Set.univ ×ˢ Set.Ioi b)] g) :
    (fun z : α × ℝ => if b < z.2 then f z else 0) =ᵐ[μ.prod volume]
      (fun z : α × ℝ => if b < z.2 then g z else 0) := by
  have h' := (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)).mp h
  filter_upwards [h'] with z hz
  by_cases ht : b < z.2
  · simp only [if_pos ht]
    exact hz ⟨trivial,ht⟩
  · simp [ht]

/-- The double convolutions of two future-equal, zero-extended representatives agree. -/
private theorem joint_double_time_convolution_zero_extension_congr_ae
    {α X : Type*} [MeasurableSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    (μ : Measure α) (f g : α × ℝ → X) (b : ℝ) (κ : ℝ → ℝ)
    (h : f =ᵐ[(μ.prod volume).restrict (Set.univ ×ˢ Set.Ioi b)] g) :
    (fun z : α × ℝ => ∫ s : ℝ, κ s • ∫ t : ℝ,
      κ t • (if b < z.2-s-t then f (z.1,z.2-s-t) else 0)) =ᵐ[μ.prod volume]
    (fun z : α × ℝ => ∫ s : ℝ, κ s • ∫ t : ℝ,
      κ t • (if b < z.2-s-t then g (z.1,z.2-s-t) else 0)) := by
  exact joint_double_time_convolution_congr_ae μ _ _ κ
    (PParabolic.Equation.Internal.LocalEnergy.Weak.joint_time_zero_extension_congr_ae μ f g b h)

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Set
/-- Double temporal convolutions preserve coherent-gradient equality on the source cylinder. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.cylinder_double_time_convolution_zero_extension_congr_ae
    {n : ℕ} (B : Set (PParabolic.Space n)) (b : ℝ) (f g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (κ : ℝ → ℝ)
    (h : f =ᵐ[volume.restrict (B ×ˢ Ioi b)] g) :
    (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, κ s • ∫ t : ℝ,
      κ t • (if b < z.2-s-t then f (z.1,z.2-s-t) else 0)) =ᵐ[
        (volume.restrict B).prod volume]
    (fun z : PParabolic.Space n × ℝ => ∫ s : ℝ, κ s • ∫ t : ℝ,
      κ t • (if b < z.2-s-t then g (z.1,z.2-s-t) else 0)) := by
  have hmeasure : ((volume.restrict B).prod volume).restrict
      (univ ×ˢ Ioi b) = volume.restrict (B ×ˢ Ioi b) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
  apply Wiener.LocalEnergy.Weak.joint_double_time_convolution_zero_extension_congr_ae
  rw [hmeasure]
  exact h
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak
open Set
/-- The corresponding flux pairings agree for every prescribed terminal cutoff. -/
private theorem cylinder_double_time_convolution_pairing_congr
    {n : ℕ} (B : Set (PParabolic.Space n)) (b : ℝ)
    (f g A : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (κ θ : ℝ → ℝ)
    (h : f =ᵐ[volume.restrict (B ×ˢ Ioi b)] g) :
    (∫ z : PParabolic.Space n × ℝ, θ z.2 * inner ℝ (A z)
      (∫ s : ℝ, κ s • ∫ t : ℝ,
        κ t • (if b < z.2-s-t then f (z.1,z.2-s-t) else 0))
      ∂((volume.restrict B).prod volume)) =
    (∫ z : PParabolic.Space n × ℝ, θ z.2 * inner ℝ (A z)
      (∫ s : ℝ, κ s • ∫ t : ℝ,
        κ t • (if b < z.2-s-t then g (z.1,z.2-s-t) else 0))
      ∂((volume.restrict B).prod volume)) := by
  apply integral_congr_ae
  filter_upwards [PParabolic.Equation.LocalEnergy.Weak.cylinder_double_time_convolution_zero_extension_congr_ae B b f g κ h] with z hz
  rw [hz]
end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Weak
open Set
/-- A.e. equal cylinder gradients have identical self-flux pairings after zero extension. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.cylinder_double_time_convolution_self_pairing_congr
    {n : ℕ} (B : Set (PParabolic.Space n)) (b : ℝ)
    (f g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (F : PParabolic.HilbertVec n → PParabolic.HilbertVec n) (κ θ : ℝ → ℝ)
    (h : f =ᵐ[volume.restrict (B ×ˢ Ioi b)] g) :
    (∫ z : PParabolic.Space n × ℝ, θ z.2 * inner ℝ (F (if b < z.2 then f z else 0))
      (∫ s : ℝ, κ s • ∫ t : ℝ,
        κ t • (if b < z.2-s-t then f (z.1,z.2-s-t) else 0))
      ∂((volume.restrict B).prod volume)) =
    (∫ z : PParabolic.Space n × ℝ, θ z.2 * inner ℝ (F (if b < z.2 then g z else 0))
      (∫ s : ℝ, κ s • ∫ t : ℝ,
        κ t • (if b < z.2-s-t then g (z.1,z.2-s-t) else 0))
      ∂((volume.restrict B).prod volume)) := by
  have hmeasure : ((volume.restrict B).prod volume).restrict (univ ×ˢ Ioi b) =
      volume.restrict (B ×ˢ Ioi b) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ, Measure.prod_restrict,
      ← Measure.volume_eq_prod]
  have hzero := PParabolic.Equation.Internal.LocalEnergy.Weak.joint_time_zero_extension_congr_ae (volume.restrict B) f g b (by rw [hmeasure]; exact h)
  have hconv := PParabolic.Equation.LocalEnergy.Weak.cylinder_double_time_convolution_zero_extension_congr_ae B b f g κ h
  apply integral_congr_ae
  filter_upwards [hzero, hconv] with z hz hc
  rw [hz,hc]
end Wiener.LocalEnergy.Weak
