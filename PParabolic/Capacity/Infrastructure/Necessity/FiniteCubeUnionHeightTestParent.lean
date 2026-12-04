/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.FiniteCubeUnionHeightMass
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity
open Wiener.Comparison Wiener.LocalEnergy.Weak

theorem _root_.PParabolic.Capacity.Internal.Necessity.finite_cube_union_height_test_parent
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    (κ : ℝ → ℝ → ℝ)
    (hkmeas : ∀ h, 0 < h → Measurable (κ h))
    (hkint : ∀ h, 0 < h → Integrable (κ h))
    (hknonneg : ∀ h, 0 < h → ∀ u, 0 ≤ κ h u)
    (hkmass : ∀ h, 0 < h → ∫ u, κ h u = 1)
    (hkeven : ∀ h, 0 < h → ∀ u, κ h (-u) = κ h u)
    (hksupport : ∀ h, 0 < h → ∀ u, h ≤ |u| → κ h u = 0)
 :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let C : Fin N → Set (PParabolic.Space n) := fun j =>
      Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
    let K : Set U := Subtype.val ⁻¹' d.compactSet
    let H : ℝ → PParabolic.Space n × ℝ → ℝ := fun h z => ∫ u, κ h u * ∫ v, κ h v * P (z.1,z.2-u-v)
    (∀ j z, z ∈ C j ×ˢ Ioc (s j) (T j) → P z = d.height) ∧
    (∀ h, 0 < h → ∀ j x, x ∈ C j → ∀ t ∈ Icc (s j) (T j-2*h), d.height/4 ≤ H h (x,t)) ∧
    ∃ μ : Measure U, IsLocallyFiniteMeasure μ ∧ μ.Regular ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : U, φ.val z.val ∂μ) ∧
      (∀ ν : Measure U, IsLocallyFiniteMeasure ν → ν.Regular →
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict U) ∧
            (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : U, φ.val z.val ∂ν) → ν = μ) ∧
      μ K < ∞ ∧
      (∀ j, μ (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0) ∧
      (∀ j, Tendsto (fun h : ℝ => μ (Subtype.val ⁻¹'
        (C j ×ˢ Icc (T j-2*h) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0)) ∧
      Tendsto (fun h : ℝ => μ (⋃ j : Fin N, Subtype.val ⁻¹'
        (C j ×ˢ Icc (T j-2*h) (T j)))) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      ∀ (E : ℝ) (err : ℝ → ℝ), Tendsto err (𝓝[>] (0:ℝ)) (𝓝 0) →
        (∀ᶠ h in 𝓝[>] (0:ℝ), (∫ z : U, H h z.val ∂μ.restrict K) ≤ E + err h) →
        (d.height/4) * μ.real K ≤
          Filter.liminf (fun h => ∫ z : U, H h z.val ∂μ.restrict K) (𝓝[>] (0:ℝ)) ∧
        Filter.liminf (fun h => ∫ z : U, H h z.val ∂μ.restrict K) (𝓝[>] (0:ℝ)) ≤ E ∧
        μ.real K ≤ (4/d.height) * E := by
  classical
  dsimp only
  refine ⟨?_, ?_, PParabolic.Capacity.Internal.Necessity.finite_cube_union_height_mass_source hn p hp d N x0 r s T hr hst hK κ hkmeas hkint hknonneg hkmass hkeven hksupport⟩
  · intro j z hz
    have he := (PParabolic.Capacity.Internal.Necessity.finite_cube_union_potential_contact_terminal_mass hn p hp d N x0 r s T hr hst hK).2.2.1 j z hz
    simpa using congrArg EReal.toReal he
  · intro h hh j x hx t ht
    have hks : Function.support (κ h) ⊆ Ioo (-h) h := by
      intro u hu
      exact abs_lt.mp (lt_of_not_ge (fun huv => hu (hksupport h hh u huv)))
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    have hcontact : ∀ t, s j < t → t ≤ T j → d.height ≤ P (x,t) := by
      intro t hs ht
      have he := (PParabolic.Capacity.Internal.Necessity.finite_cube_union_potential_contact_terminal_mass hn p hp d N x0 r s T hr hst hK).2.2.1 j (x,t) ⟨hx,hs,ht⟩
      simpa only [P, EReal.toReal_coe] using (le_of_eq (congrArg EReal.toReal he).symm)
    have hm : Measurable (fun t : ℝ => P (x,t)) :=
      (PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_measurable p d).comp (measurable_const.prodMk measurable_id)
    have hb : ∀ t, 0 ≤ P (x,t) ∧ P (x,t) ≤ d.height :=
      fun t => PParabolic.Capacity.Internal.Necessity.compactPotential_global_real_bounds hn p hp d _
    have hc := PParabolic.Capacity.Internal.Necessity.symmetric_double_time_convolution_lower_measurable (κ h)
      (fun t => P (x,t)) (hkmeas h hh) (hkint h hh) (hknonneg h hh)
      (hkeven h hh) (hkmass h hh) h hh hks (s j) (T j) d.height d.height_pos.le
      hm hb hcontact t ht.1 ht.2
    exact hc
end Wiener.Necessity
end
