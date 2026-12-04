/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Supersolutions.Classes
import PParabolic.Supersolutions.Properties
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Obstacle.Penalty.ContinuationObstacle
import PParabolic.Supersolutions.Comparison.IntrinsicTransport
import PParabolic.Obstacle.Capacity.SuperToWeak

/-! Superparabolicity is preserved by equality on a domain, bounded shifts,
open restriction, and translations in space and time. -/

public section
noncomputable section

open Set
open scoped Topology ENNReal

namespace PParabolic.IsSuperparabolic

/-- If two extended-real functions agree on a domain, superparabolicity transfers
between them on that domain. -/
theorem congr_on {n : ℕ} {p : Exponent}
    {U : Set (Space n × ℝ)} {v w : Space n × ℝ → EReal}
    (hv : IsSuperparabolic p U v) (he : EqOn v w U) : IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    exact ⟨hz, he hz ▸ hfinite⟩
  · intro a b s t hab hst hcl h hcont hpara hbd z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hcont hpara _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box
      a b s t hst hy))]
    exact hbd y hy


/-- A bounded truncation of a nonnegative superparabolic function remains
superparabolic after adding a real constant. -/
theorem min_const_add_const {n : ℕ} {p : Exponent}
    {U : Set (Space n × ℝ)} (hU : IsOpen U)
    {a δ : ℝ} (ha : 0 ≤ a)
    (v : Space n × ℝ → EReal) (hv : IsSuperparabolic p U v)
    (hvlower : ∀ z ∈ U, 0 ≤ v z) :
    IsSuperparabolic p U
      (fun z => Min.min (v z) (a : EReal) + (δ : EReal)) := by
  let clipped : Space n × ℝ → EReal := fun z => Min.min (v z) (a : EReal)
  let clippedReal : Space n × ℝ → ℝ := fun z => (clipped z).toReal
  have hclipSuper : IsSuperparabolic p U clipped :=
    hv.min (IsSuperparabolic.const p U hU a)
  have hclipBounds (z : Space n × ℝ) (hz : z ∈ U) :
      0 ≤ clipped z ∧ clipped z ≤ (a : EReal) := by
    dsimp [clipped]
    exact ⟨le_min (hvlower z hz) (EReal.coe_le_coe_iff.mpr ha), min_le_right _ _⟩
  have hclipCoe (z : Space n × ℝ) (hz : z ∈ U) :
      (clippedReal z : EReal) = clipped z := by
    dsimp [clippedReal]
    exact EReal.coe_toReal
      (ne_top_of_le_ne_top (EReal.coe_ne_top a) (hclipBounds z hz).2)
      (ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hclipBounds z hz).1))
  have hrealSuper : IsSuperparabolic p U (fun z => (clippedReal z : EReal)) := by
    apply PParabolic.IsSuperparabolic.congr_on hclipSuper
    intro z hz
    exact (hclipCoe z hz).symm
  have hshiftReal :=
    Obstacle.Internal.Comparison.real_superparabolic_add_constant_source
      p U clippedReal hrealSuper δ
  apply PParabolic.IsSuperparabolic.congr_on hshiftReal
  intro z hz
  dsimp [clippedReal]
  rw [hclipCoe z hz]


/-- Superparabolicity restricts to any open subset, for arbitrary extended-real
values. -/
theorem restrict_open {n : ℕ} {p : Exponent}
    {U V : Set (Space n × ℝ)} {v : Space n × ℝ → EReal}
    (hv : IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hyNG⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hyNG.1.1, ⟨hyNG.1.2, hyNG.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hcont hpara hbd z hz


/-- Combined spatial and temporal translation of a real-valued superparabolic
representative. -/
theorem translate_space_time {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (Ω : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p Ω (fun z => (u z : EReal)))
    (a : PParabolic.Space n × ℝ) :
    PParabolic.IsSuperparabolic p ((fun z => a + z) ⁻¹' Ω)
      (fun z => (u (a + z) : EReal)) := by
  have ht :=
    PParabolic.Supersolutions.Internal.Comparison.intrinsic_superparabolic_transport_source
      hn p hp Ω hΩ 1 1 a.2 (by norm_num) (by norm_num) (fun z => (u z : EReal))
  have hT :
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime
          (0 : PParabolic.Space n) a.2 1 1 =
        (fun z : PParabolic.Space n × ℝ => (z.1, a.2 + z.2)) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime, zero_add, one_smul, one_mul]
  simp only [Real.one_rpow, mul_one, inv_one, EReal.coe_one, one_mul] at ht
  rw [hT] at ht
  have hs :=
    Wiener.Comparison.real_superparabolic_translate_space p
      ((fun z : PParabolic.Space n × ℝ => (z.1, a.2 + z.2)) ⁻¹' Ω)
      (fun z => u (z.1, a.2 + z.2)) (ht.mp hu) a.1
  convert hs using 1 <;> ext z <;> simp <;> rfl

/-- Spatial translation, temporal translation, joint space-time translation, and
open restriction preserve superparabolicity. The spatial and joint translations
concern real-valued representatives. -/
theorem translate_restrict {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val) :
    (∀ (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ),
      PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)) →
      ∀ x0 : PParabolic.Space n,
        PParabolic.IsSuperparabolic p
          ((fun z => ((x0, 0) : PParabolic.Space n × ℝ) + z) ⁻¹' U)
          (fun z => (u (((x0, 0) : PParabolic.Space n × ℝ) + z) : EReal))) ∧
    (∀ (U : Set (PParabolic.Space n × ℝ)) (_hU : IsOpen U) (s : ℝ)
      (u : PParabolic.Space n × ℝ → EReal),
      PParabolic.IsSuperparabolic p U u ↔
        PParabolic.IsSuperparabolic p
          ((fun z : PParabolic.Space n × ℝ => (z.1, s + z.2)) ⁻¹' U)
          (fun z => u (z.1, s + z.2))) ∧
    (∀ (U V : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal),
      PParabolic.IsSuperparabolic p U v → IsOpen V → V ⊆ U →
      PParabolic.IsSuperparabolic p V v) ∧
    (∀ (Ω : Set (PParabolic.Space n × ℝ)) (_hΩ : IsOpen Ω)
      (u : PParabolic.Space n × ℝ → ℝ),
      PParabolic.IsSuperparabolic p Ω (fun z => (u z : EReal)) →
      ∀ a : PParabolic.Space n × ℝ,
        PParabolic.IsSuperparabolic p ((fun z => a + z) ⁻¹' Ω)
          (fun z => (u (a + z) : EReal))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U u hu x0
    exact Wiener.Comparison.real_superparabolic_translate_space p U u hu x0
  · intro U hU s u
    have h :=
      PParabolic.Supersolutions.Internal.Comparison.intrinsic_superparabolic_transport_source
        hn p hp U hU 1 1 s (by norm_num) (by norm_num) u
    have hT :
        PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime
            (0 : PParabolic.Space n) s 1 1 =
          (fun z : PParabolic.Space n × ℝ => (z.1, s + z.2)) := by
      funext z
      simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime, zero_add, one_smul, one_mul]
    simp only [Real.one_rpow, mul_one, inv_one, EReal.coe_one, one_mul] at h
    rw [hT] at h
    exact h
  · intro U V v hv hV hVU
    exact PParabolic.IsSuperparabolic.restrict_open hv hV hVU
  · intro Ω hΩ u hu a
    exact PParabolic.IsSuperparabolic.translate_space_time hn p hp Ω hΩ u hu a

end PParabolic.IsSuperparabolic
