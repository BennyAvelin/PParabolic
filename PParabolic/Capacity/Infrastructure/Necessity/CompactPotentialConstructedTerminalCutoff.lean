/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.CompactPotentialForwardSmoothCutoffIdentity
import PParabolic.Analysis.SmoothCompactCutoff
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped ENNReal Topology
namespace Wiener.Necessity

/-- There is a smooth unit transition density on (0,1), bounded by two. -/
private theorem exists_smooth_unit_transition_density :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ Ioo 0 1 ∧ (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 2) ∧
      (∫ t in (0:ℝ)..1, ρ t) = 1 := by
  obtain ⟨η,hη,hηc,hηs,hη01,hηnear⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    (K := Icc (1/4:ℝ) (3/4)) (U := Ioo (0:ℝ) 1) isCompact_Icc isOpen_Ioo (by
      intro x hx; constructor <;> linarith [hx.1,hx.2])
  have hηone : ∀ x ∈ Icc (1/4:ℝ) (3/4), η x = 1 :=
    fun x hx => (subset_of_mem_nhdsSet hηnear) hx
  let m : ℝ := ∫ t in (0:ℝ)..1, η t
  have hI : (1/2:ℝ) ≤ m := by
    have hsub : Icc (1/4:ℝ) (3/4) ⊆ Ioc (0:ℝ) 1 := by
      intro x hx; constructor <;> linarith [hx.1,hx.2]
    have hηint : IntegrableOn η (Ioc (0:ℝ) 1) := (hη.continuous.integrable_of_hasCompactSupport hηc).restrict
    have hmono := setIntegral_mono_set (s := Icc (1/4:ℝ) (3/4)) (t := Ioc (0:ℝ) 1) hηint
      (Filter.Eventually.of_forall fun x => (hη01 x).1) (Filter.Eventually.of_forall fun x hx => hsub hx)
    have hone : (∫ x in Icc (1/4:ℝ) (3/4), η x) = 1/2 := by
      rw [setIntegral_congr_fun measurableSet_Icc (fun x hx => hηone x hx)]
      simp [measureReal_def, Real.volume_Icc]
      norm_num
    rw [hone] at hmono
    simpa only [m,intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)] using hmono
  have hm : 0 < m := by linarith
  refine ⟨fun t => m⁻¹ * η t, ?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul hη
  · exact hηc.mul_left
  · exact tsupport_mul_subset_right.trans hηs
  · intro t
    have hpos : 0 ≤ m⁻¹ := inv_nonneg.mpr hm.le
    constructor
    · exact mul_nonneg hpos (hη01 t).1
    · have hmul := mul_le_mul_of_nonneg_left (hη01 t).2 hpos
      have hinv : m⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hm).2 (by linarith)
      nlinarith
  · rw [intervalIntegral.integral_const_mul]
    change m⁻¹ * m = 1
    exact inv_mul_cancel₀ (ne_of_gt hm)

end Wiener.Necessity

namespace Wiener.Necessity

/-- A literal translated primitive of a smooth unit density supplies the
required smooth one-unit terminal cutoffs. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.exists_smooth_terminal_cutoff_family :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ Ioo 0 1 ∧ (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 2) ∧
      (∫ t in (0:ℝ)..1, ρ t) = 1 ∧
    ∃ chi : ℝ → ℝ → ℝ, chi = (fun T t => 1 - ∫ u in (0:ℝ)..(t-T), ρ u) ∧
      (∀ T, ContDiff ℝ (⊤ : ℕ∞) (chi T)) ∧
      (∀ T t, t ≤ T → chi T t = 1) ∧
      (∀ T t, T+1 ≤ t → chi T t = 0) ∧
      (∀ T t, |deriv (chi T) t| ≤ 2) := by
  obtain ⟨ρ,hρ,hρc,hρs,hρbound,hρmass⟩ := Wiener.Necessity.exists_smooth_unit_transition_density
  let F : ℝ → ℝ := fun x => ∫ u in (0:ℝ)..x, ρ u
  have hder (x : ℝ) : HasDerivAt F (ρ x) x :=
    ((hρ.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt)
  have hFdiff : Differentiable ℝ F := fun x => (hder x).differentiableAt
  have hFder : deriv F = ρ := funext fun x => (hder x).deriv
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := by
    have hh := (contDiff_succ_iff_deriv (𝕜 := ℝ) (n := (⊤ : ℕ∞)) (f := F)).2
      ⟨hFdiff, by simp, by simpa only [hFder] using hρ⟩
    simpa using hh
  have hzero (x : ℝ) (hx : x ≤ 0) : F x = 0 := by
    dsimp only [F]
    rw [intervalIntegral.integral_of_ge hx]
    have hh : (∫ u in Ioc x (0:ℝ), ρ u) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      apply image_eq_zero_of_notMem_tsupport
      intro hus
      have hu' := hρs hus
      linarith [hu.2,hu'.1]
    rw [hh,neg_zero]
  have hone (x : ℝ) (hx : 1 ≤ x) : F x = 1 := by
    have hh : (∫ u in (1:ℝ)..x, ρ u) = 0 := by
      rw [intervalIntegral.integral_of_le hx]
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      apply image_eq_zero_of_notMem_tsupport
      intro hus
      have hu' := hρs hus
      linarith [hu.1,hu'.2]
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (hρ.continuous.intervalIntegrable (μ := volume) 0 1) (hρ.continuous.intervalIntegrable (μ := volume) 1 x)
    dsimp only [F]
    rw [hρmass,hh,add_zero] at hsum
    exact hsum.symm
  let chi : ℝ → ℝ → ℝ := fun T t => 1-F (t-T)
  refine ⟨ρ,hρ,hρc,hρs,hρbound,hρmass,chi,rfl,?_,?_,?_,?_⟩
  · intro T
    exact contDiff_const.sub (hF.comp (contDiff_id.sub contDiff_const))
  · intro T t ht
    change 1-F (t-T)=1
    rw [hzero (t-T) (by linarith),sub_zero]
  · intro T t ht
    change 1-F (t-T)=0
    rw [hone (t-T) (by linarith),sub_self]
  · intro T t
    have hh : HasDerivAt (chi T) (-ρ (t-T)) t := by
      have h := (hder (t-T)).comp t ((hasDerivAt_id t).sub_const T)
      simpa only [chi,Pi.sub_apply,Function.comp_apply,id_eq,mul_one,zero_sub] using!
        (hasDerivAt_const t (1:ℝ)).sub h
    rw [hh.deriv,abs_neg,abs_of_nonneg (hρbound (t-T)).1]
    exact (hρbound (t-T)).2

end Wiener.Necessity

namespace Wiener.Necessity

private theorem compact_potential_forward_source_constructed_cutoff_identity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (d : PParabolic.CapacityDatum n) (lambda : ℝ) (hlambda : 0 < lambda ∧ lambda ≤ 1)
    {τ : ℝ} (hτ : 0 < τ)
    (N : ℕ) (x0 : Fin N → PParabolic.Space n) (r s T : Fin N → ℝ)
    (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j)))
    :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ ∧ HasCompactSupport ρ ∧
      tsupport ρ ⊆ Ioo 0 1 ∧ (∀ t, 0 ≤ ρ t ∧ ρ t ≤ 2) ∧
      (∫ t in (0:ℝ)..1, ρ t) = 1 ∧
    ∃ chi : ℝ → ℝ → ℝ, chi = (fun T t => 1 - ∫ u in (0:ℝ)..(t-T), ρ u) ∧
      (∀ T, ContDiff ℝ (⊤ : ℕ∞) (chi T)) ∧
      (∀ T t, t ≤ T → chi T t = 1) ∧
      (∀ T t, T+1 ≤ t → chi T t = 0) ∧
      (∀ T t, |deriv (chi T) t| ≤ 2) ∧
    let dOne : PParabolic.CapacityDatum n := {d with height := 1, height_pos := by norm_num}
    let dLambda : PParabolic.CapacityDatum n := {d with height := lambda, height_pos := hlambda.1}
    let q : PParabolic.Space n × ℝ → ℝ := fun z =>
      lambda * (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dOne) z).toReal -
        (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle dLambda) z).toReal
    let v : PParabolic.Space n × ℝ → ℝ := fun z =>
      τ⁻¹ * ∫ s in Ioi z.2, q (z.1,s) * Real.exp ((z.2-s)/τ)
    let B : Set (PParabolic.Space n) := PParabolic.euclideanBall d.radius
    let J : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo d.bottom c, q z * ((v z-q z)/τ)
    let H : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo d.bottom c, v z * ((v z-q z)/τ)
    let S : ℝ → ℝ := fun c => ∫ z in B ×ˢ Ioo d.bottom c, τ⁻¹ * (q z-v z)^2
    let E : ℝ → ℝ := fun T => ∫ z in B ×ˢ Ioo T (T+1),
      (chi T z.2-1) * (q z * ((v z-q z)/τ))
    let K : ℝ → ℝ := fun T => ∫ z in B ×ˢ Ioo d.bottom (T+1),
      chi T z.2 * (q z * ((v z-q z)/τ))
    (∀ T > d.bottom,
      Integrable (fun z => chi T z.2 * (q z * ((v z-q z)/τ)))
        (volume.restrict (B ×ˢ Ioo d.bottom (T+1))) ∧
      Integrable (fun z => (chi T z.2-1) * (q z * ((v z-q z)/τ)))
        (volume.restrict (B ×ˢ Ioo T (T+1))) ∧
      Integrable (fun z => deriv (chi T) z.2 * (v z)^2)
        (volume.restrict (B ×ˢ Ioo T (T+1)))) ∧
    (∀ T > d.bottom, K T = J (T+1) + E T) ∧
    Tendsto E atTop (𝓝 0) ∧
    Tendsto (fun T => ∫ z in B ×ˢ Ioo T (T+1),
      deriv (chi T) z.2 * (v z)^2) atTop (𝓝 0) ∧
    (∀ c : ℝ, Integrable (fun z => q z * ((v z-q z)/τ))
      (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧
      Integrable (fun z => v z * ((v z-q z)/τ))
        (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧
      Integrable (fun z => τ⁻¹ * (q z-v z)^2)
        (volume.restrict (B ×ˢ Ioo d.bottom c)) ∧ J c = H c-S c) ∧
    (∀ᵐ x ∂volume.restrict B, ∀ᵐ t ∂volume.restrict (Ioi d.bottom),
      HasDerivAt (fun t => v (x,t)) ((v (x,t)-q (x,t))/τ) t) ∧
    (∀ a c : ℝ, d.bottom < a → a < c →
      (∫ z in B ×ˢ Ioo a c, v z * ((v z-q z)/τ)) =
        ∫ x in B, ((v (x,c))^2-(v (x,a))^2)/2) ∧
    ∃ A : ℝ, ∃ D : EReal,
      Tendsto H atTop (𝓝 A) ∧
      (∃ a : ℝ, d.bottom < a ∧ A = -(∫ x in B, (v (x,a))^2)/2 +
        ∫ z in B ×ˢ Ioc d.bottom a, τ⁻¹ * (q z-v z)^2) ∧
      Tendsto (fun c => ∫ x in B, (v (x,c))^2) atTop (𝓝 0) ∧
      Monotone S ∧ Tendsto (fun c => (S c : EReal)) atTop (𝓝 D) ∧
      Tendsto (fun c => (J c : EReal)) atTop (𝓝 ((A : EReal)-D)) ∧
      Tendsto (fun T => (K T : EReal)) atTop (𝓝 ((A : EReal)-D)) ∧
      (A : EReal)-D ≤ 0 := by
  obtain ⟨ρ,hρ,hρc,hρs,hρb,hρm,chi,hshape,hchi,hleft,hright,hder⟩ :=
    PParabolic.Capacity.Internal.Necessity.exists_smooth_terminal_cutoff_family
  refine ⟨ρ,hρ,hρc,hρs,hρb,hρm,chi,hshape,hchi,hleft,hright,hder,?_⟩
  exact PParabolic.Capacity.Internal.Necessity.compact_potential_forward_source_smooth_cutoff_identity hn p hp d lambda hlambda hτ
    N x0 r s T hr hst hK chi hchi hleft hright hder

end Wiener.Necessity
