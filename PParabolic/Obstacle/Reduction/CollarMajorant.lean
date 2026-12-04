/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Elliptic.Barriers.SingularRadialProfile
public import PParabolic.Supersolutions.Classes
public import PParabolic.Supersolutions.Explicit.MonotoneTime
import PParabolic.Analysis.Geometry.ComparisonGeometry
import PParabolic.Supersolutions.Explicit.StationaryRadialBarrier
import PParabolic.Supersolutions.Properties

/-! Continuous globally superparabolic collars built from stationary radial barriers. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set
open scoped Topology

namespace PParabolic.Supersolutions.Comparison

private theorem global_collar_bottom {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (b₀ : ℝ) (hb₀ : ∀ y ∈ K, b₀ < y.2) :
    ∃ b₁ : ℝ, b₀ < b₁ ∧
      (K.Nonempty → (∃ y ∈ K, y.2 = b₁) ∧ ∀ y ∈ K, b₁ ≤ y.2) ∧
      (¬ K.Nonempty → b₁ = b₀ + 1) := by
  by_cases hne : K.Nonempty
  · obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
    refine ⟨y₀.2, hb₀ y₀ hy₀, ?_, ?_⟩
    · intro _
      exact ⟨⟨y₀, hy₀, rfl⟩, hmin⟩
    · intro h
      exact (h hne).elim
  · refine ⟨b₀ + 1, by linarith, ?_, ?_⟩
    · intro h
      exact (hne h).elim
    · intro _
      rfl

/-- selects one continuous globally superparabolic collar before any tail tolerance or finite
reference is chosen. It links the enclosing radius, radial amplitude, minimum obstacle time,
clipped ramp, and their pointwise minimum in one package. -/
theorem exists_global_collar_majorant {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hp : PParabolic.IsWienerExponent n p)
    (hp₂ : p.val < 2) (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (a : ℝ) (ha : 0 < a) (b₀ : ℝ) (hb₀ : ∀ y ∈ K, b₀ < y.2) :
    ∃ (r₀ bStar tStar b₁ A : ℝ)
      (W : PParabolic.Space n → ℝ) (g : ℝ → ℝ)
      (H : PParabolic.Space n × ℝ → EReal),
      (0 < r₀ ∧ ∀ y ∈ K ∪ {(0 : PParabolic.Space n × ℝ)},
        PParabolic.spatialLength y.1 < r₀ ∧ bStar < y.2 ∧ y.2 < tStar) ∧
      (b₀ < b₁ ∧
        (K.Nonempty → (∃ y ∈ K, y.2 = b₁) ∧ ∀ y ∈ K, b₁ ≤ y.2) ∧
        (¬ K.Nonempty → b₁ = b₀ + 1)) ∧
      A = a * (1 + r₀ ^ PParabolic.Exponent.conjugate p) ^ PParabolic.Elliptic.singularRadialDecayExponent n p ∧
      (∀ x, W x = PParabolic.Elliptic.singularRadialProfile p A x) ∧
      (∀ t, g t = PParabolic.Supersolutions.Comparison.clippedAffineTimeRamp a b₀ b₁ t) ∧
      (∀ z, H z = min (W z.1 : EReal) (g z.2 : EReal)) ∧
      Continuous H ∧
      PParabolic.IsSuperparabolic p Set.univ H ∧
      (∀ z, (0 : EReal) ≤ H z ∧ H z ≤ (a : EReal)) ∧
      (∀ y ∈ K, H y = (a : EReal)) ∧
      (∀ z, z.2 ≤ b₀ → H z = 0) ∧
      (∀ z, H z ≤ (W z.1 : EReal)) := by
  obtain ⟨r₀, bStar, tStar, hr₀, hencl⟩ :=
    PParabolic.Analysis.Comparison.exists_spatial_and_time_bounds_of_isCompact K hK (0 : PParabolic.Space n × ℝ)
  obtain ⟨b₁, hb₁, hb₁min, hb₁empty⟩ :=
    global_collar_bottom K hK b₀ hb₀
  let A : ℝ := a * (1 + r₀ ^ PParabolic.Exponent.conjugate p) ^ PParabolic.Elliptic.singularRadialDecayExponent n p
  let W : PParabolic.Space n → ℝ := PParabolic.Elliptic.singularRadialProfile p A
  let g : ℝ → ℝ := PParabolic.Supersolutions.Comparison.clippedAffineTimeRamp a b₀ b₁
  let H : PParabolic.Space n × ℝ → EReal :=
    fun z => min (W z.1 : EReal) (g z.2 : EReal)
  have hbase : 0 < 1 + r₀ ^ PParabolic.Exponent.conjugate p := by
    have hpow : 0 ≤ r₀ ^ PParabolic.Exponent.conjugate p := Real.rpow_nonneg hr₀.le _
    linarith
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos ha (Real.rpow_pos_of_pos hbase _)
  have hdecay := PParabolic.Elliptic.eventually_singularRadialProfile_le hn p hp₂ r₀ a hr₀ ha
  have hWlower : ∀ x : PParabolic.Space n,
      PParabolic.spatialLength x ≤ r₀ → W x ≥ a := by
    intro x hx
    change PParabolic.Elliptic.singularRadialProfile p A x ≥ a
    exact hdecay.1 x hx
  obtain ⟨_, _, hWcontDiff, _, _⟩ := PParabolic.Elliptic.singularRadialProfile_gradient_and_contDiff hn p hp₂ A hA
  have hWcont : Continuous W := by
    dsimp [W]
    exact hWcontDiff.continuous
  have hramp := PParabolic.Supersolutions.Comparison.clippedAffineTimeRamp_properties (n := n) p a b₀ b₁ ha hb₁
  have hWsuper : PParabolic.IsSuperparabolic p Set.univ
      (fun z => (W z.1 : EReal)) := by
    simpa [W, PParabolic.Elliptic.stationarySingularRadialProfile, Function.comp_apply] using
      PParabolic.Supersolutions.Comparison.isSuperparabolic_stationarySingularRadialProfile hn p hp₂ A hA
  have hHsuper : PParabolic.IsSuperparabolic p Set.univ H := by
    simpa only [H] using hWsuper.min hramp.2.2.2.2.2
  have hWcontE : Continuous (fun z : PParabolic.Space n × ℝ =>
      (W z.1 : EReal)) :=
    continuous_coe_real_ereal.comp (hWcont.comp continuous_fst)
  have hgcontE : Continuous (fun z : PParabolic.Space n × ℝ =>
      (g z.2 : EReal)) :=
    continuous_coe_real_ereal.comp (hramp.1.comp continuous_snd)
  have hHcont : Continuous H := by
    simpa only [H] using hWcontE.min hgcontE
  refine ⟨r₀, bStar, tStar, b₁, A, W, g, H, ?_⟩
  refine ⟨⟨hr₀, hencl⟩, ⟨hb₁, hb₁min, hb₁empty⟩, rfl, ?_, ?_, ?_, hHcont,
    hHsuper, ?_, ?_, ?_, ?_⟩
  · intro x
    rfl
  · intro t
    rfl
  · intro z
    rfl
  · intro z
    constructor
    · have hWnonneg : (0 : EReal) ≤ (W z.1 : EReal) := by
        have hpos := (PParabolic.Elliptic.singularRadialProfile_properties hn p hp₂ A hA).2.2.2.2.2.2.2.1 z.1
        exact_mod_cast (le_of_lt (by simpa only [W] using hpos))
      have hgnonneg : (0 : EReal) ≤ (g z.2 : EReal) := by
        exact_mod_cast (hramp.2.2.1 z.2).1
      exact le_min hWnonneg hgnonneg
    · have hgbound : (g z.2 : EReal) ≤ (a : EReal) := by
        exact_mod_cast (hramp.2.2.1 z.2).2
      exact (min_le_right _ _).trans hgbound
  · intro y hy
    have hspace : PParabolic.spatialLength y.1 ≤ r₀ :=
      (hencl y (Or.inl hy)).1.le
    have hW : (a : EReal) ≤ (W y.1 : EReal) := by
      exact_mod_cast hWlower y.1 hspace
    have hg : (g y.2 : EReal) = (a : EReal) := by
      exact_mod_cast (hramp.2.2.2.2.1 y.2 ((hb₁min ⟨y, hy⟩).2 y hy))
    change min (W y.1 : EReal) (g y.2 : EReal) = (a : EReal)
    rw [hg]
    exact min_eq_right hW
  · intro z hz
    have hg : g z.2 = 0 := hramp.2.2.2.1 z.2 hz
    have hWnonneg : (0 : EReal) ≤ (W z.1 : EReal) := by
      have hpos := (PParabolic.Elliptic.singularRadialProfile_properties hn p hp₂ A hA).2.2.2.2.2.2.2.1 z.1
      exact_mod_cast (le_of_lt (by simpa only [W] using hpos))
    change min (W z.1 : EReal) (g z.2 : EReal) = 0
    rw [hg]
    exact min_eq_right hWnonneg
  · intro z
    exact min_le_left _ _

/-- the selected global majorant has one spatial tail radius for each tolerance, uniform over all
later ball radii, earlier bottoms, and points outside the continuation. Continuity turns the
pointwise exterior bound into a common strict sublevel neighborhood. -/
theorem exists_collar_majorant_on_reference {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (hp₂ : p.val < 2) (K : Set (PParabolic.Space n × ℝ))
    (hK : IsCompact K) (a : ℝ) (ha : 0 < a) (b₀ : ℝ)
    (hb₀ : ∀ y ∈ K, b₀ < y.2) :
    ∃ (r₀ bStar tStar b₁ A : ℝ)
      (W : PParabolic.Space n → ℝ) (g : ℝ → ℝ)
      (H : PParabolic.Space n × ℝ → EReal),
      (0 < r₀ ∧ ∀ y ∈ K ∪ {(0 : PParabolic.Space n × ℝ)},
        PParabolic.spatialLength y.1 < r₀ ∧ bStar < y.2 ∧ y.2 < tStar) ∧
      (b₀ < b₁ ∧
        (K.Nonempty → (∃ y ∈ K, y.2 = b₁) ∧ ∀ y ∈ K, b₁ ≤ y.2) ∧
        (¬ K.Nonempty → b₁ = b₀ + 1)) ∧
      A = a * (1 + r₀ ^ PParabolic.Exponent.conjugate p) ^ PParabolic.Elliptic.singularRadialDecayExponent n p ∧
      (∀ x, W x = PParabolic.Elliptic.singularRadialProfile p A x) ∧
      (∀ t, g t = PParabolic.Supersolutions.Comparison.clippedAffineTimeRamp a b₀ b₁ t) ∧
      (∀ z, H z = min (W z.1 : EReal) (g z.2 : EReal)) ∧
      Continuous H ∧
      PParabolic.IsSuperparabolic p Set.univ H ∧
      (∀ z, (0 : EReal) ≤ H z ∧ H z ≤ (a : EReal)) ∧
      (∀ y ∈ K, H y = (a : EReal)) ∧
      (∀ z, z.2 ≤ b₀ → H z = 0) ∧
      (∀ z, H z ≤ (W z.1 : EReal)) ∧
      (∀ δ : ℝ, 0 < δ → ∃ Rδ : ℝ, 0 < Rδ ∧
        ∀ (R b : ℝ), Rδ ≤ R → b ≤ b₀ →
          ∀ z : PParabolic.Space n × ℝ,
            z ∉ (PParabolic.euclideanBall R ×ˢ Ioi b) →
              ∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧ z ∈ U ∧
                ∀ y ∈ U, H y < (δ : EReal)) := by
  obtain ⟨r₀, bStar, tStar, b₁, A, W, g, H,
      ⟨hencl, hb₁, hA, hW, hg, hHform, hHcont, hHsuper,
        hHbounds, hHK, hHbefore, hHW⟩⟩ :=
    exists_global_collar_majorant hn p hp hp₂ K hK a ha b₀ hb₀
  have hdecay := PParabolic.Elliptic.eventually_singularRadialProfile_le hn p hp₂ r₀ a hencl.1 ha
  refine ⟨r₀, bStar, tStar, b₁, A, W, g, H,
    hencl, hb₁, hA, hW, hg, hHform, hHcont, hHsuper, hHbounds, hHK,
    hHbefore, hHW, ?_⟩
  intro δ hδ
  obtain ⟨Rδ, hRδ, htail⟩ := hdecay.2 δ hδ
  have htailA : ∀ x : PParabolic.Space n,
      Rδ ≤ PParabolic.spatialLength x →
        PParabolic.Elliptic.singularRadialProfile p A x ≤ δ / 2 := by
    simpa only [← hA] using htail
  refine ⟨Rδ, hRδ, ?_⟩
  intro R b hR hb z hzout
  change ¬ (z.1 ∈ PParabolic.euclideanBall R ∧ z.2 ∈ Ioi b) at hzout
  have hsmall : H z < (δ : EReal) := by
    by_cases hball : z.1 ∈ PParabolic.euclideanBall R
    · have htime : z.2 ≤ b := by
        by_contra htime
        exact hzout ⟨hball, lt_of_not_ge htime⟩
      have hbefore : z.2 ≤ b₀ := htime.trans hb
      rw [hHbefore z hbefore]
      exact EReal.coe_lt_coe_iff.mpr hδ
    · have hrad : R ≤ PParabolic.spatialLength z.1 := by
        change ¬ PParabolic.spatialLength z.1 < R at hball
        exact le_of_not_gt hball
      have hWsmall : W z.1 ≤ δ / 2 :=
        (hW z.1).symm ▸ htailA z.1 (le_trans hR hrad)
      have hHsmall : H z ≤ (δ / 2 : EReal) := by
        calc
          H z ≤ (W z.1 : EReal) := hHW z
          _ ≤ (δ / 2 : EReal) := EReal.coe_le_coe_iff.mpr hWsmall
      exact hHsmall.trans_lt
        (EReal.coe_lt_coe_iff.mpr (half_lt_self hδ))
  let U : Set (PParabolic.Space n × ℝ) := H ⁻¹' Iio (δ : EReal)
  refine ⟨U, ?_, ?_, ?_⟩
  · dsimp [U]
    exact isOpen_Iio.preimage hHcont
  · exact hsmall
  · intro y hy
    exact hy

end PParabolic.Supersolutions.Comparison

end
