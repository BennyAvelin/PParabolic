/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.ContinuationObstacle
public import PParabolic.Capacity.CompactReductionWeak
import PParabolic.Supersolutions.Properties
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

open Set MeasureTheory Filter Wiener
open Wiener.Comparison
open scoped Topology ENNReal

namespace Wiener.Necessity

private theorem pParabolic_add_const_mmu1 {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D b T) u)
    (c : ℝ) :
    PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D b T)
      (fun z => u z + c) := by
  rcases hu with ⟨huC, huW⟩
  rcases huW with ⟨huLocal, G, hG, hEq⟩
  let u' : PParabolic.Space n × ℝ → ℝ := fun z => u z + c
  have hLocal' : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
      (PParabolic.spaceTimeCylinder D b T) u' := by
    refine ⟨huLocal.1.add aestronglyMeasurable_const, ?_⟩
    intro E hE a d had hcompact hsub
    have hEbound : Bornology.IsBounded E :=
      PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder had hcompact
    have henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a d u' G := by
      exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded hEbound
        (hG.2 E hE a d had hcompact hsub) c
    exact (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy p hE hEbound a d u'
      henergy.value_memLp.aestronglyMeasurable).mpr ⟨G, henergy⟩
  have hG' : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
      (PParabolic.spaceTimeCylinder D b T) u' G := by
    refine ⟨hG.1, ?_⟩
    intro E hE a d had hcompact hsub
    have hEbound : Bornology.IsBounded E :=
      PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder had hcompact
    exact PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded hEbound
      (hG.2 E hE a d had hcompact hsub) c
  have hEq' : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y in PParabolic.spaceTimeCylinder D b T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u' G φ y) = 0 := by
    intro φ
    have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
        (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D b T) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      rfl
    have hEqMeasure :
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0 := by
      rw [hmeasure]
      change (∫ y in PParabolic.spaceTimeCylinder D b T,
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) = 0
      exact hEq φ
    have hEqShift :
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u' G φ y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0 := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_add_const]
      exact hEqMeasure
    change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u' G φ y
      ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D b T)) = 0
    rw [← hmeasure]
    exact hEqShift
  exact ⟨huC.add continuousOn_const, hLocal', G, hG', hEq'⟩

private theorem superparabolic_add_const_mmu1 {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal} {c : ℝ}
    (hv : PParabolic.IsSuperparabolic p U v) :
    PParabolic.IsSuperparabolic p U (fun z => v z + (c : EReal)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hv.1.add' continuousOn_const.lowerSemicontinuousOn fun z hz =>
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot c))
        (Or.inl (hv.2.1 z hz))
  · intro z hz hbot
    have hiff := EReal.add_eq_bot_iff.mp hbot
    rcases hiff with h | h
    · exact hv.2.1 z hz h
    · exact EReal.coe_ne_bot c h
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    refine ⟨hz, ?_⟩
    intro htop
    have hcoe : ((v z).toReal : EReal) = v z :=
      EReal.coe_toReal hfinite (hv.2.1 z hz)
    have heq : v z + (c : EReal) = ((v z).toReal + c : ℝ) := by
      rw [EReal.coe_add, hcoe]
    change v z + (c : EReal) = ⊤ at htop
    rw [heq] at htop
    exact (EReal.coe_ne_top _) htop
  · intro a b s t hab hst hcl h hcont hpar hbd z hz
    let Q := PParabolic.Analysis.Comparison.comparisonBox a b s t
    have hpar' : PParabolic.IsPParabolic p
        (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox a b) s t)
        (fun y => h y-c) := by
      change PParabolic.IsPParabolic p Q h at hpar
      simpa only [Q, sub_eq_add_neg] using
        pParabolic_add_const_mmu1 hpar (-c)
    have hbd' : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
        ((h y-c : ℝ) : EReal) ≤ v y := by
      intro y hy
      have hyU := hcl
        (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy)
      by_cases hyTop : v y = ⊤
      · simp [hyTop]
      · have hyBot := hv.2.1 y hyU
        have hcoe : ((v y).toReal : EReal) = v y :=
          EReal.coe_toReal hyTop hyBot
        have hsum : v y + (c : EReal) = ((v y).toReal+c : ℝ) := by
          rw [EReal.coe_add, hcoe]
        have hbdCast : (h y : EReal) ≤ ((v y).toReal+c : ℝ) := by
          rw [EReal.coe_add, hcoe]
          exact hbd y hy
        have hbReal : h y ≤ (v y).toReal+c :=
          EReal.coe_le_coe_iff.mp hbdCast
        have hsub : h y-c ≤ (v y).toReal := by linarith
        have hcast : ((h y-c : ℝ) : EReal) ≤ ((v y).toReal : EReal) := by
          rw [EReal.coe_sub]
          exact EReal.coe_le_coe_iff.mpr hsub
        rw [hcoe] at hcast
        exact hcast
    have hinside := hv.2.2.2 a b s t hab hst hcl (fun y => h y-c)
      (hcont.sub continuousOn_const) hpar' hbd' z hz
    by_cases hzTop : v z = ⊤
    · simp [hzTop]
    · have hzBot := hv.2.1 z (hcl (subset_closure hz))
      have hcoe : ((v z).toReal : EReal) = v z := EReal.coe_toReal hzTop hzBot
      have hsum : v z + (c : EReal) = ((v z).toReal+c : ℝ) := by
        rw [EReal.coe_add, hcoe]
      have hinsideCast : ((h z-c : ℝ) : EReal) ≤ ((v z).toReal : EReal) := by
        rw [hcoe]
        exact hinside
      have hsub : h z-c ≤ (v z).toReal := EReal.coe_le_coe_iff.mp hinsideCast
      change (h z : EReal) ≤ v z + (c : EReal)
      rw [hsum]
      exact EReal.coe_le_coe_iff.mpr (by linarith)

/-- The outer-obstacle approximation argument combines obstacle inclusion with the
raw-reduction limit. The potential at each index is the canonical pointwise
balayage, identified from the continuous-obstacle theorem at that same index. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.continuous_obstacle_outer_limit_raw_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (_hK : IsCompact K)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ j, Continuous (ψ j) ∧ HasCompactSupport (ψ j) ∧
      tsupport (ψ j) ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b ∧
      (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧
      ∀ z ∈ K, ψ j z = a)
    (hdec : ∀ z, Antitone (fun j => ψ j z))
    (hnear : ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
      ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O)
    (hKΩ : K ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let ψK := K.indicator (fun _ => a)
    let P := fun j z => PParabolic.balayage p R b (ψ j) z
    (∀ j z, z ∈ Ω → P (j + 1) z ≤ P j z) ∧
    (∀ j z, z ∈ Ω → PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z ≤ P j z) ∧
    (∀ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψK, ∀ δ : ℝ, 0 < δ →
      ∃ N, ∀ j, N ≤ j → ∀ z ∈ Ω, P j z ≤ v.val z + (δ : EReal)) ∧
    (∀ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψK, ∀ δ : ℝ, 0 < δ →
      ∀ z ∈ Ω, (⨅ j, P j z) ≤ v.val z + (δ : EReal)) ∧
    (∀ z, z ∈ Ω → (⨅ j, P j z) = PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z) ∧
    (∀ j z, z ∈ Ω → (ψK z : EReal) ≤ P j z) ∧
    (∀ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψK, ∀ δ : ℝ, 0 < δ →
      let O := Ω ∩ {y | ((a - δ : ℝ) : EReal) < v.val y}
      IsOpen O ∧ K ⊆ O ∧ ∃ N, ∀ j, N ≤ j →
        tsupport (ψ j) ⊆ O ∧
        (∀ y ∈ tsupport (ψ j), (ψ j y : EReal) ≤ (a : EReal) ∧
          (a : EReal) < v.val y + (δ : EReal)) ∧
        (∀ y ∈ Ω, y ∉ tsupport (ψ j) → ψ j y = 0 ∧
          (0 : EReal) ≤ v.val y + (δ : EReal)) ∧
        (fun y => v.val y + (δ : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j)) := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let ψK : PParabolic.Space n × ℝ → ℝ := K.indicator (fun _ => a)
  let P : ℕ → PParabolic.Space n × ℝ → EReal :=
    fun j z => PParabolic.balayage p R b (ψ j) z
  have hΩ : IsOpen Ω := by
    change IsOpen (PParabolic.euclideanBall R ×ˢ Ioi b)
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hPotential (j : ℕ) : ∃ U : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Ici b) ∧
      PParabolic.IsSuperparabolic p Ω (fun z => (U z : EReal)) ∧
      (∀ z ∈ Ω, 0 ≤ U z ∧ U z ≤ a ∧ ψ j z ≤ U z) ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j),
        ∀ z ∈ Ω, (U z : EReal) ≤ v z) ∧
      ∀ z ∈ Ω,
        PParabolic.balayage p R b (ψ j) z = (U z : EReal) := by
    obtain ⟨U, hcont, _hweak, hrange, _hbottom, _hlateral, _htrace,
      _hcontact, _hoff, hsuper, hminimum, hred, _hinitial, _hlateralNear⟩ :=
        PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source
          hn p hp R b a hR ha.le (ψ j) (hψ j).1 (hψ j).2.1 (hψ j).2.2.1
          (fun z => (hψ j).2.2.2.1 z)
    refine ⟨U, hcont, hsuper, hrange, ?_, ?_⟩
    · intro v hv z hz
      exact hminimum v hv z hz
    · intro z hz
      change PParabolic.Analysis.Comparison.lowerRegularization Ω
        (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω (ψ j)) z = (U z : EReal)
      exact (hred z hz).2
  have hMonotone : ∀ j z, z ∈ Ω → P (j + 1) z ≤ P j z := by
    intro j z hz
    obtain ⟨U₁, _hcont₁, hsuper₁, hrange₁, hmin₁, hred₁⟩ := hPotential (j + 1)
    obtain ⟨U₀, _hcont₀, _hsuper₀, hrange₀, _hmin₀, hred₀⟩ := hPotential j
    have hmajor :
        (fun y => (U₀ y : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ (j + 1)) := by
      refine ⟨?_, ?_⟩
      · exact _hsuper₀
      · intro y hy
        refine ⟨EReal.coe_le_coe_iff.mpr (hrange₀ y hy).1, ?_⟩
        exact (EReal.coe_le_coe_iff.mpr (hdec y (Nat.le_succ j))).trans
          (EReal.coe_le_coe_iff.mpr (hrange₀ y hy).2.2)
    have hle := hmin₁ (fun y => (U₀ y : EReal)) hmajor z hz
    change PParabolic.balayage p R b (ψ (j + 1)) z ≤
      PParabolic.balayage p R b (ψ j) z
    rw [hred₁ z hz, hred₀ z hz]
    exact hle
  have hRawLower : ∀ j z, z ∈ Ω →
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z ≤ P j z := by
    intro j z hz
    obtain ⟨U, _hcont, hsuper, hrange, _hmin, hred⟩ := hPotential j
    have hmajor : (fun y => (U y : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψK := by
      refine ⟨hsuper, ?_⟩
      intro y hy
      refine ⟨EReal.coe_le_coe_iff.mpr (hrange y hy).1, ?_⟩
      by_cases hyK : y ∈ K
      · have hψK : ψK y = a := by simp [ψK, hyK]
        have hψjK : ψ j y = a := (hψ j).2.2.2.2 y hyK
        rw [hψK, ← hψjK]
        exact EReal.coe_le_coe_iff.mpr (hrange y hy).2.2
      · rw [show ψK y = 0 by simp [ψK, hyK]]
        exact EReal.coe_le_coe_iff.mpr (hrange y hy).1
    change (⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψK, v.val z) ≤
      PParabolic.balayage p R b (ψ j) z
    rw [hred z hz]
    exact iInf_le_of_le ⟨fun y => (U y : EReal), hmajor⟩ le_rfl
  have hPtail : ∀ (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψK)
      (δ : ℝ), 0 < δ → ∃ N, ∀ j, N ≤ j → ∀ z ∈ Ω,
        P j z ≤ v.val z + (δ : EReal) := by
    intro v δ hδ
    let O : Set (PParabolic.Space n × ℝ) :=
      Ω ∩ {y | ((a - δ : ℝ) : EReal) < v.val y}
    have hO : IsOpen O := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      have hstrict :
          {x | ((a - δ : ℝ) : EReal) < v.val x} ∈ 𝓝[Ω] y :=
        (lowerSemicontinuousWithinAt_iff.mp (v.property.1.1 y hy.1))
          ((a - δ : ℝ) : EReal) hy.2
      rw [hΩ.nhdsWithin_eq hy.1] at hstrict
      have hΩmem : Ω ∈ 𝓝 y := hΩ.mem_nhds hy.1
      have hOmem : O ∈ 𝓝 y := by
        filter_upwards [hstrict, hΩmem] with x hlt hx
        exact ⟨hx, hlt⟩
      exact hOmem
    have hKO : K ⊆ O := by
      intro y hyK
      have hyΩ := hKΩ hyK
      have hle : (a : EReal) ≤ v.val y := by
        simpa [ψK, hyK] using (v.property.2 y hyΩ).2
      exact ⟨hyΩ, (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hle⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hnear O hO hKO)
    refine ⟨N, ?_⟩
    intro j hj z hz
    obtain ⟨U, _hcont, hsuper, hrange, hminimum, hred⟩ := hPotential j
    have hshiftSuper : PParabolic.IsSuperparabolic p Ω
        (fun y => v.val y + (δ : EReal)) :=
      Wiener.Necessity.superparabolic_add_const_mmu1 (c := δ) v.property.1
    have hshiftMajor :
        (fun y => v.val y + (δ : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j) := by
      refine ⟨hshiftSuper, ?_⟩
      intro y hy
      have hvbounds := v.property.2 y hy
      refine ⟨add_nonneg hvbounds.1 (EReal.coe_le_coe_iff.mpr hδ.le), ?_⟩
      change (ψ j y : EReal) ≤ v.val y + (δ : EReal)
      by_cases hysupp : y ∈ tsupport (ψ j)
      · have hyO := hN j hj hysupp
        by_cases hyTop : v.val y = ⊤
        · simp [hyTop]
        · have hyBot := v.property.1.2.1 y hy
          have hycast : ((v.val y).toReal : EReal) = v.val y :=
            EReal.coe_toReal hyTop hyBot
          have hthresholdE : ((a - δ : ℝ) : EReal) <
              (((v.val y).toReal : ℝ) : EReal) := by
            rw [hycast]
            exact hyO.2
          have hthreshold : (a - δ) < (v.val y).toReal :=
            EReal.coe_lt_coe_iff.mp hthresholdE
          have hψbound : ψ j y ≤ a := ((hψ j).2.2.2.1 y).2
          have hreal : ψ j y ≤ (v.val y).toReal + δ := by
            linarith
          have hsum : v.val y + (δ : EReal) =
              ((v.val y).toReal + δ : ℝ) := by
            rw [EReal.coe_add, hycast]
          rw [hsum]
          exact EReal.coe_le_coe_iff.mpr hreal
      · have hzero : ψ j y = 0 := image_eq_zero_of_notMem_tsupport hysupp
        rw [hzero]
        exact add_nonneg hvbounds.1 (EReal.coe_le_coe_iff.mpr hδ.le)
    have hUle : ∀ y ∈ Ω, (U y : EReal) ≤ v.val y + (δ : EReal) := by
      intro y hy
      exact hminimum (fun x => v.val x + (δ : EReal)) hshiftMajor y hy
    have hPle : P j z ≤ v.val z + (δ : EReal) := by
      change PParabolic.balayage p R b (ψ j) z ≤ _
      rw [hred z hz]
      exact hUle z hz
    exact hPle
  have hWleShift : ∀ (v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψK)
      (δ : ℝ), 0 < δ → ∀ z ∈ Ω,
      (⨅ j, P j z) ≤ v.val z + (δ : EReal) := by
    intro v δ hδ z hz
    obtain ⟨N, hN⟩ := hPtail v δ hδ
    exact (iInf_le (fun j => P j z) N).trans (hN N le_rfl z hz)
  have hWleRaw : ∀ z ∈ Ω, (⨅ j, P j z) ≤
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z := by
    intro z hz
    change (⨅ j, P j z) ≤
      (⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψK, v.val z)
    apply le_iInf
    intro v
    apply le_of_not_gt
    intro hgt
    have htop : v.val z ≠ ⊤ := by
      intro heq
      have hfalse : (⊤ : EReal) < ⨅ j, P j z := by rw [← heq]; exact hgt
      exact (not_lt_of_ge le_top) hfalse
    have hbot : v.val z ≠ ⊥ := v.property.1.2.1 z hz
    have hvcast : ((v.val z).toReal : EReal) = v.val z :=
      EReal.coe_toReal htop hbot
    obtain ⟨c, hvc, hcW⟩ := EReal.exists_between_coe_real hgt
    have hvcReal : (v.val z).toReal < c := by
      apply EReal.coe_lt_coe_iff.mp
      rw [hvcast]
      exact hvc
    let δ : ℝ := (c - (v.val z).toReal) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hshift := hWleShift v δ hδ z hz
    have hsum : v.val z + (δ : EReal) = ((v.val z).toReal + δ : ℝ) := by
      rw [EReal.coe_add, hvcast]
    have hsmall : v.val z + (δ : EReal) < (c : EReal) := by
      rw [hsum]
      apply EReal.coe_lt_coe_iff.mpr
      dsimp [δ]
      linarith
    exact (not_lt_of_ge (hshift.trans hsmall.le)) hcW
  have hRawEq : ∀ z ∈ Ω, (⨅ j, P j z) = PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z := by
    intro z hz
    apply le_antisymm
    · exact hWleRaw z hz
    · apply le_iInf
      intro j
      exact hRawLower j z hz
  have hPointwiseMajor : ∀ j z, z ∈ Ω → (ψK z : EReal) ≤ P j z := by
    intro j z hz
    obtain ⟨U, _hc, _hs, hb, _hm, heq⟩ := hPotential j
    change (ψK z : EReal) ≤ PParabolic.balayage p R b (ψ j) z
    rw [heq z hz]
    by_cases hzK : z ∈ K
    · have hψ : ψ j z = a := (hψ j).2.2.2.2 z hzK
      have hk : ψK z = a := by simp [ψK, hzK]
      rw [hk, ← hψ]
      exact EReal.coe_le_coe_iff.mpr (hb z hz).2.2
    · have hk : ψK z = 0 := by simp [ψK, hzK]
      rw [hk]
      exact EReal.coe_le_coe_iff.mpr (hb z hz).1
  have hDetails : ∀ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψK, ∀ δ : ℝ, 0 < δ →
      let O := Ω ∩ {y | ((a - δ : ℝ) : EReal) < v.val y}
      IsOpen O ∧ K ⊆ O ∧ ∃ N, ∀ j, N ≤ j →
        tsupport (ψ j) ⊆ O ∧
        (∀ y ∈ tsupport (ψ j), (ψ j y : EReal) ≤ (a : EReal) ∧
          (a : EReal) < v.val y + (δ : EReal)) ∧
        (∀ y ∈ Ω, y ∉ tsupport (ψ j) → ψ j y = 0 ∧
          (0 : EReal) ≤ v.val y + (δ : EReal)) ∧
        (fun y => v.val y + (δ : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j) := by
    intro v δ hδ
    dsimp only
    let O : Set (PParabolic.Space n × ℝ) := Ω ∩ {y | ((a - δ : ℝ) : EReal) < v.val y}
    have hO : IsOpen O := by
      apply isOpen_iff_mem_nhds.mpr
      intro y hy
      have ht : {x | ((a - δ : ℝ) : EReal) < v.val x} ∈ 𝓝[Ω] y :=
        (lowerSemicontinuousWithinAt_iff.mp (v.property.1.1 y hy.1))
          ((a - δ : ℝ) : EReal) hy.2
      rw [hΩ.nhdsWithin_eq hy.1] at ht
      filter_upwards [ht, hΩ.mem_nhds hy.1] with x hx hxΩ
      exact ⟨hxΩ, hx⟩
    have hKO : K ⊆ O := by
      intro y hyK
      have hyΩ := hKΩ hyK
      have hv : (a : EReal) ≤ v.val y := by
        simpa [ψK, hyK] using (v.property.2 y hyΩ).2
      exact ⟨hyΩ, (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hv⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hnear O hO hKO)
    refine ⟨hO, hKO, N, ?_⟩
    intro j hj
    have hsupport : tsupport (ψ j) ⊆ O := hN j hj
    have hon : ∀ y ∈ tsupport (ψ j), (ψ j y : EReal) ≤ (a : EReal) ∧
        (a : EReal) < v.val y + (δ : EReal) := by
      intro y hy
      refine ⟨EReal.coe_le_coe_iff.mpr ((hψ j).2.2.2.1 y).2, ?_⟩
      have hyO := hsupport hy
      by_cases htop : v.val y = ⊤
      · simp [htop]
      · have hbot := v.property.1.2.1 y hyO.1
        have hcoe : ((v.val y).toReal : EReal) = v.val y := EReal.coe_toReal htop hbot
        have hlt : a - δ < (v.val y).toReal := by
          apply EReal.coe_lt_coe_iff.mp
          rw [hcoe]
          exact hyO.2
        have hsum : v.val y + (δ : EReal) = ((v.val y).toReal + δ : ℝ) := by
          rw [EReal.coe_add, hcoe]
        rw [hsum]
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have hout : ∀ y ∈ Ω, y ∉ tsupport (ψ j) → ψ j y = 0 ∧
        (0 : EReal) ≤ v.val y + (δ : EReal) := by
      intro y hy hnot
      exact ⟨image_eq_zero_of_notMem_tsupport hnot,
        add_nonneg (v.property.2 y hy).1 (EReal.coe_le_coe_iff.mpr hδ.le)⟩
    have hmajor : (fun y => v.val y + (δ : EReal)) ∈
        PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω (ψ j) := by
      refine ⟨Wiener.Necessity.superparabolic_add_const_mmu1 (c := δ) v.property.1, ?_⟩
      intro y hy
      have hnonneg : (0 : EReal) ≤ v.val y + (δ : EReal) :=
        add_nonneg (v.property.2 y hy).1 (EReal.coe_le_coe_iff.mpr hδ.le)
      refine ⟨hnonneg, ?_⟩
      by_cases hs : y ∈ tsupport (ψ j)
      · exact (hon y hs).1.trans (hon y hs).2.le
      · rw [(hout y hy hs).1]
        exact hnonneg
    exact ⟨hsupport, hon, hout, hmajor⟩
  exact ⟨hMonotone, hRawLower, hPtail, hWleShift, hRawEq, hPointwiseMajor, hDetails⟩

end Wiener.Necessity
