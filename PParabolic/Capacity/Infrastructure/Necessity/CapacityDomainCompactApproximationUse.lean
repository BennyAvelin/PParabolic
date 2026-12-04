/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.ReductionAndPenaltyConvergence
public import PParabolic.Capacity.DecreasingCompactCutoffs
public import PParabolic.Capacity.WholeSpace.WholeSpaceCompactApproximationOuterLimitUse
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

open Filter MeasureTheory Set Wiener
open scoped ENNReal Topology

namespace Wiener.Necessity

/-- Construct decreasing compact neighborhoods and smooth outer obstacles in
the smaller cylinder, then obtain the limit for the resulting obstacle family. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.nproof_capacity_domain_compact_approximation_use_site_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpStanding :
      (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R₀ R₁ b₀ c₀ b₁ c₁ a : ℝ)
    (_hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (_hb₀c₀ : b₀ < c₀) (hb₁c₁ : b₁ < c₁) (ha : 0 < a)
    (hQ₀₁ : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R₀) b₀ c₀ ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R₁) b₁ c₁)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ₀ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R₀) b₀ c₀) :
    let Q₀ := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R₀) b₀ c₀
    ∃ Kℓ : ℕ → Set (PParabolic.Space n × ℝ),
    ∃ ψℓ : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ ℓ, IsCompact (Kℓ ℓ)) ∧
      (∀ ℓ, K ⊆ interior (Kℓ ℓ)) ∧
      Antitone Kℓ ∧
      (⋂ ℓ, Kℓ ℓ) = K ∧
      (∀ ℓ, Kℓ ℓ ⊆ Q₀) ∧
      (∀ ℓ, ContDiff ℝ (⊤ : ℕ∞) (ψℓ ℓ)) ∧
      (∀ ℓ, tsupport (ψℓ ℓ) ⊆ Kℓ ℓ) ∧
      (∀ ℓ z, 0 ≤ ψℓ ℓ z ∧ ψℓ ℓ z ≤ a) ∧
      (∀ ℓ, ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ z ∈ V, ψℓ ℓ z = a) ∧
      (∀ ℓ, let Q : Set (PParabolic.Space n × ℝ) :=
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R₁) b₁ (c₁ + 1);
        ∃ (U : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
          (μ : Measure Q) (ν : ℕ → Measure Q)
          (v : ℕ → PParabolic.Space n × ℝ → ℝ),
          ContinuousOn U (closure (PParabolic.euclideanBall R₁) ×ˢ Icc b₁ (c₁ + 1)) ∧
          (∀ z ∈ Q, PParabolic.boundedBalayage p Q (ψℓ ℓ) a z = (U z : EReal)) ∧
          (∀ᵐ z ∂volume.restrict Q,
            PParabolic.boundedBalayage p Q (ψℓ ℓ) a z =
              PParabolic.Obstacle.Comparison.boundedPointwiseReduction p Q (ψℓ ℓ) a z) ∧
          (∀ z ∈ Q,
            PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψℓ ℓ) z = (U z : EReal) ∧
            PParabolic.Analysis.Comparison.lowerRegularization Q
              (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q (ψℓ ℓ)) z = (U z : EReal)) ∧
          (fun z => sSup (Set.range (fun j => v j z))) =ᵐ[volume.restrict Q] U ∧
          PParabolic.IsWeakSupersolutionWith p Q U H ∧
          IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ)
              (volume.restrict Q) ∧
            Integrable (fun z : Q => φ.val z.val) μ ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ z
              ∂volume.restrict Q) = ∫ z : Q, φ.val z.val ∂μ) ∧
          (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            (∫ y, ((j + 1 : ℕ) : ℝ) *
              max ((ψℓ ℓ) y - max (v j y) 0) 0 * φ.val y
              ∂volume.restrict Q) = ∫ z : Q, φ.val z.val ∂ν j) ∧
          (∀ j, (ν j).support ⊆
            {z : Q | z.val ∈ tsupport (ψℓ ℓ)}) ∧
          μ.support ⊆ {z : Q | z.val ∈ tsupport (ψℓ ℓ)} ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Tendsto (fun j => ∫ z : Q, φ.val z.val ∂ν j) atTop
              (𝓝 (∫ z : Q, φ.val z.val ∂μ))) ∧
          Tendsto (fun j => (ν j) Set.univ) atTop (𝓝 (μ Set.univ))) ∧
      (∀ ℓ z, ψℓ (ℓ + 1) z ≤ ψℓ ℓ z) ∧
      (∀ O, IsOpen O → K ⊆ O → ∃ N, ∀ j, N ≤ j → tsupport (ψℓ j) ⊆ O) ∧
      (let Ω := PParabolic.Analysis.Comparison.continuationCylinder R₁ b₁
       let ψK := K.indicator (fun _ => a)
       let P := fun ℓ z => PParabolic.balayage p R₁ b₁ (ψℓ ℓ) z
       let d : PParabolic.CapacityDatum n :=
         { radius := R₁
           bottom := b₁
           top := c₁
           height := a
           compactSet := K
           radius_pos := hR₁
           bottom_lt_top := hb₁c₁
           height_pos := ha
           isCompact := hK
           subset := fun _ hz => hQ₀₁ (hKQ₀ hz) }
       ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
           (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω)
           (μSource : Measure Ω),
         (∀ ℓ z, z ∈ Ω → P ℓ z = (U ℓ z : EReal)) ∧
         (∀ ℓ z, z ∈ Ω → P (ℓ + 1) z ≤ P ℓ z) ∧
         (∀ z ∈ Ω, Tendsto (fun ℓ => P ℓ z) atTop
           (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψK z))) ∧
         (∀ᵐ z ∂volume.restrict Ω,
           Tendsto (fun ℓ => P ℓ z) atTop
             (𝓝 (PParabolic.balayage p R₁ b₁ ψK z))) ∧
         (∀ ℓ, PParabolic.IsWeakSupersolutionWith p Ω (U ℓ) (G ℓ)) ∧
         (∀ ℓ, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
           Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U ℓ) (G ℓ) φ.val)
             (volume.restrict Ω) ∧
           Integrable (fun z : Ω => φ.val z.val) (ν ℓ) ∧
           (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U ℓ) (G ℓ) φ.val z
             ∂volume.restrict Ω) = ∫ z : Ω, φ.val z.val ∂ν ℓ) ∧
         (∀ ℓ, (ν ℓ).support ⊆ {z : Ω | z.val ∈ Kℓ 0}) ∧
         (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
           Tendsto (fun ℓ => ∫ z : Ω, φ.val z.val ∂ν ℓ) atTop
             (𝓝 (∫ z : Ω, φ.val z.val ∂μSource))) ∧
         IsLocallyFiniteMeasure μSource ∧ Measure.Regular μSource ∧
         (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
           Integrable
             (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
               (fun z => (PParabolic.balayage p R₁ b₁ ψK z).toReal)
               H φ.val) (volume.restrict Ω) ∧
           Integrable (fun z : Ω => φ.val z.val) μSource ∧
           (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
             (fun z => (PParabolic.balayage p R₁ b₁ ψK z).toReal)
             H φ.val z ∂volume.restrict Ω) =
             ∫ z : Ω, φ.val z.val ∂μSource) ∧
         μSource.support ⊆ {z : Ω | z.val ∈ K} ∧
         Tendsto (fun ℓ => (ν ℓ) Set.univ) atTop (𝓝 (μSource Set.univ)) ∧
         μSource Set.univ =
           PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure
             hn p hpStanding d (Subtype.val ⁻¹' K)) := by
  classical
  dsimp only
  let Q₀ : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R₀) b₀ c₀
  have hQ₀open : IsOpen Q₀ := by
    change IsOpen (PParabolic.euclideanBall R₀ ×ˢ Ioo b₀ c₀)
    exact (PParabolic.Analysis.isOpen_euclideanBall R₀).prod isOpen_Ioo
  obtain ⟨χ, S, _hScompact, hSQ₀, hχfacts, hχanti, hχnear⟩ :=
    PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs
      Q₀ hQ₀open K hK hKQ₀
  let ψℓ : ℕ → PParabolic.Space n × ℝ → ℝ := fun ℓ z => χ ℓ z * a
  have hψfacts (ℓ : ℕ) :
      ContDiff ℝ (⊤ : ℕ∞) (ψℓ ℓ) ∧ HasCompactSupport (ψℓ ℓ) ∧
      tsupport (ψℓ ℓ) ⊆ Q₀ ∧
      (∀ z, 0 ≤ ψℓ ℓ z ∧ ψℓ ℓ z ≤ a) ∧
      (∀ z ∈ K, ψℓ ℓ z = a) := by
    have hcut := hχfacts ℓ
    have hsupportχ : tsupport (χ ℓ) ⊆ Q₀ := (hcut.2.2.1).trans hSQ₀
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa only [ψℓ] using hcut.1.mul contDiff_const
    · change HasCompactSupport (χ ℓ * fun _ : PParabolic.Space n × ℝ => a)
      exact hcut.2.1.mul_right
    · change tsupport (fun z => χ ℓ z * a) ⊆ Q₀
      exact tsupport_mul_subset_left.trans hsupportχ
    · intro z
      have hrange := hcut.2.2.2.2 z
      constructor
      · exact mul_nonneg hrange.1 ha.le
      · calc
          χ ℓ z * a ≤ 1 * a := mul_le_mul_of_nonneg_right hrange.2 ha.le
          _ = a := one_mul a
    · intro z hz
      have hχone : z ∈ {y | χ ℓ y = 1} :=
        interior_subset ((hχfacts ℓ).2.2.2.1 hz)
      change χ ℓ z = 1 at hχone
      change χ ℓ z * a = a
      rw [hχone, one_mul]
  have hψsmooth (ℓ : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψℓ ℓ) :=
    (hψfacts ℓ).1
  have hψsupportQ₀ (ℓ : ℕ) : tsupport (ψℓ ℓ) ⊆ Q₀ :=
    (hψfacts ℓ).2.2.1
  have hψbounds (ℓ : ℕ) (z : PParabolic.Space n × ℝ) :
      0 ≤ ψℓ ℓ z ∧ ψℓ ℓ z ≤ a := (hψfacts ℓ).2.2.2.1 z
  have hψK (ℓ : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ K) :
      ψℓ ℓ z = a := (hψfacts ℓ).2.2.2.2 z hz
  have hψKnear (ℓ : ℕ) : K ⊆ interior {z | ψℓ ℓ z = a} := by
    have hset : {z | χ ℓ z = 1} ⊆ {z | ψℓ ℓ z = a} := by
      intro z hz
      change χ ℓ z = 1 at hz
      change χ ℓ z * a = a
      rw [hz, one_mul]
    exact (hχfacts ℓ).2.2.2.1.trans (interior_mono hset)
  have hψanti (ℓ : ℕ) (z : PParabolic.Space n × ℝ) :
      ψℓ (ℓ + 1) z ≤ ψℓ ℓ z :=
    mul_le_mul_of_nonneg_right (hχanti z (Nat.le_succ ℓ)) ha.le
  let Kℓ : ℕ → Set (PParabolic.Space n × ℝ) := fun ℓ => tsupport (ψℓ ℓ)
  have hKℓcompact (ℓ : ℕ) : IsCompact (Kℓ ℓ) := (hψfacts ℓ).2.1
  have hKℓneighborhood (ℓ : ℕ) : K ⊆ interior (Kℓ ℓ) := by
    have hvalueSupport : {z | ψℓ ℓ z = a} ⊆ tsupport (ψℓ ℓ) := by
      intro z hz
      apply subset_tsupport
      change ψℓ ℓ z ≠ 0
      rw [hz]
      exact ha.ne'
    exact (hψKnear ℓ).trans (interior_mono hvalueSupport)
  have hψFunctionSupportStep (ℓ : ℕ) :
      Function.support (ψℓ (ℓ + 1)) ⊆ Function.support (ψℓ ℓ) := by
    intro z hz
    change ψℓ (ℓ + 1) z ≠ 0 at hz
    change ψℓ ℓ z ≠ 0
    intro hzero
    have hnextzero : ψℓ (ℓ + 1) z = 0 := by
      apply le_antisymm
      · exact (hψanti ℓ z).trans_eq hzero
      · exact (hψbounds (ℓ + 1) z).1
    exact hz hnextzero
  have hKℓstep (ℓ : ℕ) : Kℓ (ℓ + 1) ⊆ Kℓ ℓ := by
    change closure (Function.support (ψℓ (ℓ + 1))) ⊆
      closure (Function.support (ψℓ ℓ))
    exact closure_mono (hψFunctionSupportStep ℓ)
  have hKℓdecreasing : Antitone Kℓ := by
    apply antitone_nat_of_succ_le
    exact hKℓstep
  have hψevent : ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
      ∃ N, ∀ ℓ, N ≤ ℓ → tsupport (ψℓ ℓ) ⊆ O := by
    intro O hO hKO
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hχnear O hO hKO)
    refine ⟨N, fun ℓ hNℓ => ?_⟩
    change tsupport (fun z => χ ℓ z * a) ⊆ O
    exact tsupport_mul_subset_left.trans (hN ℓ hNℓ)
  have hKℓlimit : (⋂ ℓ, Kℓ ℓ) = K := by
    apply Set.ext
    intro z
    constructor
    · intro hz
      by_contra hzK
      have hO : IsOpen ({z}ᶜ : Set (PParabolic.Space n × ℝ)) := isOpen_compl_singleton
      have hKO : K ⊆ ({z}ᶜ : Set (PParabolic.Space n × ℝ)) := by
        intro y hy
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        intro hyz
        exact hzK (hyz ▸ hy)
      obtain ⟨N, hN⟩ := hψevent ({z}ᶜ) hO hKO
      have hzN : z ∈ Kℓ N := (Set.mem_iInter.mp hz) N
      have hNsubset := hN N le_rfl
      exact hNsubset hzN (by simp)
    · intro hzK
      apply Set.mem_iInter.mpr
      intro ℓ
      have hzint : z ∈ interior (Kℓ ℓ) := hKℓneighborhood ℓ hzK
      exact interior_subset (s := Kℓ ℓ) hzint
  have hKℓQ₀ (ℓ : ℕ) : Kℓ ℓ ⊆ Q₀ := hψsupportQ₀ ℓ
  have hψsupportKℓ (ℓ : ℕ) : tsupport (ψℓ ℓ) ⊆ Kℓ ℓ := Set.Subset.rfl
  have hψequals (ℓ : ℕ) :
      ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ z ∈ V, ψℓ ℓ z = a := by
    refine ⟨interior {z | ψℓ ℓ z = a}, isOpen_interior, hψKnear ℓ, ?_⟩
    intro z hz
    exact interior_subset (s := {z | ψℓ ℓ z = a}) hz
  have hResult := PParabolic.Capacity.Internal.Evolution.Penalty.nproof_capacity_domain_convergence_use_site_source
    hn p hpStanding R₀ R₁ b₀ c₀ b₁ c₁ a _hR₀ hR₁ _hb₀c₀ hb₁c₁ ha.le
    hQ₀₁ K hK Kℓ hKℓcompact hKℓneighborhood hKℓdecreasing hKℓlimit hKℓQ₀
    ψℓ hψsmooth hψsupportKℓ hψbounds hψequals
  have hψantiStep (ℓ : ℕ) (z : PParabolic.Space n × ℝ) :
      ψℓ (ℓ + 1) z ≤ ψℓ ℓ z :=
    mul_le_mul_of_nonneg_right (hχanti z (Nat.le_succ ℓ)) ha.le
  have hψantitone : ∀ z, Antitone (fun ℓ => ψℓ ℓ z) := by
    intro z
    apply antitone_nat_of_succ_le
    intro ℓ
    exact hψantiStep ℓ z
  have hSupportInter : (⋂ ℓ, tsupport (ψℓ ℓ)) = K := by
    simpa only [Kℓ] using hKℓlimit
  have hOuter := PParabolic.Capacity.Internal.Necessity.decreasing_outer_obstacle_E10_application_source
    hn p hpStanding R₁ b₁ a hR₁ ha.le K hK
    (by
      intro z hz
      have hz₁ := hQ₀₁ (hKQ₀ hz)
      exact ⟨hz₁.1, hz₁.2.1⟩)
    (Kℓ 0) (hKℓcompact 0)
    (by
      intro z hz
      have hz₀ := hKℓQ₀ 0 hz
      have hz₁ := hQ₀₁ hz₀
      exact ⟨hz₁.1, hz₁.2.1⟩)
    ψℓ (fun ℓ => (hψsmooth ℓ).continuous)
    (fun ℓ => (hψsupportKℓ ℓ).trans (hKℓdecreasing (Nat.zero_le ℓ)))
    hψbounds hψK hψantitone hSupportInter
  refine ⟨Kℓ, ψℓ, hKℓcompact, hKℓneighborhood, hKℓdecreasing, hKℓlimit,
    hKℓQ₀, hψsmooth, hψsupportKℓ, hψbounds, hψequals, hResult,
    hψantiStep, hψevent, ?_⟩
  rcases hOuter with ⟨U, G, H, _μ, ν, _uSource, μSource, hPoint, hMono,
    hPointLimit, hPointAE, hRaw, hNuRep, hNuLimit, hNuSupport,
    _hSourceAE, hSourceRaw, _hSourceAE', hMuLoc, hMuReg, hSourceRep,
    _hMuEq, hMuSupport, hMass⟩
  let d : PParabolic.CapacityDatum n :=
    { radius := R₁
      bottom := b₁
      top := c₁
      height := a
      compactSet := K
      radius_pos := hR₁
      bottom_lt_top := hb₁c₁
      height_pos := ha
      isCompact := hK
      subset := by
        intro _ hz
        exact hQ₀₁ (hKQ₀ hz) }
  let : IsLocallyFiniteMeasure μSource := hMuLoc
  let : Measure.Regular μSource := hMuReg
  have hCapMass := PParabolic.Capacity.Internal.Capacity.compact_capacity_mass_of_riesz_source
    hn p hpStanding d μSource hMuLoc hMuReg
    (by
      refine ⟨H, ?_, ?_⟩
      · simpa [d, PParabolic.Capacity.obstacle] using hSourceRaw.1.coherent
      · intro φ
        have h := hSourceRep φ
        exact ⟨h.1, h.2.2⟩)
  have hMuAE : ∀ᵐ z ∂μSource, z.val ∈ K := by
    filter_upwards [μSource.support_mem_ae_of_regular] with z hz
    exact hMuSupport hz
  have hMuMassSupport : μSource (Subtype.val ⁻¹' K) = μSource Set.univ := by
    apply measure_congr
    filter_upwards [hMuAE] with z hz
    exact propext (iff_of_true hz (Set.mem_univ z))
  have hMassCapacity : μSource Set.univ =
      PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure
        hn p hpStanding d (Subtype.val ⁻¹' K) := by
    calc
      μSource Set.univ = μSource (Subtype.val ⁻¹' K) := hMuMassSupport.symm
      _ = _ := hCapMass.symm
  exact ⟨U, G, H, ν, μSource, hPoint, hMono, hPointLimit, hPointAE,
    hRaw, hNuRep, hNuSupport, hNuLimit, hMuLoc, hMuReg, hSourceRep,
    hMuSupport, hMass, hMassCapacity⟩

end Wiener.Necessity
