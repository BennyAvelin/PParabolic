/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.IntrinsicScaling
public import PParabolic.Capacity.Necessity.CapacityDomainPenaltyMass
public import Mathlib.MeasureTheory.Measure.Support
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Capacity.Necessity.ContinuousPenaltyEnergyDini
import PParabolic.Capacity.Infrastructure.Necessity.SmoothObstacleSourceGlobalEnergy
import PParabolic.Capacity.Sufficiency.Penalization.PenaltyGlobalMass
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology ENNReal
namespace Wiener.Capacity

/-- A measure characterized by all regular weak Riesz representatives agrees
on the smaller open set with the restriction of the continuation source. -/
private theorem weakRieszMeasure_restrict_of_characterization {n : ℕ} (p : PParabolic.Exponent)
    (U Q : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hQ : IsOpen Q) (hQU : Q ⊆ U)
    (u : PParabolic.Space n × ℝ → ℝ) (hu : PParabolic.IsWeakSupersolution p U u)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (μU : Measure U) (hμUloc : IsLocallyFiniteMeasure μU)
    (hμU : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = ∫ z : U, φ.val z.val ∂μU)
    (μQ : Measure Q)
    (hμQ : ∀ ρ : Measure Q, IsLocallyFiniteMeasure ρ → Measure.Regular ρ →
      (∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q u H ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ) (volume.restrict Q) ∧
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ z) = ∫ z : Q, φ.val z.val ∂ρ) → ρ = μQ) :
    IsLocallyFiniteMeasure μQ ∧ Measure.Regular μQ ∧
      ∀ F : Set (PParabolic.Space n × ℝ), F ⊆ Q →
        μQ (Subtype.val ⁻¹' F) = μU (Subtype.val ⁻¹' F) := by
  let : IsLocallyFiniteMeasure μU := hμUloc
  have huQ := PParabolic.IsWeakSupersolution.restrict_open p U Q hU hQ hQU u hu
  obtain ⟨ρ, hρ, _huniq⟩ := PParabolic.existsUnique_rieszMeasure p Q hQ u huQ
  have heq := hμQ ρ hρ.1 hρ.2.1 hρ.2.2
  have hrestrict := PParabolic.Capacity.Internal.Comparison.weakRieszMeasure_restrict_open_source p U Q hU hQ hQU
    u hu G hG μU hμU ρ hρ.1 hρ.2.1 (Classical.choose hρ.2.2)
    (Classical.choose_spec hρ.2.2).1 (Classical.choose_spec hρ.2.2).2
  subst ρ
  exact ⟨hρ.1,hρ.2.1,hrestrict⟩
end Wiener.Capacity

namespace Wiener.Necessity

private theorem coherent_congr_on {n : ℕ} (p : PParabolic.Exponent)
    (V : Set (PParabolic.Space n × ℝ)) (hV : IsOpen V)
    (f g : PParabolic.Space n × ℝ → ℝ) (hfg : EqOn f g V)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V f G) :
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V g G := by
  have hAE : f =ᵐ[volume.restrict V] g := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact hfg hz
  refine ⟨hG.1, ?_⟩
  intro D hD a c hac hc hsub
  have hC : PParabolic.spaceTimeCylinder D a c ⊆ V := by
    intro z hz
    exact hsub (subset_closure hz)
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ volume.restrict V := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hC le_rfl
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hG.2 D hD a c hac hc hsub)) (ae_mono hmeasure hAE) EventuallyEq.rfl)

/-- The mass limit of the original penalty family equals the mass of the
continuation Riesz measure of its smooth obstacle potential. -/
private theorem smooth_penalty_mass_identifies_continuation_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hbψ : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)
    ∃ (u : ℕ → PParabolic.Space n × ℝ → ℝ) (P : PParabolic.Space n × ℝ → ℝ)
      (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω) (μQ : Measure Q),
      (∀ j, ContinuousOn (u j) Ω) ∧
      (∀ j z, z ∈ Ω → 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ z ∈ Ω, PParabolic.balayage p R b ψ z = (P z : EReal)) ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P F ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P F φ.val) (volume.restrict Ω) ∧
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P F φ.val y) = ∫ y : Ω, φ.val y.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ tsupport ψ} ∧ μ univ < ⊤ ∧
      IsLocallyFiniteMeasure μQ ∧ Measure.Regular μQ ∧
      μQ (Subtype.val ⁻¹' tsupport ψ) = μ univ ∧
      Tendsto (fun j => ∫ z in Ω, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) atTop
        (𝓝 (μ univ).toReal) ∧
      ∃ hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        (∀ j T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
        (∀ j T (hT : b < T), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
            (paths j T hT).interior t) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b (c+1)
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQΩ : Q ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hsQ : tsupport ψ ⊆ Q := by
    intro z hz
    have h := hsψ hz
    exact ⟨h.1,h.2.1,by linarith [h.2.2]⟩
  have hsΩ : tsupport ψ ⊆ Ω := hsQ.trans hQΩ
  have hLip : ∃ C : NNReal, LipschitzWith C ψ :=
    ContDiff.lipschitzWith_of_hasCompactSupport (n := 1) hcψ (hψ.of_le (by simp)) one_ne_zero
  have hKψ : p.val < 2 → ∃ C : NNReal, ∀ t : ℝ, LipschitzWith C (fun x => ψ (x,t)) := by
    intro _
    obtain ⟨C,hC⟩ := hLip
    refine ⟨C, ?_⟩
    intro t
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using hC.dist_le_mul (x,t) (y,t)
  obtain ⟨u,f,hcont,_hfeq,hbounds,_hmono,_hcanonical,_hmajorant,U,_hUcont,hU,hred,
    _hDini,_htrace,_B,_hB,_hsourceBound,_hScaleInt,_hIntScale,_hDefectLimit,hMeasures⟩ :=
    PParabolic.Capacity.Internal.Necessity.continuous_penalty_energy_obstacle_identification_source hn p hp R hR b c a hbc ha
      ψ hψ.continuous hcψ hsψ hbψ hKψ
  obtain ⟨_v,_G,H,μQ,_ν,_hvEq,_hvSup,_hweak,_hHGrad,_hMuRep,hMuUnique,
    _hSeqGrad,_hNuRep,_hReaction,_hNuSupport,_hMuSupport,_hWeakConv,_hMuOutside,
    _hNuMass,_hMuSupportMass,_hSourceEq,_hSourceENNConv,_hCutoff,_hOutsideTests,
    hSourceRealConv,hSourceSequence⟩ := hMeasures
  obtain ⟨hpE,paths,hsol,hrep⟩ := hSourceSequence
  obtain ⟨P,μ,G,F,_hPc,hP,hμloc,hμreg,hF,hμrep,hμsupport,_hμall,hμfin,hraw,_hInt,_henergy⟩ :=
    PParabolic.Capacity.Internal.Necessity.smooth_obstacle_source_global_energy hn p hp R b a hR ha ψ hψ hcψ hsΩ hbψ
      (tsupport ψ) hcψ hsΩ Subset.rfl
  have hfP : EqOn f P Q := by
    intro z hz
    have hzΩ := hQΩ hz
    have he : (U z : EReal) = (P z : EReal) := (hred z hzΩ).symm.trans (hP z hzΩ).2.2.2
    exact (hU z hzΩ).1.trans (EReal.coe_injective he)
  have huniqP (ρ : Measure Q) (hloc : IsLocallyFiniteMeasure ρ) (hreg : Measure.Regular ρ)
      (hrep : ∃ J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q P J ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ) (volume.restrict Q) ∧
          (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ z) = ∫ z : Q, φ.val z.val ∂ρ) : ρ = μQ := by
    obtain ⟨J,hJ,hJrep⟩ := hrep
    apply hMuUnique ρ hloc hreg
    refine ⟨J, coherent_congr_on p Q hQ P f (fun z hz => (hfP hz).symm) J hJ, ?_⟩
    intro φ
    have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P J φ.val =ᵐ[volume.restrict Q] PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f J φ.val := by
      filter_upwards [ae_restrict_mem hQ.measurableSet] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hfP hz]
    exact ⟨(hJrep φ).1.congr heq, (integral_congr_ae heq).symm.trans (hJrep φ).2⟩
  obtain ⟨hμQloc,hμQreg,hrestrict⟩ := Capacity.weakRieszMeasure_restrict_of_characterization
    p Ω Q hΩ hQ hQΩ P (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hraw)) F hF μ hμloc (fun φ => (hμrep φ).2) μQ huniqP
  let : Measure.Regular μ := hμreg
  have hmass : μQ (Subtype.val ⁻¹' tsupport ψ) = μ univ := by
    rw [hrestrict (tsupport ψ) hsQ]
    apply measure_congr
    filter_upwards [μ.support_mem_ae_of_regular] with z hz
    exact propext (iff_of_true (hμsupport hz) trivial)
  have hEq (j : ℕ) :
      (∫ z in Ω, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) =
        ∫ z in Q, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 := by
    apply PParabolic.Capacity.Internal.Sufficiency.Penalization.integral_restrict_of_support_subset volume Q Ω
      hQ.measurableSet hΩ.measurableSet hQΩ
    intro z hz hzQ
    have hzero : ψ z = 0 := image_eq_zero_of_notMem_tsupport (fun hzS => hzQ (hsQ hzS))
    rw [hzero,max_eq_right (sub_nonpos.mpr (hbounds j z hz).1),mul_zero]
  have hfun := funext hEq
  have hmasslim : Tendsto (fun j => ∫ z in Ω, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) atTop
      (𝓝 (μ univ).toReal) := by
    rw [hfun,← hmass]
    exact hSourceRealConv
  exact ⟨u,P,F,μ,μQ,hcont,hbounds,fun z hz => (hP z hz).2.2.2,
    hμloc,hμreg,hF,hμrep,hμsupport,hμfin,hμQloc,hμQreg,hmass,hmasslim,
    hpE,paths,hsol,fun j T hT => (hrep j T hT).2⟩
end Wiener.Necessity

namespace Wiener.Necessity
open Wiener.Capacity
/-- The penalty-index limit for one smooth outer obstacle. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.smooth_penalty_capacity_bound_pinned_mass {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R₀ R₁ b₀ c₀ b₁ c₁ a : ℝ) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁)
    (hR : closure (PParabolic.euclideanBall (n := n) R₀) ⊆ PParabolic.euclideanBall R₁)
    (hb : b₁ < b₀) (hbc : b₀ < c₀) (hc : c₀ < c₁) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₀) b₀ c₀)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsψ : tsupport ψ ⊆ K) (hψbounds : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R₁ b₁
    let d : PParabolic.CapacityDatum n := ⟨R₀,b₀,c₀,a,K,hR₀,hbc,ha,hK,hKQ⟩
    ∃ (u : ℕ → PParabolic.Space n × ℝ → ℝ) (P : PParabolic.Space n × ℝ → ℝ)
      (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω),
      (∀ j, ContinuousOn (u j) Ω) ∧
      (∀ j z, z ∈ Ω → 0 ≤ u j z ∧ u j z ≤ a) ∧
      (∀ j z, z ∈ Ω → z ∉ K → ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0 = 0) ∧
      (∀ j, (∫ z in Ω, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal) ∧
      (∀ z ∈ Ω, PParabolic.balayage p R₁ b₁ ψ z = (P z : EReal)) ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P F ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P F φ.val) (volume.restrict Ω) ∧
        (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P F φ.val y) = ∫ y : Ω, φ.val y.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ tsupport ψ} ∧ μ univ < ⊤ ∧
      Tendsto (fun j => ∫ z in Ω, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) atTop
        (𝓝 (μ univ).toReal) ∧
      (μ univ).toReal ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp d).toReal ∧
      ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
      ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R₁ b₁,
        ∀ j T (hT : b₁ < T),
          PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R₁)
            (PParabolic.Analysis.isBounded_euclideanBall R₁) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ)
            (paths j T hT) ∧
          ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b₁ T,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R₁)]
              (paths j T hT).interior t := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R₁ b₁
  let Q₁ : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R₁ ×ˢ Ioo b₁ c₁
  have hb₁c₀ : b₁ < c₀ := hb.trans hbc
  have hb₁c₁ : b₁ < c₁ := hb₁c₀.trans hc
  have hcψ : HasCompactSupport ψ := hK.of_isClosed_subset (isClosed_tsupport ψ) hsψ
  have hKQ₁ : K ⊆ Q₁ := by
    intro y hy
    have h := hKQ hy
    exact ⟨hR (subset_closure h.1), hb.trans h.2.1, h.2.2.trans hc⟩
  have hsOuter : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R₁) b₁ c₀ := by
    intro y hy
    have h := hKQ (hsψ hy)
    exact ⟨hR (subset_closure h.1),hb.trans h.2.1,h.2.2⟩
  obtain ⟨u,P,F,μ,_μQ,hcont,hbound,hP,hμloc,hμreg,hF,hμrep,hμsupp,hμfin,
    _hμQloc,_hμQreg,_hμQmass,hlim,hpE,paths,hsol,hrep⟩ :=
    Wiener.Necessity.smooth_penalty_mass_identifies_continuation_source hn p hp R₁ b₁ c₀ a hR₁ hb₁c₀ ha.le
      ψ hψ hcψ hsOuter hψbounds
  have hsourceBound : ∀ j, (∫ z in Ω, ((j+1:ℕ):ℝ) * max (ψ z-u j z) 0) ≤
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hp ⟨R₀,b₀,c₀,a,K,hR₀,hbc,ha,hK,hKQ⟩).toReal := by
    intro j
    obtain ⟨f,z,e,hfm,hfb,henergy,hforced,hpathbound,hfeq⟩ :=
      PParabolic.Obstacle.Internal.Necessity.penalty_actual_forcing_energy_witness hn p hpE R₁ b₁ c₁ a hb₁c₁ ψ
        hψ.continuous hψbounds j (u j) (paths j c₁ hb₁c₁)
        (hsol j c₁ hb₁c₁) (hcont j) (hbound j) (hrep j c₁ hb₁c₁)
    have hcap := PParabolic.Capacity.Internal.Necessity.restricted_density_height_capacity_use_source hn p hp R₁ R₀ b₁ b₀ c₀ c₁
      (((j+1:ℕ):ℝ)*a) a hR₀ hR hb hbc hc (by positivity) ha K hK hKQ
      f hfm hfb (paths j c₁ hb₁c₁) z e henergy hforced hpathbound
    have hreal := hcap.2.2.2.2.2.2
    have hΩm : MeasurableSet Ω := (PParabolic.Analysis.isOpen_euclideanBall R₁).measurableSet.prod measurableSet_Ioi
    have hKΩ : K ⊆ Ω := fun y hy => ⟨(hKQ₁ hy).1,(hKQ₁ hy).2.1⟩
    have hint : (∫ y in Ω, ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0) =
        ∫ y in K, ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0 := by
      apply PParabolic.Capacity.Internal.Sufficiency.Penalization.integral_restrict_of_support_subset volume K Ω
        hK.isClosed.measurableSet hΩm hKΩ
      intro y hy hyK
      have hyψ : ψ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hyK (hsψ h))
      rw [hyψ, max_eq_right (sub_nonpos.mpr (hbound j y hy).1),mul_zero]
    rw [hint]
    have heq : (∫ y in K, ((j+1:ℕ):ℝ) * max (ψ y-u j y) 0) = ∫ y in K, f y := by
      apply setIntegral_congr_fun hK.isClosed.measurableSet
      intro y hy
      exact (hfeq y (hKQ₁ hy)).symm
    rw [heq]
    exact hreal
  refine ⟨u,P,F,μ,hcont,hbound,?_,hsourceBound,hP,hμloc,hμreg,hF,hμrep,hμsupp,hμfin,
    hlim,le_of_tendsto hlim (Filter.Eventually.of_forall hsourceBound),hpE,paths,?_⟩
  · intro j z hz hnot
    have hzψ : ψ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (hsψ h))
    rw [hzψ, max_eq_right (sub_nonpos.mpr (hbound j z hz).1),mul_zero]
  · intro j T hT
    exact ⟨hsol j T hT, hrep j T hT⟩
end Wiener.Necessity
