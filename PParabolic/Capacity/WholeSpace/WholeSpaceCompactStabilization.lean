/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.OuterObstacleLimitParent
public import PParabolic.Capacity.WholeSpace.WholeSpaceStabilization
public import PParabolic.Capacity.WholeSpace.WholeSpaceCompactConvergenceUse
import PParabolic.Capacity.IntrinsicScaling
import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem common_ball_potential_stabilization {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b τ₁ τ₂ T : ℝ) (hR : 0 < R) (_ha : 0 ≤ a)
    (hbτ₁ : b < τ₁) (hτ₁τ₂ : τ₁ ≤ τ₂) (hτ₂T : τ₂ < T)
    (S : Set (PParabolic.Space n × ℝ))
    (hSbox : S ⊆ PParabolic.euclideanBall (R+1) ×ˢ Ioo τ₁ τ₂)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψc : ∀ j, Continuous (ψ j))
    (hψb : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a)
    (hψs : ∀ j, tsupport (ψ j) ⊆ S) :
    let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b T + 3
    ∀ j L', L ≤ L' →
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioo b T,
        PParabolic.balayage p.val L b (ψ j) z =
          PParabolic.balayage p.val L' b (ψ j) z) ∧
      (∀ z ∈ (PParabolic.euclideanBall L' \ PParabolic.euclideanBall L) ×ˢ Ioo b T,
        PParabolic.balayage p.val L' b (ψ j) z = 0) := by
  classical
  dsimp only
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b T + 3
  have hR1 : 0 < R + 1 := by linarith
  have hL : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b T + 2 < L := by
    dsimp [L]; linarith
  have hs (j : ℕ) : tsupport (ψ j) ⊆ PParabolic.euclideanBall (R+1) ×ˢ Icc τ₁ τ₂ := by
    intro z hz
    obtain ⟨hx, ht⟩ := hSbox (hψs j hz)
    exact ⟨hx, ht.1.le, ht.2.le⟩
  intro j L' hLL'
  obtain ⟨_,_,_,_,U,V,_hU,_hV,hred,hred',hext⟩ :=
    PParabolic.Capacity.Internal.Necessity.whole_space_stabilization_source hn p (R+1) L L' a b τ₁ τ₂ T hR1
      hbτ₁ hτ₁τ₂ hτ₂T hL hLL' (ψ j) (hψc j) (hψb j) (hs j)
  constructor
  · intro z hz
    have hzL' : z.1 ∈ PParabolic.euclideanBall L' := lt_of_lt_of_le hz.1 hLL'
    have hval := congrFun (hext z.2 ⟨hz.2.1.le, hz.2.2.le⟩) z.1
    have hzL : z.1 ∈ PParabolic.euclideanBall L := hz.1
    have huv : U z = V z := by
      simpa only [Set.indicator_of_mem hzL, Set.indicator_of_mem hzL', Prod.mk.eta] using hval
    exact ((hred z ⟨hz.1, hz.2.1, hz.2.2.le⟩).2.1).trans
      (((congrArg (fun x : ℝ => (x : EReal)) huv)).trans
        ((hred' z ⟨hzL', hz.2.1, hz.2.2.le⟩).2.1).symm)
  · intro z hz
    have hzL' : z.1 ∈ PParabolic.euclideanBall L' := hz.1.1
    have hzL : z.1 ∉ PParabolic.euclideanBall L := hz.1.2
    have hval := congrFun (hext z.2 ⟨hz.2.1.le, hz.2.2.le⟩) z.1
    have hzero : V z = 0 := by
      simpa only [Set.indicator_of_notMem hzL, Set.indicator_of_mem hzL', Prod.mk.eta, eq_comm] using hval
    rw [(hred' z ⟨hzL', hz.2.1, hz.2.2.le⟩).2.1, hzero, EReal.coe_zero]


private theorem riesz_restriction_of_ae {n : ℕ} (p : PParabolic.Exponent)
    (U V Q : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (hV : IsOpen V) (hQ : IsOpen Q)
    (hQU : Q ⊆ U) (hQV : Q ⊆ V)
    (u v : PParabolic.Space n × ℝ → ℝ) (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.IsWeakSupersolutionWith p U u G)
    (hv : PParabolic.IsWeakSupersolutionWith p V v H)
    (heq : u =ᵐ[volume.restrict Q] v)
    (μ : Measure U) (ν : Measure V)
    (hμloc : IsLocallyFiniteMeasure μ) (hνloc : IsLocallyFiniteMeasure ν)
    (hμrep : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = ∫ z : U, φ.val z.val ∂μ)
    (hνrep : ∀ φ : PParabolic.Analysis.smoothTestSubmodule V,
      (∫ z in V, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ z) = ∫ z : V, φ.val z.val ∂ν) :
    ∀ F : Set (PParabolic.Space n × ℝ), F ⊆ Q →
      μ (Subtype.val ⁻¹' F) = ν (Subtype.val ⁻¹' F) := by
  let : IsLocallyFiniteMeasure μ := hμloc
  let : IsLocallyFiniteMeasure ν := hνloc
  have hu' := (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hu))
  have hv' := (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hv))
  have huQ := PParabolic.IsWeakSupersolution.restrict_open p U Q hU hQ hQU u hu'
  have hvQ := PParabolic.IsWeakSupersolution.restrict_open p V Q hV hQ hQV v hv'
  obtain ⟨μQ, hμQ, _⟩ := PParabolic.existsUnique_rieszMeasure p Q hQ u huQ
  obtain ⟨νQ, hνQ, hνuniq⟩ := PParabolic.existsUnique_rieszMeasure p Q hQ v hvQ
  obtain ⟨hμQloc,hμQreg,GQ,hGQ,hμQrep⟩ := hμQ
  obtain ⟨hνQloc,hνQreg,HQ,hHQ,hνQrep⟩ := hνQ
  have hGQv : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q v GQ := by
    refine ⟨hGQ.1, ?_⟩
    intro D hD a b hab hc hsub
    have hC : PParabolic.spaceTimeCylinder D a b ⊆ Q := fun z hz => hsub (subset_closure hz)
    have hm : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict Q := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
      exact Measure.restrict_mono hC le_rfl
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hGQ.2 D hD a b hab hc hsub)) (ae_mono hm heq) EventuallyEq.rfl)
  have hrepv (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v GQ φ) (volume.restrict Q) ∧
      (∫ z in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v GQ φ z) = ∫ z : Q, φ.val z.val ∂μQ := by
    have he : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u GQ φ =ᵐ[volume.restrict Q]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v GQ φ := by
      filter_upwards [heq] with z hz
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hz]
    exact ⟨(hμQrep φ).1.congr he, (integral_congr_ae he.symm).trans (hμQrep φ).2⟩
  have heqQ : μQ = νQ := hνuniq μQ ⟨hμQloc,hμQreg,GQ,hGQv,hrepv⟩
  have hrestrictU := PParabolic.Capacity.Internal.Comparison.weakRieszMeasure_restrict_open_source p U Q hU hQ hQU
    u hu' G hu.1.hasCoherentSpatialGradient μ hμrep μQ hμQloc hμQreg GQ hGQ hμQrep
  have hrestrictV := PParabolic.Capacity.Internal.Comparison.weakRieszMeasure_restrict_open_source p V Q hV hQ hQV
    v hv' H hv.1.hasCoherentSpatialGradient ν hνrep νQ hνQloc hνQreg HQ hHQ hνQrep
  intro F hF
  exact (hrestrictU F hF).symm.trans (by rw [heqQ]; exact hrestrictV F hF)

theorem _root_.PParabolic.Capacity.Internal.Necessity.whole_space_compact_stabilization_source {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ τ₁ τ₂ T : ℝ) (hR : 0 < R) (ha : 0 < a)
    (hbτ₁ : b < τ₁) (hτ₁t₁ : τ₁ < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (ht₂τ₂ : t₂ < τ₂) (hτ₂T : τ₂ < T)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKbox : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSbox : S ⊆ PParabolic.euclideanBall (R+1) ×ˢ Ioo τ₁ τ₂)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψc : ∀ j, Continuous (ψ j))
    (hψs : ∀ j, tsupport (ψ j) ⊆ S)
    (hψb : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a)
    (hψK : ∀ j, ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ z ∈ V, ψ j z = a)
    (hψdec : ∀ j z, ψ (j+1) z ≤ ψ j z)
    (hnear : ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
      ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O) :
    let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b T + 3
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder L b
    let P := fun j z => PParabolic.balayage p.val L b (ψ j) z
    let ψK := K.indicator (fun _ => a)
    (∀ j L', L ≤ L' →
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioo b T,
        P j z = PParabolic.balayage p.val L' b (ψ j) z) ∧
      (∀ z ∈ (PParabolic.euclideanBall L' \ PParabolic.euclideanBall L) ×ˢ Ioo b T,
        PParabolic.balayage p.val L' b (ψ j) z = 0)) ∧
    (∀ L', L ≤ L' →
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioo b T,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω ψK z =
          PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψK z) ∧
      (∀ z ∈ (PParabolic.euclideanBall L' \ PParabolic.euclideanBall L) ×ˢ Ioo b T,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψK z = 0) ∧
      (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioo b T,
        Tendsto (fun j => PParabolic.balayage p.val L' b (ψ j) z) atTop
          (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b) ψK z))) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall L' ×ˢ Ioo b T),
        Tendsto (fun j => PParabolic.balayage p.val L' b (ψ j) z) atTop
          (𝓝 (PParabolic.balayage p.val L' b ψK z)))) ∧
    (∀ z ∈ Ω, Antitone (fun j => P j z)) ∧
    (∀ z ∈ Ω, Tendsto (fun j => P j z) atTop
      (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val Ω ψK z))) ∧
    (∀ᵐ z ∂volume.restrict Ω, Tendsto (fun j => P j z) atTop
      (𝓝 (PParabolic.balayage p.val L b ψK z))) ∧
    ∃ (U : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Ω) (μ : Measure Ω),
      (∀ j z, z ∈ Ω → P j z = (U j z : EReal)) ∧
      (∀ j, PParabolic.IsWeakSupersolutionWith p.val Ω (U j) (G j)) ∧
      (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
      (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) φ.val)
          (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) (ν j) ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val (U j) (G j) φ.val z
          ∂volume.restrict Ω) = ∫ z : Ω, φ.val z.val ∂ν j) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Tendsto (fun j => ∫ z : Ω, φ.val z.val ∂ν j) atTop
          (𝓝 (∫ z : Ω, φ.val z.val ∂μ))) ∧
      PParabolic.IsWeakSupersolutionWith p.val Ω
        (fun z => (PParabolic.balayage p.val L b ψK z).toReal) H ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
          (fun z => (PParabolic.balayage p.val L b ψK z).toReal) H φ.val)
          (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) μ ∧
        (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
          (fun z => (PParabolic.balayage p.val L b ψK z).toReal) H φ.val z
          ∂volume.restrict Ω) = ∫ z : Ω, φ.val z.val ∂μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ K} ∧
      ∀ L', L ≤ L' →
        let Ω' := PParabolic.Analysis.Comparison.continuationCylinder L' b
        ∃ (H' : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ' : Measure Ω'),
          PParabolic.IsWeakSupersolutionWith p.val Ω'
            (fun z => (PParabolic.balayage p.val L' b ψK z).toReal) H' ∧
          IsLocallyFiniteMeasure μ' ∧ Measure.Regular μ' ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω',
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
              (fun z => (PParabolic.balayage p.val L' b ψK z).toReal) H' φ.val)
              (volume.restrict Ω') ∧
            Integrable (fun z : Ω' => φ.val z.val) μ' ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
              (fun z => (PParabolic.balayage p.val L' b ψK z).toReal) H' φ.val z
              ∂volume.restrict Ω') = ∫ z : Ω', φ.val z.val ∂μ') ∧
          μ'.support ⊆ {z : Ω' | z.val ∈ K} ∧
          ∀ F : Set (PParabolic.Space n × ℝ), F ⊆ PParabolic.euclideanBall L ×ˢ Ioo b T →
            μ (Subtype.val ⁻¹' F) = μ' (Subtype.val ⁻¹' F) := by
  classical
  dsimp only
  let L := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b T + 3
  have hbt : b < T := hbτ₁.trans (hτ₁t₁.trans (lt_of_le_of_lt ht₁t₂ (ht₂τ₂.trans hτ₂T)))
  have hτ₁τ₂ : τ₁ ≤ τ₂ := (hτ₁t₁.trans (lt_of_le_of_lt ht₁t₂ ht₂τ₂)).le
  have hd := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property
    (R+1) a b T ha.le hbt.le
  have hRL : R+1 < L := by dsimp [L]; linarith
  have hL : 0 < L := by linarith
  have hKΩ : K ⊆ PParabolic.Analysis.Comparison.continuationCylinder L b := by
    intro z hz
    obtain ⟨hx, ht⟩ := hKbox hz
    exact ⟨lt_trans hx (show R < L by linarith), hbτ₁.trans (hτ₁t₁.trans_le ht.1)⟩
  have hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder L b := by
    intro z hz
    obtain ⟨hx, ht⟩ := hSbox hz
    exact ⟨lt_trans hx hRL, hbτ₁.trans ht.1⟩
  have hψ (j : ℕ) : Continuous (ψ j) ∧ HasCompactSupport (ψ j) ∧
      tsupport (ψ j) ⊆ PParabolic.Analysis.Comparison.continuationCylinder L b ∧
      (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧ ∀ z ∈ K, ψ j z = a := by
    refine ⟨hψc j, ?_, (hψs j).trans hSΩ, hψb j, ?_⟩
    · exact HasCompactSupport.of_support_subset_isCompact hS
        (fun z hz => hψs j (subset_tsupport (f := ψ j) hz))
    · intro z hz
      obtain ⟨V, _hV, hKV, hVe⟩ := hψK j
      exact hVe z (hKV hz)
  have hdec (z : PParabolic.Space n × ℝ) : Antitone (fun j => ψ j z) :=
    antitone_nat_of_succ_le (fun j => hψdec j z)
  have hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val.val ∧ p.val.val < 2) ∨ 2 < p.val.val :=
    Or.inr p.property
  have hParent := PParabolic.Capacity.Internal.Necessity.outer_obstacle_limit_parent_source hn p.val hp L b a hL ha K hK hKΩ
    ψ hψ hdec hnear
  obtain ⟨hmono,hraw,hae,_hParentRest⟩ := hParent
  have hOuter := PParabolic.Capacity.Internal.Necessity.bounded_reduction_envelope_identifies_outer_limit_source hn p.val hp
    L b a hL ha K hK hKΩ S hS hSΩ ψ hψc hψs hψb
    (fun j z hz => (hψ j).2.2.2.2 z hz) hdec hnear
  obtain ⟨_U0,_G0,H0,_μ0,_ν0,_uSource,μ0,_hUrange,_hP0,_hweak0,_hrep0,_hconv0,_hνsupport,
    _hsourceae,hH0,hμ0loc,hμ0reg,hμ0rep,hμ0support,_hμ0eq,_hmass,_hmassK,_hW,_hWB,_hB⟩ := hOuter
  have hLprop : PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b T + 2 < L := by
    dsimp [L]; linarith
  have hNearEx (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O) (hKO : K ⊆ O) :
      ∃ N, ∀ j, N ≤ j → tsupport (ψ j) ⊆ O := Filter.eventually_atTop.mp (hnear O hO hKO)
  have hConv := PParabolic.Capacity.Internal.Necessity.whole_space_compact_convergence_use_source hn p R L a b t₁ t₂ τ₁ τ₂ T
    hR ha.le hbτ₁ hτ₁t₁ ht₁t₂ ht₂τ₂ hτ₂T hLprop K hK hKbox S hS hSbox
    ψ hψc hψs hψb hψK hψdec hNearEx
  obtain ⟨_hKΩ',_hSΩ',U,G,hUorder,_hUcont,_hUrange,_hUanti,hweak,_hUbounds,_hUlim,
    H,μ,ν,_hWweak,hμloc,hμreg,hνreg,_hWrep,hrep,hconv,_hWae,
    _us,μS,_hus,_husae,hμSloc,hμSreg,hμSrep,hH,hμScompactRep,hμeq⟩ := hConv
  have hP (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ PParabolic.Analysis.Comparison.continuationCylinder L b) :
      PParabolic.balayage p.val L b (ψ j) z = (U j z : EReal) := (hUorder j z hz).2
  have hΩ : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder (n := n) L b) :=
    (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioi
  obtain ⟨ρ,_hρ,huniq⟩ := PParabolic.existsUnique_rieszMeasure p.val
    (PParabolic.Analysis.Comparison.continuationCylinder L b) hΩ
    (fun z => (PParabolic.balayage p.val L b (K.indicator (fun _ => a)) z).toReal)
    (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hH))
  have hμSeq : μS = ρ := huniq μS ⟨hμSloc,hμSreg,H,hH.1.hasCoherentSpatialGradient,
    fun φ => ⟨(hμScompactRep φ).1,(hμScompactRep φ).2⟩⟩
  have hμ0eq : μ0 = ρ := huniq μ0 ⟨hμ0loc,hμ0reg,H0,hH0.1.hasCoherentSpatialGradient,
    fun φ => ⟨(hμ0rep φ).1,(hμ0rep φ).2.2⟩⟩
  have hμSμ0 : μS = μ0 := hμSeq.trans hμ0eq.symm
  have hμ0μ : μ = μ0 := hμeq.trans hμSμ0
  have hμrep : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Analysis.Comparison.continuationCylinder L b),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
        (fun z => (PParabolic.balayage p.val L b (K.indicator (fun _ => a)) z).toReal) H φ.val)
        (volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder L b)) ∧
      Integrable (fun z : PParabolic.Analysis.Comparison.continuationCylinder L b => φ.val z.val) μ ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p.val
        (fun z => (PParabolic.balayage p.val L b (K.indicator (fun _ => a)) z).toReal) H φ.val z
        ∂volume.restrict (PParabolic.Analysis.Comparison.continuationCylinder L b)) =
        ∫ z : PParabolic.Analysis.Comparison.continuationCylinder L b, φ.val z.val ∂μ := by
    intro φ
    rw [hμeq]
    exact ⟨(hμScompactRep φ).1,(hμSrep φ).2.1,(hμScompactRep φ).2⟩
  have hμsupport : μ.support ⊆ {z : PParabolic.Analysis.Comparison.continuationCylinder L b | z.val ∈ K} := by
    rw [hμ0μ]
    exact hμ0support
  have hstable := Wiener.Necessity.common_ball_potential_stabilization hn p R a b τ₁ τ₂ T hR ha.le
    hbτ₁ hτ₁τ₂ hτ₂T S hSbox ψ hψc hψb hψs
  have hlimitstable : ∀ L', L ≤ L' →
      (∀ z ∈ PParabolic.euclideanBall L ×ˢ Ioo b T,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L b)
          (K.indicator (fun _ => a)) z =
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b)
          (K.indicator (fun _ => a)) z) ∧
      (∀ z ∈ (PParabolic.euclideanBall L' \ PParabolic.euclideanBall L) ×ˢ Ioo b T,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b)
          (K.indicator (fun _ => a)) z = 0) ∧
      (∀ z ∈ PParabolic.euclideanBall L' ×ˢ Ioo b T,
        Tendsto (fun j => PParabolic.balayage p.val L' b (ψ j) z) atTop
          (𝓝 (PParabolic.Supersolutions.Comparison.pointwiseReduction p.val (PParabolic.Analysis.Comparison.continuationCylinder L' b)
            (K.indicator (fun _ => a)) z))) ∧
      (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall L' ×ˢ Ioo b T),
        Tendsto (fun j => PParabolic.balayage p.val L' b (ψ j) z) atTop
          (𝓝 (PParabolic.balayage p.val L' b (K.indicator (fun _ => a)) z))) := by
    intro L' hLL'
    have hΩsub : PParabolic.Analysis.Comparison.continuationCylinder (n := n) L b ⊆ PParabolic.Analysis.Comparison.continuationCylinder L' b := by
      intro y hy
      exact ⟨lt_of_lt_of_le hy.1 hLL', hy.2⟩
    have hψ' (j : ℕ) : Continuous (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ PParabolic.Analysis.Comparison.continuationCylinder L' b ∧
        (∀ y, 0 ≤ ψ j y ∧ ψ j y ≤ a) ∧ ∀ y ∈ K, ψ j y = a := by
      exact ⟨(hψ j).1,(hψ j).2.1,((hψ j).2.2.1).trans hΩsub,(hψ j).2.2.2⟩
    have hparent' := PParabolic.Capacity.Internal.Necessity.outer_obstacle_limit_parent_source hn p.val hp L' b a
      (hL.trans_le hLL') ha K hK (hKΩ.trans hΩsub) ψ hψ' hdec hnear
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro z hz
      have hsmall := hraw z ⟨hz.1,hz.2.1⟩
      have hbig := hparent'.2.1 z (hΩsub ⟨hz.1,hz.2.1⟩)
      have heq : (fun j => PParabolic.balayage p.val L b (ψ j) z) =
          (fun j => PParabolic.balayage p.val L' b (ψ j) z) := by
        funext j
        exact (hstable j L' hLL').1 z hz
      rw [heq] at hsmall
      exact tendsto_nhds_unique hsmall hbig
    · intro z hz
      have hbig := hparent'.2.1 z ⟨hz.1.1,hz.2.1⟩
      have hzero : (fun j => PParabolic.balayage p.val L' b (ψ j) z) =
          (fun _ : ℕ => (0 : EReal)) := by
        funext j
        exact (hstable j L' hLL').2 z hz
      rw [hzero] at hbig
      exact (tendsto_nhds_unique hbig tendsto_const_nhds)
    · intro z hz
      exact hparent'.2.1 z ⟨hz.1,hz.2.1⟩
    · apply hparent'.2.2.1.filter_mono
      have hsub : PParabolic.euclideanBall L' ×ˢ Ioo b T ⊆ PParabolic.Analysis.Comparison.continuationCylinder (n := n) L' b := by
        intro z hz
        exact ⟨hz.1,hz.2.1⟩
      exact ae_mono (Measure.restrict_mono hsub le_rfl)
  refine ⟨hstable,hlimitstable,hmono,hraw,hae,U,G,H,ν,μ,hP,hweak,hνreg,hrep,hconv,hH,hμloc,hμreg,hμrep,hμsupport,?_⟩
  intro L' hLL'
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder L b
  let Ω' : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder L' b
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall L ×ˢ Ioo b T
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioi
  have hΩ' : IsOpen Ω' := (PParabolic.Analysis.isOpen_euclideanBall L').prod isOpen_Ioi
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioo
  have hΩsub : Ω ⊆ Ω' := by
    intro y hy
    exact ⟨lt_of_lt_of_le hy.1 hLL', hy.2⟩
  have hQΩ : Q ⊆ Ω := fun _ hy => ⟨hy.1,hy.2.1⟩
  have hQΩ' : Q ⊆ Ω' := hQΩ.trans hΩsub
  have hψ' (j : ℕ) : Continuous (ψ j) ∧ HasCompactSupport (ψ j) ∧
      tsupport (ψ j) ⊆ Ω' ∧ (∀ y, 0 ≤ ψ j y ∧ ψ j y ≤ a) ∧
      ∀ y ∈ K, ψ j y = a := by
    exact ⟨(hψ j).1,(hψ j).2.1,((hψ j).2.2.1).trans hΩsub,(hψ j).2.2.2⟩
  have hbig := PParabolic.Capacity.Internal.Necessity.outer_obstacle_limit_parent_source hn p.val hp L' b a
    (hL.trans_le hLL') ha K hK (hKΩ.trans hΩsub) ψ hψ' hdec hnear
  obtain ⟨_hbigmono,_hbigraw,hbigae,_U',_G',H',_ν',μ',_hP',_hweak',
    _hrep',_hsupp',hH',hμ'loc,hμ'reg,hμ'rep,hμ'supp,_hmass'⟩ := hbig
  have hSmallAE := hae.filter_mono (ae_mono (Measure.restrict_mono hQΩ le_rfl))
  have hBigAE := hbigae.filter_mono (ae_mono (Measure.restrict_mono hQΩ' le_rfl))
  have heq : (fun z => (PParabolic.balayage p.val L b
      (K.indicator (fun _ => a)) z).toReal) =ᵐ[volume.restrict Q]
      (fun z => (PParabolic.balayage p.val L' b
        (K.indicator (fun _ => a)) z).toReal) := by
    filter_upwards [hSmallAE,hBigAE,ae_restrict_mem hQ.measurableSet] with z hs hb hz
    have hpseq : (fun j => PParabolic.balayage p.val L b (ψ j) z) =
        (fun j => PParabolic.balayage p.val L' b (ψ j) z) := by
      funext j
      exact (hstable j L' hLL').1 z hz
    rw [hpseq] at hs
    exact congrArg EReal.toReal (tendsto_nhds_unique hs hb)
  refine ⟨H',μ',hH',hμ'loc,hμ'reg,hμ'rep,hμ'supp,?_⟩
  exact Wiener.Necessity.riesz_restriction_of_ae p.val Ω Ω' Q hΩ hΩ' hQ hQΩ hQΩ'
    (fun z => (PParabolic.balayage p.val L b (K.indicator (fun _ => a)) z).toReal)
    (fun z => (PParabolic.balayage p.val L' b (K.indicator (fun _ => a)) z).toReal)
    H H' hH hH' heq μ μ' hμloc hμ'loc (fun φ => (hμrep φ).2.2)
    (fun φ => (hμ'rep φ).2.2)

end Wiener.Necessity
