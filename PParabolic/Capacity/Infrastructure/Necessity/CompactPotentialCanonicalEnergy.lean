/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Necessity.CompactPotentialPenaltyIdentifiedEnergy
import PParabolic.Obstacle.Penalty.SpatialTranslation
import PParabolic.Capacity.IntrinsicScaling
import PParabolic.Equation.Weak.CarrierAdapters
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
private theorem continuation_obstacle_finite_support {n : ℕ} (R b : ℝ)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b) :
    ∃ T : ℝ, b < T ∧
      tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
  classical
  by_cases hne : (tsupport ψ).Nonempty
  · let g : PParabolic.Space n × ℝ → ℝ := fun z => -z.2
    have hg : Continuous g := continuous_neg.comp continuous_snd
    obtain ⟨z, _hz, hmin⟩ := hcψ.exists_isMinOn hne hg.continuousOn
    have hbound (y : PParabolic.Space n × ℝ) (hy : y ∈ tsupport ψ) : y.2 ≤ z.2 := by
      have h := hmin hy
      change -z.2 ≤ -y.2 at h
      linarith only [h]
    let T : ℝ := max b z.2 + 1
    refine ⟨T, ?_, ?_⟩
    · dsimp only [T]
      linarith only [le_max_left b z.2]
    · intro y hy
      have hyΩ : y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b := hsψ hy
      change y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 at hyΩ
      change y.1 ∈ PParabolic.euclideanBall R ∧ b < y.2 ∧ y.2 < T
      refine ⟨hyΩ.1, hyΩ.2, ?_⟩
      dsimp only [T]
      linarith only [hbound y hy, le_max_right b z.2]
  · refine ⟨b + 1, by linarith, ?_⟩
    intro y hy
    exact (hne ⟨y, hy⟩).elim

private theorem coherent_gradient_congr_on {n : ℕ} (p : PParabolic.Exponent)
    (V : Set (PParabolic.Space n × ℝ)) (hV : IsOpen V)
    (f g : PParabolic.Space n × ℝ → ℝ) (hfg : EqOn f g V)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p V f G) :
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

/-- The exact cutoff reduction has the source-mass energy bound on every
finite horizon, using its unique representing measure on the continuation cylinder. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.smooth_continuation_reduction_energy {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hbψ : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b) (hψS : tsupport ψ ⊆ S) :
    let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
    let P : PParabolic.Space n × ℝ → ℝ := fun y => (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ y).toReal
    PParabolic.IsWeakSupersolution p Ω P ∧
    ∃! μ : Measure Ω,
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Ω) ∧
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val y) = ∫ y : Ω, φ.val y.val ∂μ) ∧
      μ (Subtype.val ⁻¹' S) < ⊤ ∧
      (∀ T : ℝ, b < T → ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.euclideanBall R ×ˢ Ioo b T) P H ∧
        Integrable (fun y => ‖H y‖ ^ p.val) (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ∧
        (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T, ‖H y‖ ^ p.val) ≤
          a * (μ (Subtype.val ⁻¹' S)).toReal) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let P : PParabolic.Space n × ℝ → ℝ := fun y => (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ y).toReal
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  obtain ⟨P₀,_hPcont,hPweak,_hPb,_hPbottom,_hPlat,_hPtrace,_hPcontact,
      _hPoff,_hPsuper,_hPleast,hPred,_hPstrip,_hPdecay⟩ :=
    PParabolic.Obstacle.Internal.Comparison.continuous_continuation_obstacle_source hn p hp R b a hR ha ψ
      hψ.continuous hcψ hsψ hbψ
  have hP₀P : EqOn P₀ P Ω := by
    intro y hy
    dsimp only [P]
    rw [(hPred y hy).1]
    simp
  have hPW : PParabolic.IsWeakSupersolution p Ω P :=
    PParabolic.IsWeakSupersolution.congr_ae_open p Ω hΩ P₀ P hPweak (by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
      exact hP₀P hy)
  obtain ⟨μ,hμ,huniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ P hPW
  let : IsLocallyFiniteMeasure μ := hμ.1
  obtain ⟨GU,hGU,hμrep⟩ := hμ.2.2
  let fS : S → Ω := fun y => ⟨y.val,hSΩ y.property⟩
  have hfS : Continuous fS := continuous_subtype_val.subtype_mk _
  have hrange : Set.range fS = Subtype.val ⁻¹' S := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩; exact x.property
    · intro hy; exact ⟨⟨y.val,hy⟩,Subtype.ext rfl⟩
  have hScompact : IsCompact (Subtype.val ⁻¹' S : Set Ω) := by
    rw [← hrange]
    exact @isCompact_range S Ω inferInstance inferInstance
      (isCompact_iff_compactSpace.mp hS) fS hfS
  have hSfinite : μ (Subtype.val ⁻¹' S) < ⊤ := hScompact.measure_lt_top
  refine ⟨hPW,μ,⟨hμ.1,hμ.2.1,⟨GU,hGU,hμrep⟩,hSfinite,?_⟩,?_⟩
  · intro T hT
    obtain ⟨c,hc,hsc⟩ := Wiener.Necessity.continuation_obstacle_finite_support R b ψ hcψ hsψ
    let L := max T c + 1
    have hL : b < L := by dsimp [L]; linarith [le_max_right T c]
    have hTL : T < L := by dsimp [L]; linarith [le_max_left T c]
    have hsL : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b L := by
      intro y hy
      exact ⟨(hsc hy).1,(hsc hy).2.1,(hsc hy).2.2.trans (by
        dsimp [L]; linarith [le_max_right T c])⟩
    obtain ⟨r,hr,hrR,hsr⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_obstacle_inner_support_radius
      R b L hR ψ hcψ hsL
    obtain ⟨_hpE,u,U,V,P₁,H,ν,_hOriginal,_hVc,_hUniform,_hP₁c,_hP₁w,hP₁red,
      hWP,hWraw,hνloc,hνreg,hνrep,_hνsupp,_hνfinite,hHint,hE⟩ :=
      PParabolic.Capacity.Internal.Necessity.smooth_penalty_limit_identified_energy hn p hp R a r b L hR ha hr hrR hL
        ψ hψ hcψ (fun y hy => ⟨(hsr hy).1,(hsL hy).2⟩) hbψ
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo b L
    let C := {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ Icc b L
    let W : PParabolic.Space n × ℝ → ℝ := fun y => if hy : y ∈ C then V ⟨y,hy⟩ else 0
    have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
    have hQΩ : Q ⊆ Ω := fun y hy => ⟨hy.1,hy.2.1⟩
    have hWP' : EqOn W P Q := by
      intro y hy
      calc W y = P₁ y := hWP hy
           _ = P y := by dsimp only [P]; rw [← hP₁red y (hQΩ hy)]; simp
    have hGQ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q P H :=
      Wiener.Necessity.coherent_gradient_congr_on p Q hQ W P hWP' H hWraw.1.hasCoherentSpatialGradient
    have hνrepP (φ : PParabolic.Analysis.smoothTestSubmodule Q) :
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val) (volume.restrict Q) ∧
        (∫ y in Q, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val y) = ∫ y : Q, φ.val y.val ∂ν := by
      have he : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p W H φ.val =ᵐ[volume.restrict Q]
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val := by
        filter_upwards [ae_restrict_mem hQ.measurableSet] with y hy
        simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hWP' hy]
      exact ⟨(hνrep φ).1.congr he,(integral_congr_ae he).symm.trans (hνrep φ).2⟩
    have hmass : ν (Subtype.val ⁻¹' tsupport ψ) = μ (Subtype.val ⁻¹' tsupport ψ) :=
      PParabolic.Capacity.Internal.Comparison.weakRieszMeasure_restrict_open_source p Ω Q hΩ hQ hQΩ P hPW GU hGU μ
        (fun φ => (hμrep φ).2) ν hνloc hνreg H hGQ hνrepP (tsupport ψ) hsL
    have henergy : (∫ y in Q, ‖H y‖ ^ p.val) ≤ a * (μ (Subtype.val ⁻¹' S)).toReal := by
      apply hE.trans
      rw [hmass]
      exact mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hSfinite.ne (measure_mono (Set.preimage_mono hψS))) ha
    have hQT : PParabolic.euclideanBall R ×ˢ Ioo b T ⊆ Q := by
      intro y hy; exact ⟨hy.1,hy.2.1,hy.2.2.trans hTL⟩
    refine ⟨H,⟨hGQ.1.mono_measure (Measure.restrict_mono hQT le_rfl),?_⟩,
      hHint.mono_measure (Measure.restrict_mono hQT le_rfl),?_⟩
    · intro D hD s t hst hc hsub
      exact hGQ.2 D hD s t hst hc (hsub.trans hQT)
    · exact (integral_mono_measure (Measure.restrict_mono hQT le_rfl)
        (Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _) hHint).trans henergy
  · intro ρ hρ
    exact huniq ρ ⟨hρ.1,hρ.2.1,hρ.2.2.1⟩

/-- The same bound for any named potential identified pointwise with the
literal cutoff reduction; no solution or source-measure assumption is needed. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.smooth_continuation_potential_energy {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b a : ℝ) (hR : 0 < R) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (hbψ : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (S : Set (PParabolic.Space n × ℝ)) (hS : IsCompact S)
    (hSΩ : S ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b) (hψS : tsupport ψ ⊆ S)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hU : ∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b,
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ y = (U y : EReal)) :
    let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
    PParabolic.IsWeakSupersolution p Ω U ∧
    ∃! μ : Measure Ω,
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω U G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val) (volume.restrict Ω) ∧
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y) = ∫ y : Ω, φ.val y.val ∂μ) ∧
      μ (Subtype.val ⁻¹' S) < ⊤ ∧
      (∀ T : ℝ, b < T → ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.euclideanBall R ×ˢ Ioo b T) U H ∧
        Integrable (fun y => ‖H y‖ ^ p.val) (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ∧
        (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T, ‖H y‖ ^ p.val) ≤
          a * (μ (Subtype.val ⁻¹' S)).toReal) := by
  classical
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let P : PParabolic.Space n × ℝ → ℝ := fun y => (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ y).toReal
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have heq : EqOn P U Ω := by
    intro y hy
    dsimp only [P]
    rw [hU y hy]
    simp
  have hae : P =ᵐ[volume.restrict Ω] U := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    exact heq hy
  obtain ⟨hPW,μ,hμ,_huniq⟩ := PParabolic.Capacity.Internal.Necessity.smooth_continuation_reduction_energy hn p hp R b a hR ha
    ψ hψ hcψ hsψ hbψ S hS hSΩ hψS
  have hUW : PParabolic.IsWeakSupersolution p Ω U :=
    PParabolic.IsWeakSupersolution.congr_ae_open p Ω hΩ P U hPW hae
  obtain ⟨G,hG,hrep⟩ := hμ.2.2.1
  have hGU := Wiener.Necessity.coherent_gradient_congr_on p Ω hΩ P U heq G hG
  have hrepU (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val) (volume.restrict Ω) ∧
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y) = ∫ y : Ω, φ.val y.val ∂μ := by
    have he : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val =ᵐ[volume.restrict Ω]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val := hae.mono fun y hy => by simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,hy]
    exact ⟨(hrep φ).1.congr he,(integral_congr_ae he).symm.trans (hrep φ).2⟩
  obtain ⟨ρ,_hρ,hρuniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ U hUW
  have hμbasic : IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω U G ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val) (volume.restrict Ω) ∧
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ.val y) = ∫ y : Ω, φ.val y.val ∂μ :=
    ⟨hμ.1,hμ.2.1,G,hGU,hrepU⟩
  refine ⟨hUW,μ,⟨hμbasic.1,hμbasic.2.1,hμbasic.2.2,hμ.2.2.2.1,?_⟩,?_⟩
  · intro T hT
    obtain ⟨H,hH,hi,hE⟩ := hμ.2.2.2.2 T hT
    have hQ : IsOpen (PParabolic.euclideanBall R ×ˢ Ioo b T : Set (PParabolic.Space n × ℝ)) :=
      (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
    exact ⟨H,Wiener.Necessity.coherent_gradient_congr_on p _ hQ P U
      (fun y hy => heq ⟨hy.1,hy.2.1⟩) H hH,hi,hE⟩
  · intro ν hν
    exact (hρuniq ν ⟨hν.1,hν.2.1,hν.2.2.1⟩).trans (hρuniq μ hμbasic).symm

end Wiener.Necessity
end
