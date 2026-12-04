/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.HeightOneEnergyMassWithTail
public import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
public import PParabolic.Capacity.Infrastructure.Necessity.CoherentEnergyExhaustion
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
public section
noncomputable section
open Set MeasureTheory Wiener Wiener.LocalEnergy.Weak
open scoped ENNReal
namespace Wiener.Necessity

/-- The compact-potential energy budget for the original closed ball-time
cylinder and its actual continuation Riesz mass. -/
private theorem cylinder_compact_potential_energy_budget {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (R s a b t₁ c : ℝ) (hR : 0 < R) (hs : 0 < s) (ha : 0 < a)
    (hbt : b < t₁) (htc : t₁+s < c) :
    let K : Set (PParabolic.Space n × ℝ) := {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ Icc t₁ (t₁+s)
    let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall (2*R) ×ˢ Ioi b
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p (2*R) b (K.indicator (fun _ => a)) z).toReal
    ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω),
      PParabolic.IsWeakSupersolutionWith p Ω P G ∧ IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ z ∈ Ω, 0 ≤ P z ∧ P z ≤ a) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Ω) ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : Ω, φ.val z.val ∂μ) ∧
      (∀ ρ : Measure Ω, IsLocallyFiniteMeasure ρ → Measure.Regular ρ →
        (∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P H ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) = ∫ z : Ω, φ.val z.val ∂ρ) → ρ = μ) ∧
      μ.support ⊆ {z : Ω | z.val ∈ K} ∧ μ univ < ⊤ ∧
      μ univ = μ (Subtype.val ⁻¹' K) ∧
      Integrable (fun z => ‖G z‖ ^ p.val) (volume.restrict Ω) ∧
      (∫ z in Ω, ‖G z‖ ^ p.val) ≤ a * (μ (Subtype.val ⁻¹' K)).toReal ∧
      (∫ t in Ioi b, ∫ x in PParabolic.euclideanBall (2*R), ‖G (x,t)‖ ^ p.val) ≤
        a * (μ (Subtype.val ⁻¹' K)).toReal := by
  classical
  dsimp only
  let K : Set (PParabolic.Space n × ℝ) := {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} ×ˢ Icc t₁ (t₁+s)
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall (2*R) ×ˢ Ioi b
  have hball : IsCompact {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} := by
    rw [← PParabolic.Capacity.Internal.Capacity.closure_euclideanBall_source R hR]
    exact (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).isCompact_closure
  have hK : IsCompact K := hball.prod isCompact_Icc
  have h2R : 0 < 2*R := by linarith
  have hbc : b < c := by linarith
  have hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (2*R)) b c := by
    intro z hz
    have hx : PParabolic.spatialLength z.1 ≤ R := hz.1
    exact ⟨by change PParabolic.spatialLength z.1 < 2*R; linarith,
      hbt.trans_le hz.2.1,hz.2.2.trans_lt htc⟩
  let d : PParabolic.CapacityDatum n := ⟨2*R,b,c,a,K,h2R,hbc,ha,hK,hKQ⟩
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p (2*R) b (K.indicator (fun _ => a)) z).toReal
  obtain ⟨G,μ,hraw,hloc,hreg,hrep,_hcanonical,hsupp,hfin,henergy⟩ :=
    PParabolic.Capacity.Internal.Necessity.compact_potential_energy_source hn p (Or.inr hp) d
  change Measure Ω at μ
  change (∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume.restrict Ω) ≤
    ENNReal.ofReal a * μ univ at henergy
  have hbound := (PParabolic.Capacity.Internal.Necessity.compactPotential_properties hn p (Or.inr hp) d).2.1
  let : Measure.Regular μ := hreg
  have hmass : μ univ = μ (Subtype.val ⁻¹' K) := by
    apply measure_congr
    filter_upwards [μ.support_mem_ae_of_regular] with z hz
    exact propext (iff_of_true trivial (hsupp hz))
  have hEfin : (∫⁻ z, ENNReal.ofReal (‖G z‖ ^ p.val) ∂volume.restrict Ω) ≠ ⊤ := by
    apply ne_of_lt
    exact henergy.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  have hmeas : AEStronglyMeasurable (fun z => ‖G z‖ ^ p.val) (volume.restrict Ω) :=
    (hraw.1.2.1.norm.aemeasurable.pow_const p.val).aestronglyMeasurable
  have hnonneg : ∀ᵐ z ∂volume.restrict Ω, 0 ≤ ‖G z‖ ^ p.val :=
    Filter.Eventually.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have hint := PParabolic.Equation.Internal.LocalEnergy.Weak.integrable_of_nonneg_lintegral_ne_top hmeas hnonneg hEfin
  have hreal : (∫ z in Ω, ‖G z‖ ^ p.val) ≤ a * (μ univ).toReal := by
    have hRHS : ENNReal.ofReal (a * (μ univ).toReal) = ENNReal.ofReal a * μ univ := by
      rw [ENNReal.ofReal_mul ha.le]
      have hmf : ENNReal.ofReal ((μ univ).toReal) = μ univ := ENNReal.ofReal_toReal hfin.ne
      exact congrArg (fun x : ℝ≥0∞ => ENNReal.ofReal a * x) hmf
    have h := henergy
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg, ← hRHS] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ha.le ENNReal.toReal_nonneg)).mp h
  have hFubini : (∫ t in Ioi b, ∫ x in PParabolic.euclideanBall (2*R), ‖G (x,t)‖ ^ p.val) =
      ∫ z in Ω, ‖G z‖ ^ p.val := by
    have hi : Integrable (fun z : PParabolic.Space n × ℝ => ‖G z‖ ^ p.val)
        ((volume.restrict (PParabolic.euclideanBall (2*R))).prod (volume.restrict (Ioi b))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact hint
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod, Ω] using
      (integral_prod_symm _ hi).symm
  change ∃ (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (μ : Measure Ω),
    PParabolic.IsWeakSupersolutionWith p Ω P G ∧ IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
    (∀ z ∈ Ω, 0 ≤ P z ∧ P z ≤ a) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict Ω) ∧
      (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : Ω, φ.val z.val ∂μ) ∧
    (∀ ρ : Measure Ω, IsLocallyFiniteMeasure ρ → Measure.Regular ρ →
      (∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P H ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) = ∫ z : Ω, φ.val z.val ∂ρ) → ρ = μ) ∧
    μ.support ⊆ {z : Ω | z.val ∈ K} ∧ μ univ < ⊤ ∧
    μ univ = μ (Subtype.val ⁻¹' K) ∧
    Integrable (fun z => ‖G z‖ ^ p.val) (volume.restrict Ω) ∧
    (∫ z in Ω, ‖G z‖ ^ p.val) ≤ a * (μ (Subtype.val ⁻¹' K)).toReal ∧
    (∫ t in Ioi b, ∫ x in PParabolic.euclideanBall (2*R), ‖G (x,t)‖ ^ p.val) ≤
      a * (μ (Subtype.val ⁻¹' K)).toReal
  have huniq : ∀ ρ : Measure Ω, IsLocallyFiniteMeasure ρ → Measure.Regular ρ →
      (∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω P H ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P H φ.val z) = ∫ z : Ω, φ.val z.val ∂ρ) → ρ = μ := by
    have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall (2*R)).prod isOpen_Ioi
    obtain ⟨ρ₀,_hρ₀,hρ₀uniq⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ P (PParabolic.IsWeakSupersolutionWith.Internal.toOpenSupersolution (hu := hraw))
    have hμ : μ = ρ₀ := hρ₀uniq μ ⟨hloc,hreg,G,hraw.1.hasCoherentSpatialGradient,hrep⟩
    intro ρ hρloc hρreg hρrep
    exact (hρ₀uniq ρ ⟨hρloc,hρreg,hρrep⟩).trans hμ.symm
  refine ⟨G,μ,hraw,hloc,hreg,hbound,hrep,huniq,hsupp,hfin,hmass,hint,?_,?_⟩
  · rw [← hmass]
    exact hreal
  · rw [hFubini, ← hmass]
    exact hreal

end Wiener.Necessity
