/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.MassMinimumTailComposition
import PParabolic.Perron.Capacity.BoundedCanonicalBridge
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
namespace Wiener.Capacity
open Set MeasureTheory Filter Wiener
open LocalEnergy.Weak Wiener.Comparison
open scoped Topology ENNReal ContDiff

/-- Mass comparison for the uniquely represented source Riesz measures. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.mass_minimum_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c : ℝ) (hR : 0 < R) (hbc : b < c)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKΩ : K ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (U v : PParabolic.Space n × ℝ → ℝ)
    (hUcont : ContinuousOn U (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hUsuper : PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.continuationCylinder R b) (fun z => (U z : EReal)))
    (hUbound : ∃ M : ℝ, ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ U z ∧ U z ≤ M)
    (hgap : (1 : EReal) < ⨅ z : K, (U z.val : EReal))
    (hcont : ∀ T : ℝ, b < T → ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (hbottom : ∀ x ∈ closure (PParabolic.euclideanBall R), U (x,b) = 0)
    (hlateral : ∀ T : ℝ, b < T → ∀ x ∈ frontier (PParabolic.euclideanBall R),
      ∀ t ∈ Icc b T, U (x,t) = 0)
    (hhom : ∀ T : ℝ, c < T → PParabolic.IsWeakSolution p (PParabolic.euclideanBall R ×ˢ Ioo c T) U)
    (hvweak : PParabolic.IsWeakSupersolution p (PParabolic.Analysis.Comparison.continuationCylinder R b) v)
    (hvcanon : ∀ z : PParabolic.Analysis.Comparison.continuationCylinder R b,
      PParabolic.essLiminf (PParabolic.Analysis.Comparison.continuationCylinder R b) v z = (v z.val : EReal))
    (hvbound : ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ v z ∧ v z ≤ 1) :
    let Ω := PParabolic.Analysis.Comparison.continuationCylinder R b
    ∃ μU μv : Measure Ω,
      IsLocallyFiniteMeasure μU ∧ Measure.Regular μU ∧
      IsLocallyFiniteMeasure μv ∧ Measure.Regular μv ∧
      (∃ GU : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω U GU ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU φ) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U GU φ z) = ∫ z : Ω, φ.val z.val ∂μU) ∧
      (∃ Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v Gv ∧
        ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ) (volume.restrict Ω) ∧
          (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v Gv φ z) = ∫ z : Ω, φ.val z.val ∂μv) ∧
      (∀ ρ : Measure Ω, IsLocallyFiniteMeasure ρ ∧ Measure.Regular ρ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω U G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω, Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U G φ z) = ∫ z : Ω, φ.val z.val ∂ρ) → ρ = μU) ∧
      (∀ ρ : Measure Ω, IsLocallyFiniteMeasure ρ ∧ Measure.Regular ρ ∧
        (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω v G ∧
          ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω, Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ) (volume.restrict Ω) ∧
            (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ z) = ∫ z : Ω, φ.val z.val ∂ρ) → ρ = μv) ∧
      μv (Subtype.val ⁻¹' K) ≤ μU univ := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have htail := PParabolic.Capacity.Internal.Capacity.mass_minimum_tail_pairing_and_mass_source hn p hp R b c hR hbc K hK hKΩ U v
    hUcont hUsuper hUbound hgap hcont hbottom hlateral hhom hvweak hvcanon hvbound
  dsimp only at htail
  obtain ⟨_ε,_C,_ζ,μU,_μw,μv,GU,_Gw,Gv,_hε,_hεinf,_hKstrict,_hCeq,_hCc,_hCΩ,_hKC,_hζ,_hζc,_hζs,
    _hζ01,_hζone,_houtside,_hderiv,hμUloc,hμUreg,_hμwloc,_hμwreg,hμvloc,hμvreg,
    hGU,_hGw,hGv,hμUrep,_hμwrep,hμvrep,_hpair,_hpair0,hKm,hμwBound,hintEq,hμUBound⟩ := htail
  have hUabs : ∃ M : ℝ, ∀ z ∈ Ω, |U z| ≤ M := by
    obtain ⟨M, hM⟩ := hUbound
    refine ⟨M, ?_⟩
    intro z hz
    rw [abs_of_nonneg (hM z hz).1]
    exact (hM z hz).2
  have hUweak := ((PParabolic.Perron.Internal.Comparison.bounded_canonical_bridge_source hn p hp Ω hΩ).1 U hUsuper hUabs).1
  obtain ⟨μU₀,_hμU₀,huniqU⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ U hUweak
  obtain ⟨μv₀,_hμv₀,huniqv⟩ := PParabolic.existsUnique_rieszMeasure p Ω hΩ v hvweak
  have hUeq : μU = μU₀ := huniqU μU ⟨hμUloc,hμUreg,GU,hGU,hμUrep⟩
  have hveq : μv = μv₀ := huniqv μv ⟨hμvloc,hμvreg,Gv,hGv,hμvrep⟩
  refine ⟨μU,μv,hμUloc,hμUreg,hμvloc,hμvreg,⟨GU,hGU,hμUrep⟩,
    ⟨Gv,hGv,hμvrep⟩,?_,?_,?_⟩
  · intro ρ hρ
    exact (huniqU ρ hρ).trans hUeq.symm
  · intro ρ hρ
    exact (huniqv ρ hρ).trans hveq.symm
  · exact hKm.trans_le (hμwBound.trans (hintEq.le.trans hμUBound))


end Wiener.Capacity
