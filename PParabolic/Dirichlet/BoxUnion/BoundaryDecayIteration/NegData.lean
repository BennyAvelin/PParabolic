/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
import PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Equation.Evolution.TruncationDissipativity
import Mathlib.Tactic
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
open Classical

private theorem dd34_localBochner_neg {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U (fun z => -u z) := by
  refine ⟨hu.1.neg, ?_⟩
  intro D hD a b hab hc hsub
  have hclosure : closure (PParabolic.spaceTimeCylinder D a b) =
      closure D ×ˢ Icc a b := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq,
      closure_Ioo hab.ne]
  have hDcompact : IsCompact (closure D) := by
    have hcc := hc.image continuous_fst
    rw [hclosure, fst_image_prod _ (nonempty_Icc.mpr hab.le)] at hcc
    exact hcc
  have hDb : Bornology.IsBounded D := hDcompact.isBounded.subset subset_closure
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict,
      ← Measure.volume_eq_prod, PParabolic.spaceTimeCylinder]
  have hcylSub : PParabolic.spaceTimeCylinder D a b ⊆ U :=
    fun z hz => hsub (subset_closure hz)
  have hsmCyl : AEStronglyMeasurable u
      ((volume : Measure (PParabolic.Space n × ℝ)).restrict
        (PParabolic.spaceTimeCylinder D a b)) :=
    hu.1.mono_measure (Measure.restrict_mono hcylSub le_rfl)
  have hmeas : AEStronglyMeasurable u
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    rw [hmeasure]
    exact hsmCyl
  obtain ⟨z, hz, hzu⟩ := hu.2 D hD a b hab hc hsub
  obtain ⟨G,hG⟩ :=
    (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy p hD hDb a b u hmeas).1
      ⟨z,hz,hzu⟩
  have hnegEnergy := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hG))
  exact (PParabolic.Equation.Internal.SobolevFoundations.local_profile_iff_energy p hD hDb a b
    (fun y => -u y) hmeas.neg).2 ⟨(fun y => -G y),hnegEnergy⟩

private theorem dd34_coherent_neg {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) :
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (fun z => -u z)
      (fun z => -G z) := by
  refine ⟨hG.1.neg, ?_⟩
  intro D hD a b hab hc hsub
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := (hG.2 D hD a b hab hc hsub)))

private theorem dd34_weakEquation_neg {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hweak : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = 0) :
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -u z)
        (fun z => -G z) φ z) = 0 := by
  intro φ
  have hfun : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -u z)
      (fun z => -G z) φ = fun z => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.Internal.Evolution.pFlux_neg,
      inner_neg_left]
    ring
  rw [hfun, integral_neg, hweak φ]
  simp

private theorem dd34_inclusion_curve_neg {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (hD : IsOpen D)
    (w : ℝ → PParabolic.MixedGraph p hD) :
    (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w t)) =
      (fun t => -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t)) := by
  funext t
  simp [map_neg]

theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negated_graph_derivative {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (hD : IsOpen D) (a b : ℝ)
    (w : ℝ → PParabolic.MixedGraph p hD)
    (d : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hderiv : ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      (∫ t in Set.Ioo a b,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) =
        -(∫ t in Set.Ioo a b, d t v * φ t)) :
    ∀ (v : PParabolic.MixedGraph p hD) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Set.Ioo a b →
      (∫ t in Set.Ioo a b,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) =
        -(∫ t in Set.Ioo a b, (-d t) v * φ t) := by
  intro v φ hφ hcompact hsupport
  have hleft :
      (∫ t in Set.Ioo a b,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) =
      -(∫ t in Set.Ioo a b,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards with t
    simp [map_neg, inner_neg_left]
  calc
    _ = -(∫ t in Set.Ioo a b,
        inner ℝ (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t))
          (PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD v) * deriv φ t) := hleft
    _ = ∫ t in Set.Ioo a b, d t v * φ t := by
      rw [hderiv v φ hφ hcompact hsupport]
      simp
    _ = -(∫ t in Set.Ioo a b, (-d t) v * φ t) := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with t
      simp

/-- Negation preserves the original solution and its identified gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negated_solution_data {n : ℕ} (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M : ℝ)
    (hboch : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u)
    (hcoherent : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G)
    (hweak : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z) = 0)
    (hbound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict U, |u z| ≤ M) :
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G ∧
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U (fun z => -u z) ∧
    PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (fun z => -u z) (fun z => -G z) ∧
    (∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -u z)
        (fun z => -G z) φ z) = 0) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict U, |(-u) z| ≤ M) := by
  have hboundNeg : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict U, |(-u) z| ≤ M := by
    filter_upwards [hbound] with z hz
    change |-u z| ≤ M
    simpa only [abs_neg] using hz
  exact ⟨hcoherent,Wiener.Resolutivity.Dirichlet.dd34_localBochner_neg p U u hboch,
    Wiener.Resolutivity.Dirichlet.dd34_coherent_neg p U u G hcoherent,Wiener.Resolutivity.Dirichlet.dd34_weakEquation_neg p U u G hweak,hboundNeg⟩

/-- Negation preserves the graph path and its L2-valued inclusion. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negated_graph_path {n : ℕ} {D : Set (PParabolic.Space n)} (p : PParabolic.Exponent)
    (hD : IsOpen D) (a b : ℝ) (w : ℝ → PParabolic.MixedGraph p hD)
    (hwlp : MemLp w p.q (volume.restrict (Ioo a b)))
    (hwcont : ContinuousOn (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t)) (Icc a b)) :
    MemLp (-w) p.q (volume.restrict (Ioo a b)) ∧
    ContinuousOn (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-w) t)) (Icc a b) ∧
    (∀ t : ℝ, PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-w) t) = -PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (w t)) := by
  have hcontNeg : ContinuousOn (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD ((-w) t)) (Icc a b) := by
    change ContinuousOn (fun t => PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (-w t)) (Icc a b)
    rw [Wiener.Resolutivity.Dirichlet.dd34_inclusion_curve_neg p hD w]
    exact hwcont.neg
  refine ⟨hwlp.neg,hcontNeg,?_⟩
  intro t
  simpa only [Pi.neg_apply] using congrFun (Wiener.Resolutivity.Dirichlet.dd34_inclusion_curve_neg p hD w) t

/-- Negating the lift preserves local smoothness and reverses the boundary order. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_negated_lift_data {n : ℕ} (D : Set (PParabolic.Space n)) (a b k : ℝ)
    (Nbd : Set (PParabolic.Space n × ℝ)) (F : PParabolic.Space n × ℝ → ℝ)
    (hFsm : ∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
      closure D ×ˢ Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hForder : ∀ z ∈ (((frontier D ×ˢ Icc a b) ∪
      (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), k ≤ F z) :
    (∃ U : Set (PParabolic.Space n × ℝ), IsOpen U ∧
      closure D ×ˢ Icc a b ⊆ U ∧ ContDiffOn ℝ (⊤ : ℕ∞) (fun z => -F z) U) ∧
    (∀ z ∈ (((frontier D ×ˢ Icc a b) ∪
      (closure D ×ˢ ({a} : Set ℝ))) ∩ Nbd), -F z ≤ -k) := by
  obtain ⟨U,hU,hcontain,hF⟩ := hFsm
  refine ⟨⟨U,hU,hcontain,hF.neg⟩,?_⟩
  intro z hz
  exact neg_le_neg (hForder z hz)
end Wiener.Resolutivity.Dirichlet
