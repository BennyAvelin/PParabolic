/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.Supersolutions.Classes
import PParabolic.Supersolutions.Resolutivity.Perron.CanonicalLowerRepresentative
import PParabolic.Supersolutions.Resolutivity.Perron.LowerSemicontinuousComparison
import PParabolic.Supersolutions.Resolutivity.Perron.PointwiseSuperparabolicOrder
import PParabolic.Supersolutions.Majorants
import PParabolic.Obstacle.Reduction.BoundedReduction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron


public section
noncomputable section

open Set MeasureTheory Wiener
open scoped Topology ENNReal

namespace Wiener.Resolutivity.Perron

/-- Assuming `hmu` makes `u` measurable, `hu` makes it a weak supersolution,
and `hloc` gives local essential boundedness, the canonical lower representative
on `U` extends to a superparabolic function on the ambient space. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Perron.weak_supersolution_to_superparabolic_D7 {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (hmu : Measurable u)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hloc : ∀ z : U, ∃ O : Set (PParabolic.Space n × ℝ), IsOpen O ∧ z.val ∈ O ∧ O ⊆ U ∧
      ∃ M : ℝ, ∀ᵐ y ∂volume.restrict O, |u y| ≤ M) :
    ∃ v : PParabolic.Space n × ℝ → EReal,
      (∀ z : U, v z.val = PParabolic.essLiminf U u z) ∧
      PParabolic.IsSuperparabolic p U v := by
  classical
  obtain ⟨_hformula, hfinite, hLscReal, hAEreal⟩ :=
    PParabolic.Supersolutions.Internal.Resolutivity.Perron.canonical_lower_representative_D6 hn p U hU u hmu hu hloc
  let v : PParabolic.Space n × ℝ → EReal :=
    Function.extend (Subtype.val : U → PParabolic.Space n × ℝ)
      (PParabolic.essLiminf U u) (fun _ => 0)
  have hv (z : U) : v z.val = PParabolic.essLiminf U u z :=
    Subtype.val_injective.extend_apply _ _ z
  have hfinite_top (z : U) :
      PParabolic.essLiminf U u z ≠ ⊤ := (hfinite z).2
  have hfinite_bot (z : U) :
      PParabolic.essLiminf U u z ≠ ⊥ := (hfinite z).1
  have hvreal (z : U) :
      v z.val = ((PParabolic.essLiminf U u z).toReal : EReal) := by
    rw [hv z]
    exact (EReal.coe_toReal (hfinite_top z) (hfinite_bot z)).symm
  have hrestrictLsc : LowerSemicontinuous (fun z : U => v z.val) := by
    have hEq : (fun z : U => v z.val) =
        (fun z : U => ((PParabolic.essLiminf U u z).toReal : EReal)) :=
      funext hvreal
    rw [hEq]
    change LowerSemicontinuous
      ((fun r : ℝ => (r : EReal)) ∘
        (fun z : U => (PParabolic.essLiminf U u z).toReal))
    exact continuous_coe_real_ereal.comp_lowerSemicontinuous hLscReal
      EReal.coe_strictMono.monotone
  have hvLsc : LowerSemicontinuousOn v U :=
    lowerSemicontinuous_restrict_iff.mp hrestrictLsc
  have hvbot : ∀ z ∈ U, v z ≠ ⊥ := by
    intro z hz
    rw [hv ⟨z, hz⟩]
    exact hfinite_bot ⟨z, hz⟩
  have hvtop : U ⊆ closure {z | z ∈ U ∧ v z ≠ ⊤} := by
    intro z hz
    exact subset_closure ⟨hz, by
      rw [hv ⟨z, hz⟩]
      exact hfinite_top ⟨z, hz⟩⟩
  have hvAE : ∀ᵐ y ∂volume.restrict U, v y = (u y : EReal) := by
    filter_upwards [hAEreal, ae_restrict_mem hU.measurableSet] with y hEq hy
    let z : U := ⟨y, hy⟩
    calc
      v y = PParabolic.essLiminf U u z := hv z
      _ = ((PParabolic.essLiminf U u z).toReal : EReal) :=
        (EReal.coe_toReal (hfinite_top z) (hfinite_bot z)).symm
      _ = (u y : EReal) := congrArg (fun r : ℝ => (r : EReal)) (hEq hy)
  refine ⟨v, hv, hvLsc, hvbot, hvtop, ?_⟩
  intro a b s t hab hst hclosure h hc hp hbd z hz
  let D : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox a b
  have hDopen : IsOpen D := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a b
  have hDb : Bornology.IsBounded D :=
    (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a b).isBounded.subset subset_closure
  have hC : closure D ×ˢ Icc s t ⊆ U := by
    rw [← PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
    exact hclosure
  have hcC : ContinuousOn h (closure D ×ˢ Icc s t) := by
    rw [← PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
    exact hc
  have hQeq : PParabolic.Analysis.Comparison.comparisonBox a b s t = PParabolic.spaceTimeCylinder D s t := by
    ext y
    simp [D, PParabolic.Analysis.Comparison.comparisonBox, PParabolic.Analysis.Comparison.spatialBox, PParabolic.spaceTimeCylinder]
  have hpQ : PParabolic.IsPParabolic p (PParabolic.spaceTimeCylinder D s t) h := by
    rw [← hQeq]
    exact hp
  rcases hpQ with ⟨_, hweak⟩
  rcases hweak with ⟨hEnergy, G, hG, hEq⟩
  have hsub : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D s t) h :=
    ⟨hEnergy, G, hG, fun φ _ => (hEq φ).le⟩
  have hbd' : ∀ y ∈ (closure D ×ˢ {s}) ∪ (frontier D ×ˢ Icc s t),
      (h y : EReal) ≤ v y := by
    simpa only [D, PParabolic.Analysis.Comparison.comparisonBoundary] using hbd
  have hAEorder : ∀ᵐ y ∂volume.restrict (PParabolic.spaceTimeCylinder D s t), h y ≤ u y :=
    PParabolic.Supersolutions.Internal.Resolutivity.Perron.d71_lower_semicontinuous_representative_comparison hn p U hU u hu v hvLsc hvAE
      D hDopen hDb s t hst hC h hcC hsub hbd'
  have hOopen : IsOpen (PParabolic.Analysis.Comparison.comparisonBox a b s t) := by
    change IsOpen (PParabolic.Analysis.Comparison.spatialBox a b ×ˢ Ioo s t)
    exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a b).prod isOpen_Ioo
  have hOU : PParabolic.Analysis.Comparison.comparisonBox a b s t ⊆ U :=
    fun y hy => hclosure (subset_closure hy)
  have hAEorder' : ∀ᵐ y ∂volume.restrict (PParabolic.Analysis.Comparison.comparisonBox a b s t), h y ≤ u y := by
    simpa only [hQeq] using hAEorder
  have hcontO : ContinuousOn h (PParabolic.Analysis.Comparison.comparisonBox a b s t) :=
    hc.mono subset_closure
  let F : C(PParabolic.Analysis.Comparison.comparisonBox a b s t, ℝ) :=
    ⟨fun y => h y.val, continuousOn_iff_continuous_domRestrict.mp hcontO⟩
  have hFU : ∀ᵐ y ∂volume.restrict (PParabolic.Analysis.Comparison.comparisonBox a b s t),
      ∀ hy : y ∈ PParabolic.Analysis.Comparison.comparisonBox a b s t, F ⟨y, hy⟩ ≤ u y := by
    filter_upwards [hAEorder'] with y hle
    intro hy
    exact hle
  have hpoint := PParabolic.Supersolutions.Internal.PotentialTheory.perron_D8_pointwise_order
    hn U hU u hmu (PParabolic.Analysis.Comparison.comparisonBox a b s t) hOopen hOU F hFU
  have hzU : z ∈ U := hclosure (subset_closure hz)
  have hsource := hpoint ⟨z, hz⟩
  change (h z : EReal) ≤ PParabolic.essLiminf U u ⟨z, hzU⟩ at hsource
  rw [hv ⟨z, hzU⟩]
  exact hsource

end Wiener.Resolutivity.Perron
