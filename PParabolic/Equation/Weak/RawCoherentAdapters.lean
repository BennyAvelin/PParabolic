/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Equation.Weak.SignAndConstants
public import PParabolic.Analysis.Geometry.ComparisonTopology
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal NNReal
namespace Wiener.Comparison

open LocalEnergy.Weak in
theorem _root_.PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : AEStronglyMeasurable u (volume.restrict U))
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u G) : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
  refine ⟨hu, hG.1, ?_⟩
  intro D hD hc a b hab hQ
  have hcl : closure (PParabolic.spaceTimeCylinder D a b) ⊆ closure D ×ˢ Icc a b := by
    apply closure_minimal _ (isClosed_closure.prod isClosed_Icc)
    rintro y ⟨hyD, hya, hyb⟩
    exact ⟨subset_closure hyD, hya.le, hyb.le⟩
  have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder D a b)) :=
    (hc.prod isCompact_Icc).of_isClosed_subset isClosed_closure hcl
  exact hG.2 D hD a b hab hcompact (hcl.trans hQ)

open LocalEnergy.Weak in
theorem _root_.PParabolic.Equation.Internal.Comparison.openSupersolution_exists_raw {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSupersolution p U u) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.IsWeakSupersolutionWith p U u G := by
  obtain ⟨G, hG, hsign⟩ := hu.2
  exact ⟨G, PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hu.1.1 hG, hsign⟩

open LocalEnergy.Weak in
theorem _root_.PParabolic.Equation.Internal.Comparison.openSolution_neg_exists_raw {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSolution p U u) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U (fun z => -u z) G := by
  have hsub : PParabolic.IsWeakSubsolution p U u := by
    obtain ⟨G, hG, heq⟩ := hu.2
    exact ⟨hu.1, G, hG, fun φ _ => (heq φ).le⟩
  have hneg : PParabolic.IsWeakSupersolution p U (fun z => -u z) :=
    (PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U (fun z => -u z)).mpr
      (by simpa only [neg_neg] using hsub)
  exact PParabolic.Equation.Internal.Comparison.openSupersolution_exists_raw hneg

theorem _root_.PParabolic.Equation.Internal.Comparison.spatialBox_isOpen {n : ℕ} (a b : PParabolic.Space n) : IsOpen (PParabolic.Analysis.Comparison.spatialBox a b) := by
  change IsOpen {x : PParabolic.Space n | ∀ i, x ∈ (fun y : PParabolic.Space n => y i) ⁻¹' Ioo (a i) (b i)}
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))

theorem _root_.PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact {n : ℕ} (a b : PParabolic.Space n) :
    IsCompact (closure (PParabolic.Analysis.Comparison.spatialBox a b)) := by
  have hc : IsCompact (Set.pi univ (fun i : Fin n => Icc (a i) (b i))) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  intro x hx i _
  exact ⟨(hx i).1.le, (hx i).2.le⟩

theorem _root_.PParabolic.Equation.Internal.Comparison.comparisonBox_closure {n : ℕ} (a b : PParabolic.Space n) {s t : ℝ} (hst : s < t) :
    closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) = closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ Icc s t := by
  change closure (PParabolic.Analysis.Comparison.spatialBox a b ×ˢ Ioo s t) = _
  rw [closure_prod_eq, closure_Ioo hst.ne]

end Wiener.Comparison
