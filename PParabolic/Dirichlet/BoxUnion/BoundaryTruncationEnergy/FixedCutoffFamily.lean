/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.FixedCutoffGraphLimit
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.CutoffVector
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.familyGraphNAG {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedAddCommGroup (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.familyGraphNS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    NormedSpace ℝ (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p hD
local instance _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.familyGraphCS {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) :
    CompleteSpace (PParabolic.MixedGraph p hD) := PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p hD

/-- A bounded source graph path admits one lower test and all fixed-cutoff
shifted upper tests, with their strong all-step mixed-graph limit. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_bounded_graph_fixed_cutoff_family {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T ρ : ℝ} (hρ : 0 < ρ)
    (P : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hD)
    (hP : MemLp P p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (B : ℝ) (hB : ∀ t, ‖PParabolic.FunctionSpaces.Internal.sourceMixedInclusion p hD (P t)‖ ≤ B)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) :
    let Hρ := {h : ℝ // 0 < h ∧ h < ρ}
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.MixedGraph p hD,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ (x,t.val) * (P t).val.snd x) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).val.fst.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          φ (x,t.val) • (P t).val.fst.val.snd x + (P t).val.fst.val.fst x •
            PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ (y,t.val)) x) ∧
      ∃ R : Hρ → PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ) → PParabolic.MixedGraph p hD,
        (∀ h, MemLp (R h) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))) ∧
        (∀ h, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ),
          ((R h t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
            φ (x,t.val) * (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 P t).val.snd x) ∧
        Tendsto (fun h : Hρ => eLpNorm (R h - PParabolic.FunctionSpaces.Internal.Evolution.innerTimeProfile hρ w) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)))
          (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0))) (𝓝 0) := by
  classical
  have hlower := @PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_bounded_graph_cutoff_vector n p D hD hDb b T P hP B hB φ hφ hcφ
  rcases hlower with ⟨w,hw,hwv,hwg⟩
  let Hρ := {h : ℝ // 0 < h ∧ h < ρ}
  have hex (h : Hρ) := @PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_bounded_graph_cutoff_vector n p D hD hDb (b+ρ) (T-ρ)
    (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 P)
    (PParabolic.FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile p hρ hP h.property.1 h.property.2)
    B (fun t => hB (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTime hρ h.property.1 h.property.2 t)) φ hφ hcφ
  choose R hR hRv hRg using hex
  have ht : Tendsto (fun h : Hρ => h.val)
      (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0))) (𝓝 0) :=
    Filter.tendsto_comap.mono_right nhdsWithin_le_nhds
  exact ⟨w,hw,hwv,hwg,R,hR,hRv,
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_fixed_cutoff_graph_translation_limit p hD hρ (fun h : Hρ => h.property.1)
      (fun h : Hρ => h.property.2) ht φ hφ hcφ P w hP hw hwv hwg R hR hRv hRg⟩

end Wiener.Resolutivity.Dirichlet
end
