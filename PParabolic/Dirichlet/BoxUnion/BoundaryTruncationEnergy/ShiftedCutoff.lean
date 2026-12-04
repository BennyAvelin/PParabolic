/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SmoothWeighted
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- For every admissible positive step, compose the shifted graph value with
the smooth entropy slope while keeping the cutoff at the unshifted time. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_smooth_unshifted_cutoff_endpoint_family {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {T : ℝ} (q : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T))
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) {ε δ ρ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) :
    let Hρ := {h : ℝ // 0 < h ∧ h < ρ}
    ∃ R : Hρ → PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → PParabolic.MixedGraph p hD,
      (∀ h : Hρ, MemLp (R h) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) ∧
      (∀ h : Hρ, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ),
        ((R h t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          χ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
            ((PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 q t).val.snd x)) ∧
      ∀ h : Hρ, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ), ∀ i : Fin n,
        (fun x => (R h t).val.fst.val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          χ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ)
            ((PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 q t).val.snd x) *
              (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 q t).val.fst.val.snd x i) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
            ((PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 q t).val.snd x) *
              fderiv ℝ χ (x,t.val) (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
  classical
  let Hρ := {h : ℝ // 0 < h ∧ h < ρ}
  have hex (h : Hρ) : ∃ w : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → PParabolic.MixedGraph p hD,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ),
        ((w t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          χ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
            ((PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 q t).val.snd x)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ), ∀ i : Fin n,
        (fun x => (w t).val.fst.val.snd x i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          χ (x,t.val) * (deriv (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ)
            ((PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 q t).val.snd x) *
              (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 q t).val.fst.val.snd x i) +
          PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
            ((PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 q t).val.snd x) *
              fderiv ℝ χ (x,t.val) (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
    have hshift := PParabolic.FunctionSpaces.Internal.Evolution.memLp_shiftedInnerTimeProfile p hρ hq h.property.1 h.property.2
    have hpaths := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_graph_smooth_entropy_weighted_path p hD hDb
      (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerTimeProfile hρ h.property.1 h.property.2 q) hshift χ hχ hcχ hε hδ
    rcases hpaths with ⟨_P,_hP,_hPv,_hPg,w,hw,hwv,hwg⟩
    exact ⟨w,hw,hwv,hwg⟩
  choose R hmem hval hgrad using hex
  exact ⟨R,hmem,hval,hgrad⟩

end Wiener.Resolutivity.Dirichlet
end
