/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.ShiftedIdentity
public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- Assuming `hq` gives integrability and `hshared` identifies the graph's scalar component with
the positive part of `Z`, the fixed-cutoff upper-endpoint family has the stated `L^q` bounds and
almost-everywhere value formula along the shifted path. -/
private theorem source_smooth_unshifted_endpoint_identified {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {T : ℝ} (q : PParabolic.FunctionSpaces.Evolution.Time 0 T → PParabolic.MixedGraph p hD)
    (hq : MemLp q p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T)) (Z : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T, (q t).val.snd = Lp.posPart (Z.interior t))
    (χ : PParabolic.Space n × ℝ → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hcχ : HasCompactSupport χ) {ε δ ρ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 < ρ) :
    let Hρ := {h : ℝ // 0 < h ∧ h < ρ}
    ∃ R : Hρ → PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) → PParabolic.MixedGraph p hD,
      (∀ h : Hρ, MemLp (R h) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))) ∧
      ∀ h : Hρ, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ),
        ((R h t).val.snd : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x =>
          χ (x,t.val) * PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ
            (Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x) := by
  have hs (r : ℝ) : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ (max r 0) = PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r := by
    by_cases hr : 0 ≤ r
    · rw [max_eq_left hr]
    · have hz := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox_spec hε hδ).2.2.1
      rw [max_eq_right (le_of_not_ge hr), hz 0 le_rfl, hz r (le_of_not_ge hr)]
  have hfamily := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_smooth_unshifted_cutoff_endpoint_family p hD hDb q hq χ hχ hcχ hε hδ hρ
  rcases hfamily with ⟨R,hmem,hval,_hgrad⟩
  refine ⟨R,hmem,?_⟩
  intro h
  have hshift := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.source_positive_graph_shifted_identification p hD q Z hshared hρ h.property.1 h.property.2
  filter_upwards [hval h,hshift] with t ht hqZ
  have hpos := Lp.coeFn_posPart (Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t))
  filter_upwards [ht,hpos] with x hx hp
  rw [hx,hqZ.2,hp,hs]

end Wiener.Resolutivity.Dirichlet
end
