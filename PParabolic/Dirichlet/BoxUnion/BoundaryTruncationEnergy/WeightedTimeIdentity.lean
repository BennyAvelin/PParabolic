/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.PrimitiveTimeLimit
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.SqueezeTimeIdentity
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter Function MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The source middle quotient limit equals the negative weighted time
primitive integral for the same path and the original physical cutoff. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_middle_limit_weighted_identity {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {a T ρ ε δ : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) (hδ : 0 < δ) (Z : PParabolic.FunctionSpaces.Evolution.HPath D 0 T)
    (φ : PParabolic.Space n × ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (hsφ : tsupport φ ⊆ univ ×ˢ Ioo (a+ρ) (a+T-ρ)) (pair : ℝ)
    (hmiddle : Tendsto (fun h : {h : ℝ // 0 < h ∧ h < ρ} => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ), (∫ x in D,
      φ (x,a+t.val) * (((∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x),
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) - (∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x),
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) / h.val)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ))
      (Filter.comap (fun h : {h : ℝ // 0 < h ∧ h < ρ} => h.val) (nhdsWithin 0 (Ioi 0))) (𝓝 pair)) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) => ∫ x in D,
      (∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
        fderiv ℝ φ (x,a+t.val) ((0 : PParabolic.Space n),(1 : ℝ))) (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) ∧
    pair = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ), (∫ x in D,
      (∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
        fderiv ℝ φ (x,a+t.val) ((0 : PParabolic.Space n),(1 : ℝ))) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) := by
  let ψ : PParabolic.Space n × ℝ → ℝ := fun z => φ (z.1,a+z.2)
  let e : PParabolic.Space n × ℝ ≃ₜ PParabolic.Space n × ℝ := Homeomorph.addRight (0,a)
  have he : ψ = φ ∘ e := by
    funext z
    change φ (z.1,a+z.2) = φ (z+(0,a))
    congr 1
    apply Prod.ext <;> simp [add_comm]
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd))
  have hcψ : HasCompactSupport ψ := he ▸ hcφ.comp_homeomorph e
  have hsup : tsupport ψ ⊆ univ ×ˢ Ioo (0+ρ) (T-ρ) := by
    rw [he,tsupport_comp_eq_preimage]
    intro z hz
    have hz' : (z.1,a+z.2) ∈ tsupport φ := by
      change z+(0,a) ∈ tsupport φ at hz
      have heq : z+(0,a) = (z.1,a+z.2) := by
        apply Prod.ext <;> simp [add_comm]
      simpa only [heq] using hz
    have ht := (hsφ hz').2
    refine ⟨mem_univ _,?_⟩
    change a+ρ < a+z.2 ∧ a+z.2 < a+T-ρ at ht
    constructor <;> linarith [ht.1,ht.2]
  have hder (x : PParabolic.Space n) (t : ℝ) : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (x,t) =
      fderiv ℝ φ (x,a+t) ((0 : PParabolic.Space n),(1 : ℝ)) := by
    have hm : HasFDerivAt (fun z : PParabolic.Space n × ℝ => z+(0,a))
        (ContinuousLinearMap.id ℝ (PParabolic.Space n × ℝ)) (x,t) := (hasFDerivAt_id _).add_const _
    have hpoint : ((x,t) : PParabolic.Space n × ℝ) + (0,a) = (x,a+t) := by
      apply Prod.ext <;> simp [add_comm]
    have hf : HasFDerivAt φ (fderiv ℝ φ (x,a+t)) ((x,t)+(0,a)) :=
      hpoint.symm ▸ (hφ.differentiable (by simp) (x,a+t)).hasFDerivAt
    have hd := hf.comp (x,t) hm
    have hd' : HasFDerivAt ψ ((fderiv ℝ φ (x,a+t)).comp
        (ContinuousLinearMap.id ℝ (PParabolic.Space n × ℝ))) (x,t) := by
      have heq : ψ = φ ∘ (fun z : PParabolic.Space n × ℝ => z+(0,a)) := by
        funext z
        change φ (z.1,a+z.2) = φ (z+(0,a))
        congr 1
        apply Prod.ext <;> simp [add_comm]
      rw [heq]
      exact hd
    change fderiv ℝ ψ (x,t) (0,1) = _
    rw [hd'.fderiv]
    rfl
  have ht := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_primitive_inner_window_time_limit hD hDb hρ hε hδ Z ψ hψ hcψ hsup
  have hi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (0+ρ) (T-ρ) => ∫ x in D,
      (∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
        fderiv ℝ φ (x,a+t.val) ((0 : PParabolic.Space n),(1 : ℝ))) (PParabolic.FunctionSpaces.Evolution.timeMeasure (0+ρ) (T-ρ)) := by
    simpa only [hder] using ht.1
  have hlim := ht.2
  simp only [ψ,hder] at hlim
  let _ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_positive_step_filter_neBot hρ
  exact ⟨hi,tendsto_nhds_unique hmiddle hlim⟩

end Wiener.Resolutivity.Dirichlet
end
