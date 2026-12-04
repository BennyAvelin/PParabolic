/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.PrimitiveShiftedSections
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.WindowFubini
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.DiscretePrimitiveLimit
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

/-- Time integration by parts for the literal primitive of the same H path,
on the inner window and over all admissible positive steps. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_primitive_inner_window_time_limit {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b T ρ ε δ : ℝ}
    (hρ : 0 < ρ) (hε : 0 < ε) (hδ : 0 < δ) (Z : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ univ ×ˢ Ioo (b+ρ) (T-ρ)) :
    let Hρ := {h : ℝ // 0 < h ∧ h < ρ}
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ) => ∫ x in D,
      (∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (x,t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) ∧
    Tendsto (fun h : Hρ => ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ), (∫ x in D,
      ψ (x,t.val) * (((∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x),
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) - (∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x),
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) / h.val)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ))
      (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0)))
      (𝓝 (-(∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ), (∫ x in D,
        (∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (x,t.val)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)))) := by
  have hp := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_global_primitive_shifted_sections hD hDb hε hδ hρ Z
  obtain ⟨W,hW,hWzero,hsec⟩ := hp
  let G : ℝ → PParabolic.Space n × ℝ → ℝ := fun h y =>
    (h⁻¹ * (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h W y - W y)) * ψ y
  let K : PParabolic.Space n × ℝ → ℝ := fun y => W y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have htop : MemLp ψ ∞ volume := hψ.continuous.memLp_of_hasCompactSupport hcψ
  have hdtcont : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ) :=
    (hψ1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hdtcompact : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ) := hcψ.fderiv_apply ℝ (0,1)
  have hdttop : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ) ∞ volume :=
    hdtcont.memLp_of_hasCompactSupport hdtcompact
  have hGi (h : ℝ) : Integrable (G h) volume := by
    have hshift : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate h W) volume :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.spatialTimeTranslate_measurePreserving volume h).integrable_comp_of_integrable hW
    have hi := ((hshift.sub hW).const_mul h⁻¹).smul_of_top_right htop
    convert hi using 1
    funext y
    simp only [G, Pi.mul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hKi : Integrable K volume := by
    have hi := hW.smul_of_top_right hdttop
    convert hi using 1
    funext y
    simp only [K, Pi.mul_apply, smul_eq_mul]
    ring
  have hGsup (h : ℝ) : support (G h) ⊆ D ×ˢ Ioo (b+ρ) (T-ρ) := by
    intro y hy
    by_contra hn
    by_cases hx : y.1 ∈ D
    · have ht : y.2 ∉ Ioo (b+ρ) (T-ρ) := fun hyt => hn ⟨hx,hyt⟩
      have hnot : y ∉ tsupport ψ := fun hh => ht (hsψ hh).2
      have hz : ψ y = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hy (by simp [G,hz])
    · have hz : W y = 0 := hWzero y (by simp [hx])
      have hz' : W (y.1,y.2+h) = 0 := hWzero _ (by simp [hx])
      exact hy (by simp [G, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate,hz,hz'])
  have hKsup : support K ⊆ D ×ˢ Ioo (b+ρ) (T-ρ) := by
    intro y hy
    by_contra hn
    by_cases hx : y.1 ∈ D
    · have ht : y.2 ∉ Ioo (b+ρ) (T-ρ) := fun hyt => hn ⟨hx,hyt⟩
      have hnot : y ∉ tsupport ψ := fun hh => ht (hsψ hh).2
      have hd : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hh => hnot ((tsupport_fderiv_apply_subset ℝ (0,1)) hh))
      exact hy (by simp [K,hd])
    · have hz : W y = 0 := hWzero y (by simp [hx])
      exact hy (by simp [K,hz])
  have hKf := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_integral_inner_window_of_support K hKi hKsup
  let Hρ := {h : ℝ // 0 < h ∧ h < ρ}
  let hbase : Hρ := ⟨ρ/2,by constructor <;> linarith⟩
  have hKsec : (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ) => ∫ x in D, K (x,t.val)) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)] fun t => ∫ x in D,
      (∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (x,t.val) := by
    filter_upwards [hsec hbase] with t ht
    apply integral_congr_ae
    filter_upwards [ht.1] with x hx
    simp only [K,hx]
  have hKint : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ) => ∫ x in D,
      (∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (x,t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ)) := hKf.2.1.congr hKsec
  have hKeq : (∫ y, K y) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ), (∫ x in D,
      (∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (x,t.val)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ) :=
    hKf.2.2.trans (integral_congr_ae hKsec)
  have hGeq (h : Hρ) : (∫ y, G h.val y) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time (b+ρ) (T-ρ), (∫ x in D,
      ψ (x,t.val) * (((∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Internal.Evolution.shiftedInnerClosedTime hρ h.property.1 h.property.2 t) x),
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) - (∫ r in (0 : ℝ)..(Z (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.FunctionSpaces.Internal.Evolution.innerTime hρ t)) x),
        PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r)) / h.val)) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (b+ρ) (T-ρ) := by
    rw [(PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_integral_inner_window_of_support (G h.val) (hGi h.val) (hGsup h.val)).2.2]
    apply integral_congr_ae
    filter_upwards [hsec h] with t ht
    apply integral_congr_ae
    filter_upwards [ht.1,ht.2] with x hx hx'
    simp only [G, PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.timeTranslate,hx,hx',div_eq_mul_inv]
    ring
  have hlim := (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_integral_discrete_primitive_all_steps hW hψ1 hcψ).comp
    (Filter.tendsto_comap : Tendsto (fun h : Hρ => h.val)
      (Filter.comap (fun h : Hρ => h.val) (nhdsWithin 0 (Ioi 0))) (nhdsWithin 0 (Ioi 0)))
  refine ⟨hKint,?_⟩
  simpa only [Function.comp_def, ← hGeq, ← hKeq, G, K] using hlim

end Wiener.Resolutivity.Dirichlet
end
