/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.PositivePartCutoff
public import PParabolic.Equation.Weak.JointTest
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
public import PParabolic.Equation.Evolution.PositiveDifferenceTestDensity
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.HasCompactSmoothDifferenceInequality
end Wiener.Evolution.HasCompactSmoothDifferenceInequality


/-! The original compact smooth joint difference inequality, with physical
test gradients, implies admissibility of temporal cutoffs. All forcing profiles
remain arbitrary elements of the original dual. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal ContDiff
namespace Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The source difference inequality on nonnegative compact smooth joint tests.
The compatible V profile denotes the spatial test class; scalar-value
injectivity makes it unique almost everywhere. -/
@[expose] def _root_.PParabolic.Equation.Internal.Evolution.HasCompactSmoothDifferenceInequality
    (u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (ut vt F : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) : Prop :=
  ∀ φ : PParabolic.Space n × ℝ → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D ×ˢ Ioo b T →
    (∀ y, 0 ≤ φ y) →
    ∀ ψ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (ψ t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ (x,t.val)) →
      (∫ t, (ut t-vt t) (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) +
        (∫ t, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x)-PParabolic.Equation.pFlux p ((v t).val.snd x))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t.val)) ∂PParabolic.FunctionSpaces.spatialMeasure D
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ ∫ t, F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T

theorem _root_.PParabolic.Equation.Internal.Evolution.smooth_joint_section_gradient {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (r : ℝ) (x : PParabolic.Space n) :
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun z => φ (z,r)) x =
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,r) := by
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun z => φ (z,r)) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
    fderiv ℝ φ (x,r) (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  have hd := ((hφ.differentiable (by norm_num)) (x,r)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) r x))
  change HasFDerivAt (fun z : PParabolic.Space n => φ (z,r)) _ x at hd
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]

theorem _root_.PParabolic.Equation.Internal.Evolution.dirichlet_gradient_eq_joint_test {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D ×ˢ Ioo b T) (r : ℝ)
    (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hz : z.scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ (x,r)) :
    z.gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,r) := by
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => φ (x,r)) :=
    hφ.comp (contDiff_id.prodMk contDiff_const)
  have hcompact : HasCompactSupport (fun x : PParabolic.Space n => φ (x,r)) := by
    apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_fst)
    intro x hx
    exact ⟨(x,r), subset_tsupport φ hx, rfl⟩
  have hsupp : tsupport (fun x : PParabolic.Space n => φ (x,r)) ⊆ D := by
    have hsub : tsupport (fun x : PParabolic.Space n => φ (x,r)) ⊆
        (fun x : PParabolic.Space n => (x,r)) ⁻¹' tsupport φ :=
      closure_minimal (fun _ hx => subset_tsupport φ hx)
        ((isClosed_tsupport φ).preimage (continuous_id.prodMk continuous_const))
    exact fun x hx => (hs (hsub hx)).1
  let zφ := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p)
    (ho := ho) (hb := hb) (fun x => φ (x,r)) hsm hcompact hsupp
  have hvalue : zφ.scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ (x,r) :=
    ((hsm.continuous.memLp_of_hasCompactSupport hcompact).restrict D).coeFn_toLp
  have he : z = zφ := PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective (Lp.ext (hz.trans hvalue.symm))
  rw [he]
  have hg : zφ.gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => φ (x,r)) :=
    (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hsm hcompact).coeFn_toLp
  exact hg.mono fun x hx => hx.trans (PParabolic.Equation.Internal.Evolution.smooth_joint_section_gradient hφ r x)

theorem _root_.PParabolic.Equation.Internal.Evolution.flux_difference_apply_joint_test
    (u v : PParabolic.Sobolev p ho) {φ : PParabolic.Space n × ℝ → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D ×ˢ Ioo b T) (r : ℝ)
    (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hz : z.scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ (x,r)) :
    PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p u.val.snd-PParabolic.Equation.Internal.pFluxLp p v.val.snd) z =
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p (u.val.snd x)-PParabolic.Equation.pFlux p (v.val.snd x))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,r)) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
  apply integral_congr_ae
  filter_upwards [PParabolic.Equation.Internal.Evolution.dirichlet_gradient_eq_joint_test hφ hc hs r z hz,
    Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p u.val.snd) (PParabolic.Equation.Internal.pFluxLp p v.val.snd),
    PParabolic.Equation.Internal.coeFn_pFluxLp p u.val.snd, PParabolic.Equation.Internal.coeFn_pFluxLp p v.val.snd] with x hg hsub hu hv
  rw [hsub, Pi.sub_apply, hu, hv, hg]

/-- Extension of the literal physical-gradient weak inequality. -/
theorem _root_.PParabolic.Equation.Internal.Evolution.HasCompactSmoothDifferenceInequality.extend
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (hbt : b < T)
    {u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {ut vt F : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hut : MemLp ut p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hvt : MemLp vt p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hineq : PParabolic.Equation.Internal.Evolution.HasCompactSmoothDifferenceInequality u v ut vt F)
    (ψ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (ψ t).scalarLp x)
    (hsupp : ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val ∉ Icc a c → ψ t = 0) :
    Integrable (fun t => (ut t-vt t) (ψ t) +
      PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
        (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd-PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun t => F t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    (∫ t, (ut t-vt t) (ψ t) + PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd-PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      ∫ t, F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  apply PParabolic.Equation.Internal.Evolution.source_positive_difference_test_extension hn p D ho hb hl b T hbt
    u v hu hv ut vt F hut hvt hF ?_ ψ hψ hpos hsupp
  intro φ hφ hc hs hnonneg η hη hval
  have h := hineq φ hφ hc hs hnonneg η hη hval
  let _ := p.holder_conjugate
  have hd : Integrable (fun τ => (ut τ-vt τ) (η τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 (hut.sub hvt) hη)
  obtain ⟨hi,_⟩ := PParabolic.Equation.Internal.Evolution.source_difference_test_pairings_integrable hn p ho hb b T
    u v hu hv ut vt F hut hvt hF η hη
  have hf : Integrable (fun τ => PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p (u τ).val.snd-PParabolic.Equation.Internal.pFluxLp p (v τ).val.snd) (η τ)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (hi.sub hd).congr (Eventually.of_forall fun τ => add_sub_cancel_left _ _)
  rw [integral_add hd hf]
  convert h using 1
  congr 1
  apply integral_congr_ae
  filter_upwards [hval] with t ht
  exact PParabolic.Equation.Internal.Evolution.flux_difference_apply_joint_test (u t) (v t) hφ hc hs t.val (η t) ht

/-- Multiplying an admissible V profile by the affine cutoff preserves Lp. -/
private theorem memLp_affineTimeCutoff_smul
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (s t δ : ℝ) :
    MemLp (fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ τ.val • w τ)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  apply hw.norm.mono'
    (((PParabolic.FunctionSpaces.Internal.Evolution.continuous_affineTimeCutoff s t δ).comp continuous_subtype_val).aestronglyMeasurable.smul hw.aestronglyMeasurable)
  apply Eventually.of_forall
  intro τ
  change ‖PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ τ.val • w τ‖ ≤ ‖w τ‖
  rw [norm_smul, Real.norm_of_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_nonneg _ _ _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_le_one _ _ _ _)

private theorem affineTimeCutoff_smul_nonneg
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hpos : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (w τ).scalarLp x)
    (s t δ : ℝ) :
    ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ τ.val • w τ).scalarLp x := by
  filter_upwards [hpos] with τ hτ
  rw [PParabolic.FunctionSpaces.DirichletSpace.scalarLp_smul]
  filter_upwards [hτ, Lp.coeFn_smul (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ τ.val) (w τ).scalarLp] with x hx he
  rw [he, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_nonneg _ _ _ _) hx

/-- Testing with the piecewise affine cutoff times the original admissible
profile. The hypothesis remains the original compact smooth joint inequality. -/
private theorem HasCompactSmoothDifferenceInequality.affine_cutoff
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (hbt : b < T)
    {u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {ut vt F : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hut : MemLp ut p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hvt : MemLp vt p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hineq : PParabolic.Equation.Internal.Evolution.HasCompactSmoothDifferenceInequality u v ut vt F)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hpos : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (w τ).scalarLp x)
    (s t δ : ℝ) (hbs : b < s) (hst : s < t) (htT : t < T) (hδ : 0 < δ) :
    (∫ τ, ((ut τ-vt τ) (w τ) + PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p (u τ).val.snd-PParabolic.Equation.Internal.pFluxLp p (v τ).val.snd) (w τ)) *
      PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤
      ∫ τ, F τ (w τ) * PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ τ.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
  let ψ := fun τ : PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ τ.val • w τ
  have hψ := memLp_affineTimeCutoff_smul hw s t δ
  have hsupp : ∃ a c : ℝ, b < a ∧ a < c ∧ c < T ∧
      ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, τ.val ∉ Icc a c → ψ τ = 0 := by
    refine ⟨s,t,hbs,hst,htT,Eventually.of_forall fun τ hτ => ?_⟩
    have hz : PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff s t δ τ.val = 0 := by
      by_cases hs : τ.val ≤ s
      · exact PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_eq_zero_of_le hδ hs
      · exact PParabolic.FunctionSpaces.Internal.Evolution.affineTimeCutoff_eq_zero_of_ge hδ
          (le_of_not_gt (fun ht => hτ ⟨(not_le.mp hs).le,ht.le⟩))
    dsimp only [ψ]
    rw [hz,zero_smul]
  have h := (hineq.extend hl hbt hu hv hut hvt hF ψ hψ
    (affineTimeCutoff_smul_nonneg hpos s t δ) hsupp).2.2
  simpa only [ψ, map_smul, smul_eq_mul, ← mul_add, mul_comm] using h

/-- All flux and arbitrary dual-forcing integrals pass to the actual interior
interval. This is independent of the temporal chain rule. -/
theorem _root_.PParabolic.Equation.Internal.Evolution.HasCompactSmoothDifferenceInequality.interior_interval
    (hl : PParabolic.Analysis.HasLipschitzBoundary D) (hbt : b < T)
    {u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    {ut vt F : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hut : MemLp ut p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hvt : MemLp vt p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hineq : PParabolic.Equation.Internal.Evolution.HasCompactSmoothDifferenceInequality u v ut vt F)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hpos : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (w τ).scalarLp x)
    (s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hbs : b < s.val) (hst : s.val < t.val) (htT : t.val < T) :
    (∫ τ, (ut τ-vt τ) (w τ) + PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p (u τ).val.snd-PParabolic.Equation.Internal.pFluxLp p (v τ).val.snd) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) ≤
      ∫ τ, F τ (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  obtain ⟨hi,hf⟩ := PParabolic.Equation.Internal.Evolution.source_difference_test_pairings_integrable hn p ho hb b T
    u v hu hv ut vt F hut hvt hF w hw
  let ε := fun j : ℕ => 1/((j : ℝ)+1)
  have hε (j : ℕ) : 0 < ε j := by dsimp only [ε]; positivity
  have hlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_of_tendsto_of_tendsto
    (PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_affineTimeCutoff hi hε hlim s t)
    (PParabolic.FunctionSpaces.Internal.Evolution.tendsto_integral_affineTimeCutoff hf hε hlim s t)
    (Eventually.of_forall fun j => (Wiener.Evolution.HasCompactSmoothDifferenceInequality.affine_cutoff (hineq := hineq) hl hbt hu hv hut hvt hF hw hpos
      s.val t.val (ε j) hbs hst htT (hε j)))

end Wiener.Evolution
end
