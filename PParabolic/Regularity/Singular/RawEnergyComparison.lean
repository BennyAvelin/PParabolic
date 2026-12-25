/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.GeneralPositiveSetExpansion
public import PParabolic.Regularity.Degenerate.InitialTraceQuarterExpansion
public import PParabolic.Regularity.Hot.DyadicStage
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Singular.RawOscillationSource
public import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.Regularity.Hot.OneStep
import PParabolic.Regularity.Singular.Comparison.OrderedLateral
import PParabolic.Equation.Weak.Trace.LocalPath
import PParabolic.Equation.Weak.Trace.Coherence
import PParabolic.Regularity.Singular.Mass.Restart
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import PParabolic.Regularity.Singular.OscillationExhaustion
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution

/-- Fubini for the actual raw tensor test on an energy cylinder. -/
private theorem raw_tensor_integral_decomposition
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {a c : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G)
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a c =>
      -(∫ x, u (x,t.val)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => θ t.val*
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure D))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest φ θ) y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) =
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
        -(∫ x, u (x,t.val)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c)+
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, θ t.val*
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c
  let ψ := PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest φ θ
  have hψ := PParabolic.Equation.Internal.LocalEnergy.Weak.contDiff_tensorTest hφ hθ
  have hcψ := PParabolic.Equation.Internal.LocalEnergy.Weak.hasCompactSupport_tensorTest hcφ hcθ
  let fT := fun y : PParabolic.Space n × ℝ => -u y*(φ y.1*deriv θ y.2)
  let fF := fun y : PParabolic.Space n × ℝ => θ y.2*inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1)
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr
    hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a c)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a c))))
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hTi : Integrable fT μ := by
    have h := hE.value_memLp.neg.integrable_mul (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative hψ hcψ p.dual.q μ)
    apply h.congr
    exact ae_of_all _ (fun y => by
      change -u y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest φ θ) y = fT y
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest (hφ.of_le (by simp)) (hθ.of_le (by simp))])
  have hFi : Integrable fF μ := by
    have h := PParabolic.Equation.Internal.integrable_pFlux_inner p hE.gradient_memLp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient hψ hcψ p.q μ)
    apply h.congr
    exact ae_of_all _ (fun y => by
      change inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.tensorTest φ θ) y) = fF y
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest (hφ.of_le (by simp)) (hθ.of_le (by simp)),inner_smul_right])
  have hTin (t : ℝ) : (∫ x, fT (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      -(∫ x, u (x,t)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t := by
    calc
      _ = ∫ x, -(u (x,t)*φ x)*deriv θ t ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        apply integral_congr_ae
        exact ae_of_all _ (fun _ => by dsimp only [fT]; ring)
      _ = _ := by rw [integral_mul_const,integral_neg]
  have hFin (t : ℝ) : (∫ x, fF (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      θ t*(∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    dsimp only [fF]
    rw [integral_const_mul]
  have hTreal := hTi.integral_prod_right.congr (ae_of_all _ hTin)
  have hFreal := hFi.integral_prod_right.congr (ae_of_all _ hFin)
  refine ⟨memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time (memLp_one_iff_integrable.mpr hTreal)),
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time (memLp_one_iff_integrable.mpr hFreal)),?_⟩
  have hTEq : (∫ y, fT y ∂μ) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
      -(∫ x, u (x,t.val)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    change (∫ y, fT y ∂(volume.restrict D).prod (volume.restrict (Ioo a c))) = _
    rw [integral_prod_symm fT hTi,← integral_subtype_comap measurableSet_Ioo]
    exact integral_congr_ae (ae_of_all _ (fun t => hTin t.val))
  have hFEq : (∫ y, fF y ∂μ) = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, θ t.val*
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    change (∫ y, fF y ∂(volume.restrict D).prod (volume.restrict (Ioo a c))) = _
    rw [integral_prod_symm fF hFi,← integral_subtype_comap measurableSet_Ioo]
    exact integral_congr_ae (ae_of_all _ (fun t => hFin t.val))
  have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ = fun y => fT y+fF y := by
    funext y
    rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,PParabolic.Equation.Internal.LocalEnergy.Weak.testTimeDerivative_tensorTest (hφ.of_le (by simp)) (hθ.of_le (by simp)),
      PParabolic.Equation.Internal.LocalEnergy.Weak.testSpatialGradient_tensorTest (hφ.of_le (by simp)) (hθ.of_le (by simp)),inner_smul_right]
  change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ y ∂μ) = _
  rw [heq,integral_add hTi hFi,hTEq,hFEq]


/-- The raw supersolution sign for the actual derivative and physical flux. -/
private theorem raw_tensor_dual_sign
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (hraw : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a c) u G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G)
    (d F : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hder : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (θ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (∫ x, u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hphys : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      F t v = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : PParabolic.Space n → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ D)
    (hφ0 : ∀ x, 0 ≤ φ x) (hv : v.scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hcθ : HasCompactSupport θ)
    (hsθ : tsupport θ ⊆ Ioo a c) (hθ0 : ∀ t, 0 ≤ θ t)
    (hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => θ t.val • v) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) :
    0 ≤ ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
      d t (θ t.val • v)+F t (θ t.val • v) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
  let vφ := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth (hn := hn) (p := p) (ho := ho) (hb := hb) φ hφ hcφ hsφ
  have hvφ : vφ.scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_scalar_ae φ hφ hcφ hsφ
  have hveq : v = vφ := PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective (Lp.ext (hv.trans hvφ.symm))
  have hvgrad : v.gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] PParabolic.FunctionSpaces.smoothSpatialGradient φ := by
    rw [hveq]
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_gradient_ae φ hφ hcφ hsφ
  have hderφ : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
      (∫ x, u (x,t.val)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
    rw [← hder v θ hθ hcθ hsθ]
    apply integral_congr_ae
    filter_upwards with t
    congr 1
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    rw [hx]
  have hTdual : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c,
      -(∫ x, u (x,t.val)*φ x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    simp_rw [neg_mul]
    rw [integral_neg,hderφ,neg_neg]
  have hDi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hd hm
  have hFi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hF hm
  have hDeq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t (θ t.val • v) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by
      change d t (θ t.val • v) = d t v*θ t.val
      rw [map_smul,smul_eq_mul,mul_comm])
  have hFeq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, F t (θ t.val • v) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, θ t.val*
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    apply integral_congr_ae
    filter_upwards [hphys] with t ht
    rw [map_smul,smul_eq_mul,ht v]
    congr 1
    apply integral_congr_ae
    filter_upwards [hvgrad] with x hx
    rw [hx]
  have hdecomp := (raw_tensor_integral_decomposition hb hE φ hφ hcφ θ hθ hcθ).2.2
  have hpos := hraw.2 (PParabolic.Equation.Internal.LocalEnergy.Weak.compactTensorTest φ hφ hcφ hsφ θ hθ hcθ hsθ)
    (fun y => mul_nonneg (hφ0 y.1) (hθ0 y.2))
  have hmeasure : volume.restrict (D ×ˢ Ioo a c) = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hmeasure] at hpos
  rw [integral_add hDi hFi,hDeq,hFeq,← hTdual,← hdecomp]
  exact hpos

/-- Nonnegative Bochner tests with interior time support retain the raw sign. -/
private theorem raw_dual_nonlinear_sign
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (hraw : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a c) u G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G)
    (d F : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hder : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (θ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (∫ x, u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hphys : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      F t v = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (ψ t).scalarLp x)
    (htemp : ∃ α β : ℝ, a < α ∧ α < β ∧ β < c ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, t.val ∉ Icc α β → ψ t = 0) :
    Integrable (fun t => d t (ψ t)+F t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      0 ≤ ∫ t, d t (ψ t)+F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
  obtain ⟨Ld,hLd⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_integral_dual_functional (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) p d hd
  obtain ⟨LF,hLF⟩ := PParabolic.Regularity.Internal.LocalEnergy.Hot.exists_integral_dual_functional (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) p F hF
  let L : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) →L[ℝ] ℝ := -(Ld+LF)
  have hevalneg (f : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
      (hf : MemLp f p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) :
      L (hf.toLp f) = -(∫ t, d t (f t)+F t (f t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
    change -(Ld (hf.toLp f)+LF (hf.toLp f)) = _
    rw [hLd,hLF,integral_add (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hd hf)
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hF hf)]
  have htest : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, ∀ φ : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
      (v.scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ) →
      ∀ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∀ t, 0 ≤ θ t) → ∀ hm : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a c => θ t.val • v) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c),
      L (hm.toLp (fun t => θ t.val • v)) ≤ 0 := by
    intro v φ hφ hcφ hsφ hφ0 hv θ hθ hcθ hsθ hθ0 hm
    rw [hevalneg]
    exact neg_nonpos.mpr (raw_tensor_dual_sign hraw hE d F hd hF hder hphys
      v φ hφ hcφ hsφ hφ0 hv θ hθ hcθ hsθ hθ0 hm)
  have hL := PParabolic.Equation.Internal.Evolution.nonpos_of_nonpos_smooth_tensors_source hn p ho hb a c L htest ψ hψ hnonneg htemp
  rw [hevalneg] at hL
  exact ⟨(PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hd hψ).add
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hF hψ),neg_nonpos.mp hL⟩


/-- Exhausting the time interval extends the favorable residual sign to every
nonnegative energy test, including tests which reach the time endpoints. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.raw_dual_sign
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} (hac : a < c)
    (hraw : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a c) u G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G)
    (d F : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hder : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (θ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (∫ x, u (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hphys : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      F t v = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D)
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (ψ t).scalarLp x) :
    Integrable (fun t => d t (ψ t)+F t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) ∧
      0 ≤ ∫ t, d t (ψ t)+F t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
  let f := fun t : PParabolic.FunctionSpaces.Evolution.Time a c => d t (ψ t)+F t (ψ t)
  have hi : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hd hψ).add
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hF hψ)
  let δ := fun j : ℕ => (c-a)/4 * (1/((j:ℝ)+1))
  have hδ (j : ℕ) : 0 < δ j := by dsimp only [δ]; positivity
  have hδle (j : ℕ) : δ j ≤ (c-a)/4 := by
    have hden : (1:ℝ) ≤ (j:ℝ)+1 := by linarith only [show (0:ℝ) ≤ (j:ℝ) from Nat.cast_nonneg j]
    have hinv : 1/((j:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr hden
    exact (mul_le_mul_of_nonneg_left hinv (by linarith only [hac])).trans_eq (mul_one _)
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0))
  let K := fun j => {t : PParabolic.FunctionSpaces.Evolution.Time a c | t.val ∈ Icc (a+δ j) (c-δ j)}
  have hK (j : ℕ) : MeasurableSet (K j) :=
    measurableSet_Icc.preimage measurable_subtype_coe
  have hsign (j : ℕ) : 0 ≤ ∫ t, (K j).indicator f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c := by
    have hψj := hψ.indicator (hK j).nullMeasurableSet
    have hpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ ((K j).indicator ψ t).scalarLp x := by
      filter_upwards [hnonneg] with t ht
      by_cases htk : t ∈ K j
      · rw [indicator_of_mem htk]; exact ht
      · rw [indicator_of_notMem htk, PParabolic.FunctionSpaces.DirichletSpace.scalarLp_zero]
        exact (Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)).mono (fun x hx => hx.symm.le)
    have htemp : ∃ α β : ℝ, a < α ∧ α < β ∧ β < c ∧
        ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, t.val ∉ Icc α β → (K j).indicator ψ t = 0 := by
      refine ⟨a+δ j,c-δ j,by linarith only [hδ j],
        by linarith only [hδle j,hac],by linarith only [hδ j],?_⟩
      exact Eventually.of_forall (fun t ht => indicator_of_notMem (show t ∉ K j from ht) ψ)
    have hs := (Wiener.LocalEnergy.Singular.raw_dual_nonlinear_sign hraw hE d F hd hF hder hphys
      ((K j).indicator ψ) hψj hpos htemp).2
    convert hs using 1
    apply integral_congr_ae
    filter_upwards [] with t
    by_cases ht : t ∈ K j
    · rw [indicator_of_mem ht,indicator_of_mem ht]
    · rw [indicator_of_notMem ht,indicator_of_notMem ht]
      simp only [map_zero,add_zero]
  have ht : Tendsto (fun j => ∫ t, (K j).indicator f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c)
      atTop (𝓝 (∫ t, f t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c)) := by
    apply tendsto_integral_of_dominated_convergence (fun t => ‖f t‖)
      (fun j => hi.aestronglyMeasurable.indicator (hK j)) hi.norm
    · intro j
      exact Eventually.of_forall (fun t => norm_indicator_le_norm_self _ _)
    · apply Eventually.of_forall
      intro t
      have hsmall := hδlim.eventually (gt_mem_nhds
        (lt_min (sub_pos.mpr t.property.1) (sub_pos.mpr t.property.2)))
      apply tendsto_const_nhds.congr'
      filter_upwards [hsmall] with j hj
      have hmem : t ∈ K j := by
        change a+δ j ≤ t.val ∧ t.val ≤ c-δ j
        constructor <;> linarith only [lt_of_lt_of_le hj (min_le_left _ _),
          lt_of_lt_of_le hj (min_le_right _ _)]
      exact (indicator_of_mem hmem f).symm
  exact ⟨hi,ge_of_tendsto ht (Eventually.of_forall hsign)⟩

/-- The residual of an actual full-energy raw supersolution is nonnegative
on each nonnegative Bochner test, on one full-measure time set. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.raw_full_energy_residual_nonneg
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a c : ℝ} {U : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hac : a < c)
    {P : PParabolic.FunctionSpaces.Evolution.HPath D a c} {z : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (hraw : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a c) U G)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c U G)
    (hPr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val))
    (hGr : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => G (x,t.val))
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c))
    (hpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (ψ t).scalarLp x) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      0 ≤ d t (ψ t) + ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x))
        ((ψ t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let g := fun t => (z t).val.snd
  have hg : MemLp g p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    he.1.of_le (((WithLp.continuous_snd p.q _ _).comp continuous_subtype_val).comp_aestronglyMeasurable he.1.aestronglyMeasurable)
      (Eventually.of_forall (fun t => WithLp.norm_snd_le _ (z t).val))
  let K := PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual (hn := hn) (p := p) (ho := ho) (hb := hb)
  let F := fun t => K (PParabolic.Equation.Internal.pFluxLp p (g t))
  have hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    K.comp_memLp' (PParabolic.Equation.Internal.Evolution.memLp_flux_profile_source p D a c g hg)
  have hphys : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      F t v = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val))) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [hGr] with t ht
    intro v
    rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
    apply integral_congr_ae
    filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (g t),ht] with x hx hgx
    rw [hx,hgx]
  have hder : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (θ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo a c →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, (∫ x, U (x,t.val)*v.scalarLp x ∂PParabolic.FunctionSpaces.spatialMeasure D)*deriv θ t.val
        ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) = -(∫ t : PParabolic.FunctionSpaces.Evolution.Time a c, d t v*θ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c) := by
    intro v θ hθ hcθ hsθ
    rw [← he.2.2.2 v θ hθ hcθ hsθ]
    apply integral_congr_ae
    filter_upwards [hPr] with t ht
    congr 1
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht,PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp v] with x hx hvx
    change U (x,t.val)*v.scalarLp x =
      inner ℝ (P.interior t x) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v x)
    rw [hx,hvx]
    exact mul_comm _ _
  let f := fun t => d t (ψ t)+F t (ψ t)
  have hi : Integrable f (PParabolic.FunctionSpaces.Evolution.timeMeasure a c) :=
    (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing he.2.1 hψ).add
      (PParabolic.FunctionSpaces.Internal.Evolution.integrable_positivePart_dual_pairing hF hψ)
  have hnonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, 0 ≤ f t := by
    apply ae_nonneg_of_forall_setIntegral_nonneg hi
    intro E hEmeas _hEfinite
    have hψE := hψ.indicator hEmeas.nullMeasurableSet
    have hposE : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ (E.indicator ψ t).scalarLp x := by
      filter_upwards [hpos] with t ht
      by_cases htx : t ∈ E
      · rw [indicator_of_mem htx]; exact ht
      · rw [indicator_of_notMem htx,PParabolic.FunctionSpaces.DirichletSpace.scalarLp_zero]
        exact (Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)).mono (fun x hx => hx.symm.le)
    have hsign := (PParabolic.Regularity.Internal.LocalEnergy.Singular.raw_dual_sign hac hraw hE d F he.2.1 hF hder hphys
      (E.indicator ψ) hψE hposE).2
    rw [← integral_indicator hEmeas]
    convert hsign using 1
    apply integral_congr_ae
    filter_upwards [] with t
    by_cases ht : t ∈ E
    · rw [indicator_of_mem ht,indicator_of_mem ht]
    · rw [indicator_of_notMem ht,indicator_of_notMem ht]
      simp only [map_zero,add_zero]
  filter_upwards [hnonneg] with t ht
  change 0 ≤ d t (ψ t)+F t (ψ t) at ht
  convert ht using 1
  congr 1
  rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply]
  apply integral_congr_ae
  filter_upwards [PParabolic.Equation.Internal.coeFn_pFluxLp p (g t)] with x hx
  rw [hx]
end Wiener.LocalEnergy.Singular
