/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.FunctionSpaces.ParabolicSobolev.SmoothProfileDensity
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Equation.Weak.Testing.TestTimeDerivative
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Weak.WeakTruncation
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.Analysis.TestFunctions.BoundedSupremum
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Regularity.Power.JointCutoff

/-! The finite cylinder source action and its exact smooth test norm. -/

@[expose] public section
set_option autoImplicit false
set_option linter.style.haveILetI false

open MeasureTheory
open scoped ContDiff ENNReal
open PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution

noncomputable section
namespace PParabolic.FunctionSpaces.Internal.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
  {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- The time derivative of a compactly supported smooth test is integrable at
the conjugate exponent on a finite cylinder over a bounded spatial domain. -/
theorem memLp_time_derivative_compact_smooth
    (b T : ℝ) (hD : Bornology.IsBounded D)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    MemLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (z.1, z.2.val))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let d := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
  letI : IsFiniteMeasure μ :=
    PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure hD b T
  have hdcont : Continuous d := by
    change Continuous (fun z => fderiv ℝ φ z (0, 1))
    exact (hφ.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hdc : HasCompactSupport d := hcφ.fderiv_apply ℝ (0, 1)
  have hrange : IsCompact (Set.range d) := hdc.isCompact_range hdcont
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hrange.isBounded
  have hdBound (z : PParabolic.Space n × ℝ) : ‖d z‖ ≤ C + ‖d 0‖ := by
    have hdist : dist (d z) (d 0) ≤ C :=
      hC (Set.mem_range_self z) (Set.mem_range_self 0)
    calc
      ‖d z‖ = ‖(d z - d 0) + d 0‖ := by congr 1; ring
      _ ≤ ‖d z - d 0‖ + ‖d 0‖ := norm_add_le _ _
      _ = dist (d z) (d 0) + ‖d 0‖ := by
        simp [Real.dist_eq, Real.norm_eq_abs]
      _ ≤ C + ‖d 0‖ := by linarith
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun z => d (z.1, z.2.val)
  have hfcont : Continuous f := by
    exact hdcont.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))
  exact MemLp.of_bound hfcont.aestronglyMeasurable (C + ‖d 0‖)
    (Filter.Eventually.of_forall fun z => hdBound (z.1, z.2.val))

/-- A fixed scalar space-time Fubini isometry for the finite-horizon source
construction. Its choice is independent of all smooth tests and profiles. -/

private theorem finite_profile_scalarSpaceTime_eq
    (b T : ℝ) (Φ : PParabolic.Space n × ℝ → ℝ)
    (fΦ : MemLp (fun z : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T => Φ (z.1, z.2.val)) p.q
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (Z : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hZslice : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      ∃ (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => Φ (x, t.val)))
        (hcψ : HasCompactSupport (fun x => Φ (x, t.val)))
        (hsψ : tsupport (fun x => Φ (x, t.val)) ⊆ D),
        Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb)
          (fun x => Φ (x, t.val)) hψ hcψ hsψ) :
    let U := hZ.toLp Z
    (PParabolic.FunctionSpaces.Internal.Evolution.scalarSpaceTimeLpEquivIteratedLp (n := n) (p := p)
      (D := D) (hb := hb) b T).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap.compLpL
        p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) U) =
      fΦ.toLp (fun z => Φ (z.1, z.2.val)) := by
  dsimp
  apply (PParabolic.FunctionSpaces.Internal.Evolution.scalarSpaceTimeLpEquivIteratedLp (n := n) (p := p)
    (D := D) (hb := hb) b T).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  let scalarPath :
      Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ]
      Lp (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap.compLpL
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  let U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hZ.toLp Z
  have hscalar :=
    PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap.coeFn_compLpL U
  have he := PParabolic.FunctionSpaces.Internal.Evolution.scalarSpaceTimeLpEquivIteratedLp_ae_sections
    (n := n) (p := p) (D := D) (hb := hb) b T
    (fΦ.toLp fun z => Φ (z.1, z.2.val))
  have hΦsections :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections
      (μ := PParabolic.FunctionSpaces.spatialMeasure D)
      (ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) fΦ.coeFn_toLp
  filter_upwards [hscalar, hZ.coeFn_toLp, he, hΦsections]
    with t htScalar htZ htE htΦ
  obtain ⟨hψ, hcψ, hsψ, hZt⟩ := hZslice t
  rw [htZ, hZt] at htScalar
  rw [htScalar]
  apply Lp.ext
  have hsLp :
      (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb)
        (fun x => Φ (x, t.val)) hψ hcψ hsψ).scalarLp =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D] fun x => Φ (x, t.val) :=
    ((hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D).coeFn_toLp
  filter_upwards [htE, htΦ, hsLp] with x hxE hxΦ hxSlice
  calc
    (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := ho) (hb := hb)
      (fun x => Φ (x, t.val)) hψ hcψ hsψ).scalarLp x = Φ (x, t.val) := hxSlice
    _ = (fΦ.toLp (fun z => Φ (z.1, z.2.val))) (x, t) := hxΦ.symm
    _ = (PParabolic.FunctionSpaces.Internal.Evolution.scalarSpaceTimeLpEquivIteratedLp (n := n) (p := p)
      (D := D) (hb := hb) b T (fΦ.toLp fun z => Φ (z.1, z.2.val))) t x := hxE.symm

set_option linter.style.haveILetI false in

private theorem finite_compact_smooth_memLp
    (b T : ℝ) (hD : Bornology.IsBounded D) (Φ : PParabolic.Space n × ℝ → ℝ)
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hcΦ : HasCompactSupport Φ) :
    MemLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
      Φ (z.1, z.2.val)) p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ :=
    fun z => Φ (z.1, z.2.val)
  letI : IsFiniteMeasure μ :=
    PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure hD b T
  have hfcont : Continuous f := hΦ.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp
    (hcΦ.isCompact_range hΦ.continuous).isBounded
  have hbound (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) :
      ‖f z‖ ≤ C + ‖Φ 0‖ := by
    have hdist : dist (f z) (Φ 0) ≤ C :=
      hC (Set.mem_range_self _) (Set.mem_range_self _)
    calc
      ‖f z‖ = ‖(f z - Φ 0) + Φ 0‖ := by congr 1; ring
      _ ≤ ‖f z - Φ 0‖ + ‖Φ 0‖ := norm_add_le _ _
      _ = dist (f z) (Φ 0) + ‖Φ 0‖ := by
        simp [Real.dist_eq, Real.norm_eq_abs]
      _ ≤ C + ‖Φ 0‖ := by linarith
  exact MemLp.of_bound hfcont.aestronglyMeasurable (C + ‖Φ 0‖)
    (Filter.Eventually.of_forall hbound)

/-- The Bochner norm power of a smooth profile equals its spatial-gradient energy. -/
theorem finite_profile_gradient_energy
    (b T : ℝ) (U : Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (Φ : PParabolic.Space n × ℝ → ℝ)
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hcΦ : HasCompactSupport Φ)
    (Z : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hU : U = hZ.toLp Z)
    (hZslice : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      ∃ (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => Φ (x, t.val)))
        (hcψ : HasCompactSupport (fun x => Φ (x, t.val)))
        (hsψ : tsupport (fun x => Φ (x, t.val)) ⊆ D),
        Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb)
          (fun x => Φ (x, t.val)) hψ hcψ hsψ) :
    ENNReal.ofReal ‖U‖ ^ p.val =
      ∫⁻ z,
        ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Φ
            (z.1, z.2.val)‖ ^ p.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let grad : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.HilbertVec n := fun z =>
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Φ (z.1, z.2.val)
  let hgrad : MemLp grad p.q μ := by
    letI : IsFiniteMeasure μ :=
      PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure hb b T
    apply MemLp.of_eval_piLp
    intro i
    let fi : PParabolic.Space n × ℝ → ℝ := fun y =>
      fderiv ℝ Φ y (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
    have hfi : Continuous fi := by
      exact (hΦ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcfi : HasCompactSupport fi :=
      hcΦ.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp
      (hcfi.isCompact_range hfi).isBounded
    have hcomp : Continuous (fun z : PParabolic.Space n ×
        PParabolic.FunctionSpaces.Evolution.Time b T => fi (z.1, z.2.val)) :=
      hfi.comp (continuous_fst.prodMk
        (continuous_subtype_val.comp continuous_snd))
    apply MemLp.of_bound hcomp.aestronglyMeasurable (C + ‖fi 0‖)
    exact Filter.Eventually.of_forall fun z => by
      calc
        ‖fi (z.1, z.2.val)‖ = ‖(fi (z.1, z.2.val) - fi 0) + fi 0‖ := by congr 1; ring
        _ ≤ ‖fi (z.1, z.2.val) - fi 0‖ + ‖fi 0‖ := norm_add_le _ _
        _ = dist (fi (z.1, z.2.val)) (fi 0) + ‖fi 0‖ := by
          simp [Real.dist_eq, Real.norm_eq_abs]
        _ ≤ C + ‖fi 0‖ := add_le_add
          (hC (Set.mem_range_self _) (Set.mem_range_self _)) le_rfl
  let e : Lp (PParabolic.HilbertVec n) p.q μ ≃ₗᵢ[ℝ]
      Lp (Lp (PParabolic.HilbertVec n) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D)) p.q ν :=
    Classical.choose
      (PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
        (D := D) hb b T (E := PParabolic.HilbertVec n) p)
  have he := (Classical.choose_spec
    (PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
      (D := D) hb b T (E := PParabolic.HilbertVec n) p)).1
  let timeGrad := PParabolic.FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry
    (hn := hn) (p := p) (ho := ho) (hb := hb) b T
  let G := e.symm.toLinearIsometry.comp timeGrad
  have hiter : timeGrad U = e (hgrad.toLp grad) := by
    apply Lp.ext
    have hTU := PParabolic.FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry_ae
      (hn := hn) (p := p) (ho := ho) (hb := hb) b T U
    have hE := he (hgrad.toLp grad)
    have hgradSections := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections
      (μ := PParabolic.FunctionSpaces.spatialMeasure D) (ν := ν)
      hgrad.coeFn_toLp
    have hUae : ∀ᵐ t ∂ν, U t = Z t := by
      filter_upwards [hZ.coeFn_toLp] with t ht
      rw [hU]
      exact ht
    filter_upwards [hTU, hE, hUae, hgradSections] with t hTUt hEt hUt hgradt
    obtain ⟨hψ, hcψ, hsψ, hZt⟩ := hZslice t
    have hgradientLp := PParabolic.FunctionSpaces.DirichletSpace.gradientLp_ofSupportedSmooth
      (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      (fun x => Φ (x, t.val)) hψ hcψ hsψ
    have hsliceAE :
        ((PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb)
          (fun x => Φ (x, t.val)) hψ hcψ hsψ).gradientLp :
          PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D]
          PParabolic.FunctionSpaces.smoothSpatialGradient
            (fun x => Φ (x, t.val)) := by
      rw [hgradientLp]
      exact (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
        (D := D) p hψ hcψ).coeFn_toLp
    apply Lp.ext
    filter_upwards [hEt, hsliceAE, hgradt] with x hEx hslice hgradx
    calc
      timeGrad U t x = (U t).gradientLp x := by rw [hTUt]
      _ = (Z t).gradientLp x := by rw [hUt]
      _ = (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb)
        (fun x => Φ (x, t.val)) hψ hcψ hsψ).gradientLp x := by rw [hZt]
      _ = PParabolic.FunctionSpaces.smoothSpatialGradient
        (fun x => Φ (x, t.val)) x := hslice
      _ = grad (x, t) := by
        dsimp [grad]
        exact PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
          (hΦ.differentiable (by simp) (x, t.val))
      _ = (hgrad.toLp grad) (x, t) := hgradx.symm
      _ = (e (hgrad.toLp grad) t) x := by
        simpa only [e] using hEx.symm
  have hsections : (G U : Lp (PParabolic.HilbertVec n) p.q μ) = hgrad.toLp grad := by
    apply e.injective
    change e (e.symm (timeGrad U)) = e (hgrad.toLp grad)
    rw [e.apply_symm_apply]
    exact hiter
  have hnorm : ‖U‖ = ‖hgrad.toLp grad‖ := by
    rw [← G.norm_map U, hsections]
  have hInt : Integrable (fun z => ‖grad z‖ ^ p.val) μ := by
    have hr := hgrad.norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne'
      ENNReal.ofReal_ne_top
    exact memLp_one_iff_integrable.mp (by
      simpa only [PParabolic.Exponent.q_toReal] using hr)
  calc
    ENNReal.ofReal ‖U‖ ^ p.val = ENNReal.ofReal (‖U‖ ^ p.val) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg U) p.pos.le]
    _ = ENNReal.ofReal (‖hgrad.toLp grad‖ ^ p.val) := by rw [hnorm]
    _ = ENNReal.ofReal (∫ z, ‖(hgrad.toLp grad : _ → _) z‖ ^ p.val ∂μ) := by
      rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p (hgrad.toLp grad)]
    _ = ENNReal.ofReal (∫ z, ‖grad z‖ ^ p.val ∂μ) := by
      congr 1
      exact integral_congr_ae (hgrad.coeFn_toLp.fun_comp fun v => ‖v‖ ^ p.val)
    _ = ∫⁻ z, ENNReal.ofReal (‖grad z‖ ^ p.val) ∂μ :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt
        (Filter.Eventually.of_forall fun z => by positivity)
    _ = ∫⁻ z, ENNReal.ofReal ‖grad z‖ ^ p.val ∂μ := by
      congr 1
      funext z
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (grad z)) p.pos.le]

/-- AKP Section 2.3: the smooth
competitor's actual time derivative defines a continuous functional on the
finite-horizon fixed gradient-norm Bochner carrier. The sign is chosen so that
integration by parts identifies it with `∫ φ ∂ₜψ` for interior tests. -/

noncomputable def finiteSmoothSourceAction
    (b T : ℝ) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ := by
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  letI : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  letI : IsFiniteMeasure μ :=
    PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure hb b T
  let hR := memLp_time_derivative_compact_smooth (n := n)
    (p := p) (D := D) b T hb φ hφ hcφ
  let R : Lp ℝ p.dual.q μ := hR.neg.toLp
    (fun z => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
      (z.1, z.2.val))
  let scalarPath : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q ν →L[ℝ]
      Lp (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q ν :=
    PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap.compLpL p.q ν
  let e : Lp ℝ p.q μ ≃ₗᵢ[ℝ]
      Lp (Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) p.q ν :=
    PParabolic.FunctionSpaces.Internal.Evolution.scalarSpaceTimeLpEquivIteratedLp (n := n) (p := p)
      (D := D) (hb := hb) b T
  let valueProduct : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q ν →L[ℝ]
      Lp ℝ p.q μ :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp scalarPath
  let pairing : Lp ℝ p.q μ →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q) R
  exact pairing.comp valueProduct

set_option linter.style.haveILetI false
/-- AKP Section 2.3: this is the
literal integral representation of the finite-horizon source action, against
the scalar space-time representative supplied by the fixed Fubini isometry. -/

theorem finite_smooth_source_action_apply
    (b T : ℝ) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    finiteSmoothSourceAction (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b T φ hφ hcφ U =
      ∫ z, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (z.1, z.2.val) *
        ((PParabolic.FunctionSpaces.Internal.Evolution.scalarSpaceTimeLpEquivIteratedLp (n := n) (p := p)
          (D := D) (hb := hb) b T).symm.toContinuousLinearEquiv.toContinuousLinearMap
          (PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap.compLpL
            p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) U) z)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  haveI : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let hR := memLp_time_derivative_compact_smooth (n := n)
    (p := p) (D := D) b T hb φ hφ hcφ
  let R : Lp ℝ p.dual.q μ := hR.neg.toLp
    (fun z => -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
      (z.1, z.2.val))
  change ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ p.dual.q p.q) R
      ((PParabolic.FunctionSpaces.Internal.Evolution.scalarSpaceTimeLpEquivIteratedLp (n := n) (p := p)
        (D := D) (hb := hb) b T).symm.toContinuousLinearEquiv.toContinuousLinearMap
        (PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap.compLpL
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) U)) = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [hR.neg.coeFn_toLp] with z hz
  change R z = -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
    (z.1, z.2.val) at hz
  rw [hz]
  simp
set_option linter.style.haveILetI true

/-- Integration by parts for the product of smooth tests supported in the finite cylinder. -/
theorem finite_integral_by_parts_of_product_support
    (b T : ℝ) (φ ψ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) (hcψ : HasCompactSupport ψ)
    (hsq : tsupport (φ * ψ) ⊆ D ×ˢ Set.Ioo b T) :
    ∫ z, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
      (z.1, z.2.val) * ψ (z.1, z.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T =
    ∫ z, φ (z.1, z.2.val) *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (z.1, z.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  let dφ := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
  let dψ := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ
  let q := fun z => φ z * ψ z
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := hφ.mul hψ
  have hcq : HasCompactSupport q := hcψ.mono' (by
    intro z hz
    apply subset_tsupport ψ
    apply Function.mem_support.mpr
    exact right_ne_zero_of_mul (Function.mem_support.mp (by simpa [q] using hz)))
  have hqs : tsupport q ⊆ PParabolic.spaceTimeCylinder D b T :=
    hsq
  have hq1 : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have hzero := PParabolic.Equation.LocalEnergy.Weak.integral_timeDerivative_cylinder_eq_zero
    (D := D) (a := b) (b := T) hq1 hcq hqs
  have hcontφ : Continuous dφ := by
    change Continuous (fun z => fderiv ℝ φ z (0, 1))
    exact (hφ.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hcontψ : Continuous dψ := by
    change Continuous (fun z => fderiv ℝ ψ z (0, 1))
    exact (hψ.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hcφ' : HasCompactSupport dφ := hcφ.fderiv_apply ℝ (0, 1)
  have hcψ' : HasCompactSupport dψ := hcψ.fderiv_apply ℝ (0, 1)
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T ≤ volume.prod volume := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
    exact Measure.restrict_le_self
  have hI1 : Integrable (fun z => dφ z * ψ z)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    have hcont : Continuous (fun z => dφ z * ψ z) := hcontφ.mul hψ.continuous
    have hc : HasCompactSupport (fun z => dφ z * ψ z) := hcψ.mono' (by
      intro z hz
      apply subset_tsupport ψ
      apply Function.mem_support.mpr
      exact right_ne_zero_of_mul (Function.mem_support.mp (by simpa using hz)))
    exact (hcont.integrable_of_hasCompactSupport hc).mono_measure hμ
  have hI2 : Integrable (fun z => φ z * dψ z)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    have hcont : Continuous (fun z => φ z * dψ z) := hφ.continuous.mul hcontψ
    have hc : HasCompactSupport (fun z => φ z * dψ z) := hcφ.mono' (by
      intro z hz
      apply subset_tsupport φ
      apply Function.mem_support.mpr
      exact left_ne_zero_of_mul (Function.mem_support.mp (by simpa using hz)))
    exact (hcont.integrable_of_hasCompactSupport hc).mono_measure hμ
  have hderiv : ∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z =
      dφ z * ψ z + φ z * dψ z := by
    intro z
    exact PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative_mul φ ψ hφ hψ z
  have hsum :
      (∫ z, dφ z * ψ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) +
      ∫ z, φ z * dψ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = 0 := by
    have hsum' :
        ∫ z, dφ z * ψ z + φ z * dψ z
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = 0 := by
      calc
        _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q z
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
          integral_congr_ae (Filter.Eventually.of_forall fun z => (hderiv z).symm)
        _ = 0 := hzero
    rw [integral_add hI1 hI2] at hsum'
    exact hsum'
  calc
    _ = ∫ z, -dφ z * ψ z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
        D b T (fun z => -dφ z * ψ z)
    _ = -∫ z, dφ z * ψ z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      rw [show (fun z => -dφ z * ψ z) = (fun z => -(dφ z * ψ z)) by
        funext z
        ring, integral_neg]
    _ = ∫ z, φ z * dψ z
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by linarith
    _ = _ := (PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
      D b T (fun z => φ z * dψ z)).symm

private theorem finite_integral_by_parts
    (b T : ℝ) (φ ψ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D ×ˢ Set.Ioo b T) :
    ∫ z, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
      (z.1, z.2.val) * ψ (z.1, z.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T =
    ∫ z, φ (z.1, z.2.val) *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (z.1, z.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  exact finite_integral_by_parts_of_product_support
    (n := n) (D := D) b T φ ψ hφ hcφ hψ hcψ
    ((tsupport_mul_subset_right (f := φ) (g := ψ)).trans hsψ)

/-- Evaluate the finite source action on a profile represented by smooth slices. -/
theorem finite_smooth_source_action_profile_apply
    (b T : ℝ) (hD : Bornology.IsBounded D)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (Φ : PParabolic.Space n × ℝ → ℝ)
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hcΦ : HasCompactSupport Φ)
    (Z : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hZslice : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      ∃ (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => Φ (x, t.val)))
        (hcψ : HasCompactSupport (fun x => Φ (x, t.val)))
        (hsψ : tsupport (fun x => Φ (x, t.val)) ⊆ D),
        Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb)
          (fun x => Φ (x, t.val)) hψ hcψ hsψ) :
    finiteSmoothSourceAction (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b T φ hφ hcφ (hZ.toLp Z) =
      ∫ z, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
        (z.1, z.2.val) * Φ (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  let fΦ := finite_compact_smooth_memLp (n := n) (p := p)
    (D := D) b T hD Φ hΦ hcΦ
  have hrep := finite_profile_scalarSpaceTime_eq (n := n)
    (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb) b T Φ fΦ Z hZ hZslice
  rw [finite_smooth_source_action_apply (n := n) (hn := hn)
    (p := p) (D := D) (ho := ho) (hb := hb) b T φ hφ hcφ]
  apply integral_congr_ae
  filter_upwards [Lp.ext_iff.mp hrep, fΦ.coeFn_toLp] with z hzRep hzΦ
  rw [hzRep, hzΦ]

private theorem finite_smooth_source_action_profile_apply_raw
    (b T : ℝ) (hD : Bornology.IsBounded D)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (Φ : PParabolic.Space n × ℝ → ℝ)
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hcΦ : HasCompactSupport Φ)
    (hsΦ : tsupport Φ ⊆ D ×ˢ Set.Ioo b T)
    (Z : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hZslice : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      ∃ (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => Φ (x, t.val)))
        (hcψ : HasCompactSupport (fun x => Φ (x, t.val)))
        (hsψ : tsupport (fun x => Φ (x, t.val)) ⊆ D),
        Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb)
          (fun x => Φ (x, t.val)) hψ hcψ hsψ) :
    finiteSmoothSourceAction (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b T φ hφ hcφ (hZ.toLp Z) =
      ∫ z, φ (z.1, z.2.val) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Φ (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  have hΦω : ContDiff ℝ (∞ : ℕ∞ω) Φ := by
    exact hΦ
  calc
    _ = ∫ z, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ
        (z.1, z.2.val) * Φ (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
      finite_smooth_source_action_profile_apply (n := n) (hn := hn)
        (p := p) (D := D) (ho := ho) (hb := hb) b T hD φ hφ hcφ Φ hΦ hcΦ Z hZ hZslice
    _ = ∫ z, φ (z.1, z.2.val) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Φ (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
      finite_integral_by_parts (n := n) (D := D) b T φ Φ hφ hcφ
        hΦω hcΦ hsΦ

set_option linter.style.haveILetI false in
/-- AKP Section 2.3: the
finite-horizon source functional's Hölder pairing integrand is integrable for
every element of its exact gradient-norm carrier. -/

theorem integrable_finite_smooth_source_action_integrand
    (b T : ℝ) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) :
    Integrable
      (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T =>
        -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (z.1, z.2.val) *
          ((PParabolic.FunctionSpaces.Internal.Evolution.scalarSpaceTimeLpEquivIteratedLp (n := n) (p := p)
            (D := D) (hb := hb) b T).symm.toContinuousLinearEquiv.toContinuousLinearMap
            (PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap.compLpL
              p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) U) z))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  haveI : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let hR := memLp_time_derivative_compact_smooth (n := n)
    (p := p) (D := D) b T hb φ hφ hcφ
  let hV : MemLp
      ((PParabolic.FunctionSpaces.Internal.Evolution.scalarSpaceTimeLpEquivIteratedLp (n := n) (p := p)
        (D := D) (hb := hb) b T).symm.toContinuousLinearEquiv.toContinuousLinearMap
        (PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap.compLpL
          p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) U)) p.q μ := by
    exact Lp.memLp _
  have hprod := hR.neg.integrable_mul hV
  exact hprod.congr (ae_of_all _ fun z => rfl)

/-- AKP Section 2.3: a bound on a
continuous functional on every normalized smooth continuation profile extends
to the whole exact-gradient Bochner carrier. -/

theorem opNorm_le_of_smooth_interval_tests (b T : ℝ)
    (hbt : b < T)
    (L : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hTests : ∀ U ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothIntervalProfiles (n := n) (hn := hn) (p := p)
        (D := D) (ho := ho) (hb := hb) b T,
      ‖U‖ ≤ 1 → ‖L U‖ ≤ C) :
    ‖L‖ ≤ C := by
  let X := Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  let S := PParabolic.FunctionSpaces.Internal.Evolution.smoothIntervalProfiles (n := n) (hn := hn) (p := p)
    (D := D) (ho := ho) (hb := hb) b T
  let A : Set X := {U | U ∈ S ∧ ‖U‖ ≤ 1}
  have hdensity :=
    (PParabolic.FunctionSpaces.Internal.Evolution.dense_smooth_profiles_and_unit_balls (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb)).1 b T hbt
  have hclosed : IsClosed {U : X | ‖L U‖ ≤ C} :=
    isClosed_le L.continuous.norm continuous_const
  have hsubset : A ⊆ {U : X | ‖L U‖ ≤ C} := by
    rintro U ⟨hU, hUnorm⟩
    exact hTests U hU hUnorm
  have hclosure : closure A ⊆ {U : X | ‖L U‖ ≤ C} :=
    closure_minimal hsubset hclosed
  apply ContinuousLinearMap.opNorm_le_bound L hC
  intro U
  by_cases hUnorm : ‖U‖ = 0
  · have hUzero : U = 0 := norm_eq_zero.mp hUnorm
    simp [hUzero]
  · have hUpos : 0 < ‖U‖ := lt_of_le_of_ne (norm_nonneg U) (Ne.symm hUnorm)
    let V : X := ‖U‖⁻¹ • U
    have hVnorm : ‖V‖ = 1 := by
      change ‖‖U‖⁻¹ • U‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hUpos)]
      exact inv_mul_cancel₀ (ne_of_gt hUpos)
    have hVclosure : V ∈ closure A := hdensity.2 V hVnorm.le
    have hVbound : ‖L V‖ ≤ C := hclosure hVclosure
    have hscale : ‖U‖ • L V = L U := by
      calc
        ‖U‖ • L V = L (‖U‖ • V) := (map_smul L _ _).symm
        _ = L U := by simp [V, smul_smul, mul_inv_cancel₀ (ne_of_gt hUpos)]
    calc
      ‖L U‖ = ‖‖U‖ • L V‖ := by rw [← hscale]
      _ = ‖U‖ * ‖L V‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg U)]
      _ ≤ ‖U‖ * C := mul_le_mul_of_nonneg_left hVbound (norm_nonneg U)
      _ = C * ‖U‖ := mul_comm _ _

/-- AKP Section 2.3: on every
finite horizon, the operator norm equals the supremum over the normalized
joint smooth profiles furnished by the finite-horizon density theorem. -/

theorem opNorm_eq_iSup_smooth_interval_tests (b T : ℝ) (hbt : b < T)
    (L : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) →L[ℝ] ℝ) :
    ENNReal.ofReal ‖L‖ =
      ⨆ U : {V : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) //
          V ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothIntervalProfiles (n := n) (hn := hn) (p := p)
            (D := D) (ho := ho) (hb := hb) b T ∧ ‖V‖ ≤ 1},
        ENNReal.ofReal |L U.val| := by
  let X := Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
    (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  let Tests := {V : X //
    V ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothIntervalProfiles (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b T ∧ ‖V‖ ≤ 1}
  let S : ENNReal := ⨆ U : Tests, ENNReal.ofReal |L U.val|
  have hSup_le : S ≤ ENNReal.ofReal ‖L‖ := by
    refine iSup_le fun U => ?_
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.norm_eq_abs]
    calc
      ‖L U.val‖ ≤ ‖L‖ * ‖U.val‖ := L.le_opNorm _
      _ ≤ ‖L‖ := mul_le_of_le_one_right (norm_nonneg L) U.property.2
  have hS_ne : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hSup_le
  have hTests : ∀ U ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothIntervalProfiles (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b T,
      ‖U‖ ≤ 1 → ‖L U‖ ≤ S.toReal := by
    intro U hU hUnorm
    have hval : ENNReal.ofReal |L U| ≤ S :=
      le_iSup_of_le (⟨U, hU, hUnorm⟩ : Tests) le_rfl
    have hval' := (ENNReal.ofReal_le_iff_le_toReal hS_ne).1 hval
    simpa only [Real.norm_eq_abs] using hval'
  have hNorm : ‖L‖ ≤ S.toReal :=
    opNorm_le_of_smooth_interval_tests (n := n) (hn := hn)
      (p := p) (D := D) (ho := ho) (hb := hb) b T hbt L ENNReal.toReal_nonneg hTests
  apply le_antisymm
  · calc
      ENNReal.ofReal ‖L‖ ≤ ENNReal.ofReal S.toReal := ENNReal.ofReal_le_ofReal hNorm
      _ = S := ENNReal.ofReal_toReal hS_ne
  · exact hSup_le

/-- AKP Section 2.3: for the
fixed finite-horizon source action, `smooth_test_density` identifies its
operator norm with the supremum over its actual normalized joint profiles. -/

theorem finite_smooth_source_action_norm_eq_iSup_profiles
    (b T : ℝ) (hbt : b < T) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    ENNReal.ofReal ‖finiteSmoothSourceAction (n := n) (hn := hn)
        (p := p) (D := D) (ho := ho) (hb := hb) b T φ hφ hcφ‖ =
      ⨆ U : {V : Lp
          (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) //
          V ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothIntervalProfiles (n := n) (hn := hn) (p := p)
            (D := D) (ho := ho) (hb := hb) b T ∧ ‖V‖ ≤ 1},
        ENNReal.ofReal |finiteSmoothSourceAction
          (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
          b T φ hφ hcφ U.val| := by
  exact opNorm_eq_iSup_smooth_interval_tests (n := n) (hn := hn)
    (p := p) (D := D) (ho := ho) (hb := hb) b T hbt
    (finiteSmoothSourceAction (n := n) (hn := hn)
      (p := p) (D := D) (ho := ho) (hb := hb) b T φ hφ hcφ)

/-- AKP Section 2.3: every finite
smooth profile carries its literal space-time test, with the exact gradient
energy and the source action evaluated by the test's time derivative. -/

theorem exists_smooth_test_of_finite_profile
    (b T : ℝ) (_hbt : b < T)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hU : U ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothIntervalProfiles (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b T) :
    ∃ ψ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ D ×ˢ Set.Ioo b T},
      ENNReal.ofReal ‖U‖ ^ p.val =
        ∫⁻ z, ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val
            (z.1, z.2.val)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T ∧
      finiteSmoothSourceAction (n := n) (hn := hn) (p := p)
        (D := D) (ho := ho) (hb := hb) b T φ hφ hcφ U =
        ∫ z, φ (z.1, z.2.val) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val
            (z.1, z.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  classical
  unfold PParabolic.FunctionSpaces.Internal.Evolution.smoothIntervalProfiles at hU
  rcases hU with ⟨Φ, hΦ, hcΦ, hsΦ, Z, hZ, hUeq, hZslice⟩
  let ψ : {f : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ D ×ˢ Set.Ioo b T} := ⟨Φ, hΦ, hcΦ, hsΦ⟩
  refine ⟨ψ, ?_, ?_⟩
  · exact finite_profile_gradient_energy (n := n) (hn := hn)
      (p := p) (D := D) (ho := ho) (hb := hb) b T U Φ hΦ hcΦ Z hZ hUeq hZslice
  · rw [hUeq]
    exact finite_smooth_source_action_profile_apply_raw
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      b T hb φ hφ hcφ Φ hΦ hcΦ hsΦ Z hZ hZslice

/-- AKP Section 2.3: a literal
smooth finite-cylinder test determines one profile in the fixed gradient-norm
Bochner carrier, with its exact energy and source-action values. -/

theorem exists_finite_profile_of_smooth_test
    (b T : ℝ) (_hbt : b < T)
    (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : ContDiff ℝ (∞ : ℕ∞ω) ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ D ×ˢ Set.Ioo b T) :
    ∃ U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      U ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothIntervalProfiles
        (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb) b T ∧
      ENNReal.ofReal ‖U‖ ^ p.val =
        ∫⁻ z, ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ
            (z.1, z.2.val)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T ∧
      finiteSmoothSourceAction
          (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
          b T φ hφ hcφ U =
        ∫ z, φ (z.1, z.2.val) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ
            (z.1, z.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let G := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ
  let g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n := fun t x =>
    PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => ψ (y, t)) x
  have hGcont : Continuous G :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1
      (hψ.of_le (by norm_num))
  have hGcompact : HasCompactSupport G :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_testSpatialGradient hcψ
  obtain ⟨C, hC⟩ := hGcont.bounded_above_of_compact_support hGcompact
  have hslice (t : ℝ) :
      ContDiff ℝ (∞ : ℕ∞ω) (fun x : PParabolic.Space n => ψ (x, t)) :=
    hψ.comp (contDiff_id.prodMk contDiff_const)
  have hsliceC (t : ℝ) : HasCompactSupport (fun x : PParabolic.Space n => ψ (x, t)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
      hcψ t
  have hsliceS (t : ℝ) : tsupport (fun x : PParabolic.Space n => ψ (x, t)) ⊆ D := by
    intro x hx
    exact (hsψ (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset
      ψ t hx)).1
  have hg (t : ℝ) : MemLp (g t) p.q μ :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (hslice t) (hsliceC t)
  have hbound (t : ℝ) (x : PParabolic.Space n) : ‖g t x‖ ≤ max C 0 := by
    rw [show g t x = G (x, t) from by
      dsimp [g, G]
      exact PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
        (hψ.differentiable (by simp) (x, t))]
    exact (hC (x, t)).trans (le_max_left _ _)
  have hcont : ∀ᵐ x ∂μ, Continuous (fun t => g t x) := by
    filter_upwards with x
    convert hGcont.comp (continuous_const.prodMk continuous_id) using 1
    funext t
    dsimp [g, G]
    exact PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
      (hψ.differentiable (by simp) (x, t))
  let η : ℝ → PParabolic.FunctionSpaces.GradientLp p D := fun t => (hg t).toLp (g t)
  have hηcont : Continuous η :=
    PParabolic.Existence.Internal.Replacement.continuous_spatialLp_of_bounded
      μ p g hg (max C 0) (le_max_right _ _)
      (fun t => Filter.Eventually.of_forall (hbound t)) hcont
  let rangeIso := PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  have hηmem (t : ℝ) : η t ∈
      PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule
        (hn := hn) (p := p) (ho := ho) (hb := hb) := by
    rw [PParabolic.FunctionSpaces.DirichletSpace.mem_gradientRangeSubmodule]
    refine ⟨PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
      (hn := hn) (p := p) (ho := ho) (hb := hb)
      (fun x => ψ (x, t)) (hslice t) (hsliceC t) (hsliceS t), ?_⟩
    rw [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_ofSupportedSmooth]
  let ηrange : ℝ → PParabolic.FunctionSpaces.DirichletSpace.gradientRangeSubmodule
      (hn := hn) (p := p) (ho := ho) (hb := hb) := fun t => ⟨η t, hηmem t⟩
  let Zall : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    fun t => rangeIso.symm (ηrange t)
  have hηrangeCont : Continuous ηrange := continuous_induced_rng.mpr hηcont
  have hZallCont : Continuous Zall := rangeIso.symm.continuous.comp hηrangeCont
  have hZallSlice (t : ℝ) : Zall t =
      PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := ho) (hb := hb)
        (fun x => ψ (x, t)) (hslice t) (hsliceC t) (hsliceS t) := by
    apply (PParabolic.FunctionSpaces.DirichletSpace.gradientRangeLinearIsometryEquiv_symm_eq_iff
      (ηrange t) _).2
    exact (PParabolic.FunctionSpaces.DirichletSpace.gradientLp_ofSupportedSmooth
      (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      (fun x => ψ (x, t)) (hslice t) (hsliceC t) (hsliceS t)).symm
  let Z : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => Zall t.val
  have hZcont : Continuous Z := hZallCont.comp continuous_subtype_val
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := b) (b := T)).image hZallCont |>.isBounded.exists_norm_le
  have hZbound (t : PParabolic.FunctionSpaces.Evolution.Time b T) : ‖Z t‖ ≤ max B 0 := by
    apply (hB (Zall t.val) ?_).trans (le_max_left _ _)
    exact ⟨t.val, ⟨le_of_lt t.property.1, le_of_lt t.property.2⟩, rfl⟩
  have hZ : MemLp Z p.q ν :=
    MemLp.of_bound hZcont.aestronglyMeasurable (max B 0)
      (Filter.Eventually.of_forall hZbound)
  let U := hZ.toLp Z
  have hZslice (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
      ∃ (hψ' : ContDiff ℝ (∞ : ℕ∞ω) (fun x => ψ (x, t.val)))
        (hcψ' : HasCompactSupport (fun x => ψ (x, t.val)))
        (hsψ' : tsupport (fun x => ψ (x, t.val)) ⊆ D),
        Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := ho) (hb := hb)
          (fun x => ψ (x, t.val)) hψ' hcψ' hsψ' := by
    exact ⟨hslice t.val, hsliceC t.val, hsliceS t.val, hZallSlice t.val⟩
  have hU : U ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothIntervalProfiles (n := n) (hn := hn) (p := p)
      (D := D) (ho := ho) (hb := hb) b T := by
    unfold PParabolic.FunctionSpaces.Internal.Evolution.smoothIntervalProfiles
    exact ⟨ψ, hψ, hcψ, hsψ, Z, hZ, rfl, hZslice⟩
  refine ⟨U, hU, ?_, ?_⟩
  · exact finite_profile_gradient_energy (n := n) (hn := hn)
      (p := p) (D := D) (ho := ho) (hb := hb)
      b T U ψ hψ hcψ Z hZ rfl hZslice
  · exact finite_smooth_source_action_profile_apply_raw
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      b T hb φ hφ hcφ ψ hψ hcψ hsψ Z hZ hZslice

/-- AKP Section 2.3: the finite
source-action norm is bounded above by its literal normalized smooth-test
supremum. The reverse inequality is the finite smooth-test-to-profile bridge. -/

theorem finite_smooth_source_action_norm_le_iSup_tests
    (b T : ℝ) (hbt : b < T) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    ENNReal.ofReal ‖finiteSmoothSourceAction (n := n) (hn := hn)
        (p := p) (D := D) (ho := ho) (hb := hb) b T φ hφ hcφ‖ ≤
      ⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
            tsupport f ⊆ D ×ˢ Set.Ioo b T ∧
            (∫⁻ z, ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f
                (z.1, z.2.val)‖ ^ p.val
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ 1},
        ENNReal.ofReal |∫ z, φ (z.1, z.2.val) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val
            (z.1, z.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T| := by
  let Tests := {f : PParabolic.Space n × ℝ → ℝ //
    ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
      tsupport f ⊆ D ×ˢ Set.Ioo b T ∧
      (∫⁻ z, ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f
          (z.1, z.2.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ 1}
  let Profiles := {U : Lp
      (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) //
      U ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothIntervalProfiles (n := n) (hn := hn) (p := p)
        (D := D) (ho := ho) (hb := hb) b T ∧ ‖U‖ ≤ 1}
  let S : ENNReal := ⨆ U : Profiles,
    ENNReal.ofReal |finiteSmoothSourceAction
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      b T φ hφ hcφ U.val|
  have hS : S ≤ ⨆ ψ : Tests, ENNReal.ofReal |∫ z,
      φ (z.1, z.2.val) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val
          (z.1, z.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T| := by
    refine iSup_le fun U => ?_
    obtain ⟨ψ, henergy, hpair⟩ := exists_smooth_test_of_finite_profile
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      b T hbt φ hφ hcφ U.val U.property.1
    have hpow : ‖U.val‖ ^ p.val ≤ 1 := by
      calc
        ‖U.val‖ ^ p.val ≤ (1 : ℝ) ^ p.val :=
          Real.rpow_le_rpow (norm_nonneg _) U.property.2 p.pos.le
        _ = 1 := by simp
    have henergy_le :
        (∫⁻ z, ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val
            (z.1, z.2.val)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ 1 := by
      calc
        _ = ENNReal.ofReal ‖U.val‖ ^ p.val := henergy.symm
        _ = ENNReal.ofReal (‖U.val‖ ^ p.val) :=
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hpow
        _ = 1 := ENNReal.ofReal_one
    let ψ' : Tests := ⟨ψ, ⟨ψ.property.1,
      ⟨ψ.property.2.1, ⟨ψ.property.2.2, henergy_le⟩⟩⟩⟩
    have hpair' := hpair
    change ENNReal.ofReal |finiteSmoothSourceAction
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      b T φ hφ hcφ U.val| ≤ _
    rw [hpair']
    exact le_iSup_of_le ψ' le_rfl
  rw [finite_smooth_source_action_norm_eq_iSup_profiles
    (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
    b T hbt φ hφ hcφ]
  exact hS

/-- AKP Section 2.3: the finite
source action's `p'`-power is the corresponding power of the supremum over its
normalized smooth profiles. -/

theorem iSup_tests_le_finite_smooth_source_action_norm
    (b T : ℝ) (hbt : b < T) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ D ×ˢ Set.Ioo b T ∧
          (∫⁻ z, ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f
              (z.1, z.2.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ 1},
      ENNReal.ofReal |∫ z, φ (z.1, z.2.val) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val
          (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T|) ≤
    ENNReal.ofReal ‖finiteSmoothSourceAction
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      b T φ hφ hcφ‖ := by
  refine iSup_le fun ψ => ?_
  obtain ⟨U, hU, hEnergy, hAction⟩ := exists_finite_profile_of_smooth_test
    (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
    b T hbt φ hφ hcφ ψ.val ψ.property.1 ψ.property.2.1 ψ.property.2.2.1
  have hpow : ‖U‖ ^ p.val ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp
    simpa only [← ENNReal.ofReal_one] using (calc
      ENNReal.ofReal (‖U‖ ^ p.val) = ENNReal.ofReal ‖U‖ ^ p.val := by
        rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg U) p.pos.le]
      _ = ∫⁻ z, ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val
            (z.1, z.2.val)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := hEnergy
      _ ≤ 1 := ψ.property.2.2.2)
  have hUnorm : ‖U‖ ≤ 1 := by
    by_contra hnot
    have hgt : 1 < ‖U‖ := lt_of_not_ge hnot
    have hpowgt : 1 < ‖U‖ ^ p.val := Real.one_lt_rpow hgt p.pos
    exact (not_lt_of_ge hpow) hpowgt
  have hL : ‖finiteSmoothSourceAction
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      b T φ hφ hcφ U‖ ≤
      ‖finiteSmoothSourceAction
        (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
        b T φ hφ hcφ‖ := by
    calc
      _ ≤ ‖finiteSmoothSourceAction
            (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
            b T φ hφ hcφ‖ * ‖U‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left hUnorm (norm_nonneg _)
  apply ENNReal.ofReal_le_ofReal
  calc
    |∫ z, φ (z.1, z.2.val) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val
          (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T| =
      ‖finiteSmoothSourceAction
        (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
        b T φ hφ hcφ U‖ := by rw [← hAction, Real.norm_eq_abs]
    _ ≤ ‖finiteSmoothSourceAction
          (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
          b T φ hφ hcφ‖ := hL

/-- AKP Section 2.3: on a finite
horizon the fixed smooth-source action norm is exactly the literal normalized
test supremum. -/

theorem finite_smooth_source_action_norm_eq_iSup_tests
    (b T : ℝ) (hbt : b < T) (φ : PParabolic.Space n × ℝ → ℝ)
    (hφ : ContDiff ℝ (∞ : ℕ∞ω) φ) (hcφ : HasCompactSupport φ) :
    ENNReal.ofReal ‖finiteSmoothSourceAction
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      b T φ hφ hcφ‖ =
    (⨆ ψ : {f : PParabolic.Space n × ℝ → ℝ //
        ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
          tsupport f ⊆ D ×ˢ Set.Ioo b T ∧
          (∫⁻ z, ENNReal.ofReal
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f
              (z.1, z.2.val)‖ ^ p.val
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ≤ 1},
      ENNReal.ofReal |∫ z, φ (z.1, z.2.val) *
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val
          (z.1, z.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T|) := by
  apply le_antisymm
  · exact finite_smooth_source_action_norm_le_iSup_tests
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      b T hbt φ hφ hcφ
  · exact iSup_tests_le_finite_smooth_source_action_norm
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      b T hbt φ hφ hcφ

end PParabolic.FunctionSpaces.Internal.Evolution
end
