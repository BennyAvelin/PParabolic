/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
public import PParabolic.FunctionSpaces.ParabolicSobolev.FiniteSmoothSourceAction
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.FunctionSpaces.GelfandTriple.DirichletTimeReflection
import PParabolic.Regularity.Power.JointCutoff
import PParabolic.Analysis.Mollification.Order
import PParabolic.Analysis.Euclidean
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import Mathlib.Tactic

/-! Smooth scalar representatives, their Dirichlet slices, and finite-horizon energy identities. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff RealInnerProductSpace

noncomputable section

namespace PParabolic.FunctionSpaces.DirichletSpace

set_option linter.style.haveILetI false in
/-- The time-dependent Dirichlet norm to power `p` equals the gradient energy of a smooth representative. -/
theorem norm_rpow_eq_gradient_energy_of_smooth_slices
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b T : ℝ)
    (U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (Φ : PParabolic.Space n × ℝ → ℝ)
    (hΦ : ContDiff ℝ (⊤ : ℕ∞ω) Φ) (hcΦ : HasCompactSupport Φ)
    (Z : PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb)
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hU : U = hZ.toLp Z)
    (hZslice : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      ∃ (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => Φ (x, t.val)))
        (hcψ : HasCompactSupport (fun x => Φ (x, t.val)))
        (hsψ : tsupport (fun x => Φ (x, t.val)) ⊆ D),
        Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := hD) (hb := hDb)
          (fun x => Φ (x, t.val)) hψ hcψ hsψ) :
    ENNReal.ofReal ‖U‖ ^ p.val =
      ∫⁻ z, ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Φ
          (z.1, z.2.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let grad : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.HilbertVec n := fun z =>
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Φ (z.1, z.2.val)
  let hgrad : MemLp grad p.q μ := by
    letI : IsFiniteMeasure μ :=
      PParabolic.FunctionSpaces.Internal.Evolution.isFiniteMeasure_spaceTimeMeasure hDb b T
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
        (D := D) hDb b T (E := PParabolic.HilbertVec n) p)
  have he := (Classical.choose_spec
    (PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
      (D := D) hDb b T (E := PParabolic.HilbertVec n) p)).1
  let timeGrad := PParabolic.FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry
    (hn := hn) (p := p) (ho := hD) (hb := hDb) b T
  let G := e.symm.toLinearIsometry.comp timeGrad
  have hiter : timeGrad U = e (hgrad.toLp grad) := by
    apply Lp.ext
    have hTU := PParabolic.FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry_ae
      (hn := hn) (p := p) (ho := hD) (hb := hDb) b T U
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
      (hn := hn) (p := p) (D := D) (ho := hD) (hb := hDb)
      (φ := fun x => Φ (x, t.val)) hψ hcψ hsψ
    have hsliceAE :
        ((PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := hD) (hb := hDb)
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
        (hn := hn) (p := p) (ho := hD) (hb := hDb)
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

/-- The dual derivative of the supplied path is tested by the time derivative of its smooth scalar representative. -/
theorem exists_smooth_slice_dual_derivative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (q : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ (∞ : ℕ∞ω) q) (hcq : HasCompactSupport q)
    (A : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (hA : Differentiable ℝ A)
    (hRep : ∀ t : ℝ,
      (A t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (fun x => q (x,t))) :
    ∀ τ v,
      PParabolic.FunctionSpaces.DirichletSpace.valueToDual
          (PParabolic.old_energy_exponent_bridge hn hp2) (deriv A τ) v =
        ∫ x,
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,τ) *
            ((v.scalarLp : PParabolic.Space n → ℝ) x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
  let hp := PParabolic.old_energy_exponent_bridge hn hp2
  let he := (PParabolic.isEnergyExponent_iff n p).mp hp
  let j := PParabolic.FunctionSpaces.DirichletSpace.valueToDual
    (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) hp
  intro τ v
  let Jv := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he v
  have hfun : (fun s => j (A s) v) =
      (fun s => ∫ x, q (x,s) * Jv x
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) := by
    funext s
    change inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp he (A s)) Jv = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [
      PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae he (A s), hRep s] with x hx hy
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx, hy]
    ring
  have hleft : HasDerivAt (fun s => j (A s) v) (j (deriv A τ) v) τ := by
    exact ((ContinuousLinearMap.apply ℝ ℝ v).comp j).hasFDerivAt.comp_hasDerivAt τ
      (hA τ).hasDerivAt
  obtain ⟨_, hright⟩ :=
    PParabolic.Existence.Internal.Replacement.hasDerivAt_compact_smooth_pairing
      D.geometry.2.2.1 q (by simpa using hq) hcq Jv
  have hlegacy := hleft.unique (by simpa only [hfun] using hright τ)
  have hvalue :
      (∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,τ) *
          ((v.scalarLp : PParabolic.Space n → ℝ) x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) =
      ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,τ) * Jv x
        ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier := by
    apply integral_congr_ae
    filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae he v] with x hx
    rw [hx]
  exact hlegacy.trans hvalue.symm

/-- Smooth scalar representatives give continuity of the path and finite-interval `MemLp` bounds. -/
theorem continuous_of_ae_eq_smooth_scalar_slice
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (_hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (q : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ (∞ : ℕ∞ω) q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D.carrier ×ˢ (Set.univ : Set ℝ))
    (Z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (hZ : ∀ t : ℝ,
      (Z t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (fun x => q (x,t))) :
    Continuous Z ∧ ∀ b T : ℝ, ∀ r : ℝ≥0∞,
      MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => Z t.val) r
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hq' : ContDiff ℝ (⊤ : ℕ∞) q := by
    simpa using hq
  have hSlice (t : ℝ) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x : PParabolic.Space n => q (x,t)) ∧
      HasCompactSupport (fun x : PParabolic.Space n => q (x,t)) ∧
      tsupport (fun x : PParabolic.Space n => q (x,t)) ⊆ D.carrier := by
    let S : Set (PParabolic.Space n) := Prod.fst '' tsupport q
    have hScompact : IsCompact S := hcq.isCompact.image continuous_fst
    have hsliceS : tsupport (fun x : PParabolic.Space n => q (x,t)) ⊆ S := by
      intro x hx
      have hx' := tsupport_comp_subset_preimage
        (f := fun x : PParabolic.Space n => (x,t)) q (by fun_prop) hx
      exact ⟨(x,t), hx', rfl⟩
    refine ⟨hq'.comp (contDiff_id.prodMk contDiff_const), ?_, ?_⟩
    · apply HasCompactSupport.of_support_subset_isCompact hScompact
      intro x hx
      exact hsliceS (subset_tsupport _ hx)
    · intro x hx
      have hx' := tsupport_comp_subset_preimage
        (f := fun x : PParabolic.Space n => (x,t)) q (by fun_prop) hx
      exact (hsq hx').1
  obtain ⟨l, hlContinuous, hlValue, hlGradient⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_continuous_sobolev_profile_of_compact_smooth
      p D.geometry.1 D.geometry.2.2.1 q hq' hcq
  have hPair (t : ℝ) :
      (l t).val = PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D.carrier
        (fun x => q (x,t)) (hSlice t).1 (hSlice t).2.1 := by
    have hValueMem : MemLp (fun x : PParabolic.Space n => q (x,t)) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D.carrier) :=
      ((hSlice t).1.continuous.memLp_of_hasCompactSupport (hSlice t).2.1).restrict D.carrier
    have hGradientMem : MemLp
        (PParabolic.FunctionSpaces.smoothSpatialGradient
          (fun x : PParabolic.Space n => q (x,t))) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D.carrier) :=
      PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p
        (D := D.carrier) (hSlice t).1 (hSlice t).2.1
    apply (WithLp.equiv p.q _).injective
    change ((l t).val.fst, (l t).val.snd) =
      (hValueMem.toLp (fun x => q (x,t)),
        hGradientMem.toLp
          (PParabolic.FunctionSpaces.smoothSpatialGradient (fun x => q (x,t))))
    apply Prod.ext
    · apply Lp.ext
      exact (hlValue t).trans hValueMem.coeFn_toLp.symm
    · apply Lp.ext
      exact (hlGradient t).trans hGradientMem.coeFn_toLp.symm
  have hGraph (t : ℝ) :
      (l t).val ∈ PParabolic.FunctionSpaces.zeroTraceGraph p D.geometry.1 := by
    rw [hPair t]
    exact PParabolic.FunctionSpaces.Internal.supportedSmoothPair_mem_zeroTraceGraph
      p D.geometry.1 (fun x => q (x,t)) (hSlice t).1 (hSlice t).2.1 (hSlice t).2.2
  let c : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p D.geometry.1 :=
    fun t => ⟨(l t).val, hGraph t⟩
  have hc : Continuous c := (continuous_subtype_val.comp hlContinuous).subtype_mk _
  let e := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
    (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
  let z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1 := fun t => e.symm (c t)
  have hzContinuous : Continuous z := e.symm.continuous.comp hc
  have hzValue (t : ℝ) :
      (z t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (fun x => q (x,t)) := by
    simpa only [z, e,
      PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv_symm_apply,
      PParabolic.FunctionSpaces.DirichletSpace.scalarLp,
      PParabolic.FunctionSpaces.DirichletSpace.fromClass, c] using hlValue t
  have hzEq (t : ℝ) : z t = Z t := by
    apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
    exact Lp.ext ((hzValue t).trans (hZ t).symm)
  have hZContinuous : Continuous Z := hzContinuous.congr hzEq
  refine ⟨hZContinuous, ?_⟩
  intro b T r
  exact PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction hZContinuous r

private theorem source_action_profile_gradient_energy
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ)
    (U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) p.q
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
    Integrable (fun z : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T =>
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Φ
          (z.1, z.2.val)‖ ^ p.val)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    ENNReal.ofReal ‖U‖ ^ p.val =
      ∫⁻ z, ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Φ
          (z.1, z.2.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let grad : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.HilbertVec n := fun z =>
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Φ (z.1, z.2.val)
  let hgrad : MemLp grad p.q μ := by
    let : IsFiniteMeasure μ :=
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
        ‖fi (z.1, z.2.val)‖ = ‖(fi (z.1, z.2.val) - fi 0) + fi 0‖ := by
          congr 1
          ring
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
        hb b T (E := PParabolic.HilbertVec n) p)
  have he := (Classical.choose_spec
    (PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
      hb b T (E := PParabolic.HilbertVec n) p)).1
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
      (φ := fun x => Φ (x, t.val)) hψ hcψ hsψ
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
  have hEnergy : ENNReal.ofReal ‖U‖ ^ p.val =
      ∫⁻ z, ENNReal.ofReal ‖grad z‖ ^ p.val ∂μ := by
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
  exact ⟨by simpa only [grad] using hInt, by simpa only [grad] using hEnergy⟩

set_option linter.style.haveILetI false in
private theorem source_action_density_identity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (b T : ℝ) (q : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ (∞ : ℕ∞ω) q) (hcq : HasCompactSupport q)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T →
      StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hden : ∀ t v, d t v = ∫ x,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t.val) *
        (v.scalarLp : PParabolic.Space n → ℝ) x
      ∂PParabolic.FunctionSpaces.spatialMeasure D) :
    let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
      (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
      b T q hq hcq =
      -((NormedSpace.inclusionInDoubleDual ℝ
          (PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)).flip.lpPairing
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) p.dual.q p.q
        (hd.toLp d)) := by
  letI : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let X := PParabolic.FunctionSpaces.DirichletSpace hn p ho hb
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let e := PParabolic.FunctionSpaces.Internal.Evolution.scalarSpaceTimeLpEquivIteratedLp
    (n := n) (p := p) (D := D) (hb := hb) b T
  apply ContinuousLinearMap.ext
  intro U
  let S := PParabolic.FunctionSpaces.DirichletSpace.scalarLpContinuousLinearMap
    (hn := hn) (p := p) (ho := ho) (hb := hb)
  let V := e.symm (S.compLpL p.q ν U)
  have he : ∀ᵐ t ∂ν, (e V t : PParabolic.Space n → ℝ) =ᵐ[μ]
      fun x => V (x,t) := by
    exact (Classical.choose_spec
      (PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
        hb b T (E := ℝ) p)).1 V
  have hs : ∀ᵐ t ∂ν, S.compLpL p.q ν U t = S (U t) :=
    S.coeFn_compLpL U
  have hV : ∀ᵐ t ∂ν, (fun x => V (x,t)) =ᵐ[μ]
      fun x => ((U t).scalarLp : PParabolic.Space n → ℝ) x := by
    filter_upwards [he, hs] with t het hst
    have hEV : e V = S.compLpL p.q ν U := e.apply_symm_apply _
    rw [hEV, hst] at het
    exact het.symm
  have hInt := PParabolic.FunctionSpaces.Internal.Evolution.integrable_finite_smooth_source_action_integrand
    (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)
    b T q hq hcq U
  rw [PParabolic.FunctionSpaces.Internal.Evolution.finite_smooth_source_action_apply
    (n := n) (hn := hn) (p := p) (D := D) (ho := ho) (hb := hb)]
  change (∫ z, -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (z.1,z.2.val) * V z
    ∂μ.prod ν) = _
  have hIntV : Integrable (fun z : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T =>
        -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (z.1,z.2.val) * V z)
      (μ.prod ν) := hInt
  rw [MeasureTheory.integral_prod_symm _ hIntV]
  change (∫ t, ∫ x,
      -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t.val) * V (x,t)
        ∂μ ∂ν) = _
  rw [neg_apply, ContinuousLinearMap.lpPairing_eq_integral, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hV, hd.coeFn_toLp] with t hVt hdt
  change (∫ x,
      -PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t.val) * V (x,t)
        ∂μ) = -(hd.toLp d t (U t))
  rw [hdt, hden t (U t), ← integral_neg]
  apply integral_congr_ae
  filter_upwards [hVt] with x hx
  rw [hx]
  ring

set_option linter.style.haveILetI false in
/-- For one smooth spacetime function and its continuous value and derivative
representatives, produce the actual finite-time `Lp` restrictions, identify the
exact gradient energy and negative source action for those restrictions, and
prove the coefficient-one dual bound. -/
theorem finite_smooth_source_action_eq_pairing_and_gradient_energy
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (_hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T : ℝ) (_hbt : b < T)
    (q : PParabolic.Space n × ℝ → ℝ)
    (hq : ContDiff ℝ (∞ : ℕ∞ω) q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D.carrier ×ˢ (Set.univ : Set ℝ))
    (Z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (hZcont : Continuous Z)
    (hZrep : ∀ t : ℝ,
      (Z t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (fun x => q (x,t)))
    (h : ℝ → StrongDual ℝ
      (PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1))
    (hhcont : Continuous h)
    (hden : ∀ t v, h t v = ∫ x,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative q (x,t) *
        (v.scalarLp : PParabolic.Space n → ℝ) x
      ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) :
    let X := PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1
    letI : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
    let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T
    let uI : Lp X p.q ν :=
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
        hZcont p.q).toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => Z t.val)
    let dI : Lp (StrongDual ℝ X) p.dual.q ν :=
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
        hhcont p.dual.q).toLp
        (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => h t.val)
    let P : Lp (StrongDual ℝ X) p.dual.q ν →L[ℝ] StrongDual ℝ (Lp X p.q ν) :=
      (NormedSpace.inclusionInDoubleDual ℝ X).flip.lpPairing ν p.dual.q p.q
    let A := PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
      (n := n) (hn := hn) (p := p) (D := D.carrier)
      (ho := D.geometry.1) (hb := D.geometry.2.2.1) b T q hq hcq
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => Z t.val) p.q ν ∧
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => h t.val) p.dual.q ν ∧
    Integrable (fun z : PParabolic.Space n ×
      PParabolic.FunctionSpaces.Evolution.Time b T =>
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q (z.1,z.2.val)‖ ^ p.val) μ ∧
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => dI t (uI t)) ν ∧
    (∫⁻ z, ENNReal.ofReal
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q (z.1,z.2.val)‖ ^ p.val ∂μ) =
        ENNReal.ofReal ‖uI‖ ^ p.val ∧
    A = -P dI ∧
    ‖A‖ ≤ ‖dI‖ ∧
    (∫⁻ z, ENNReal.ofReal
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q (z.1,z.2.val)‖ ^ p.val ∂μ) +
        ENNReal.ofReal ‖A‖ ^ p.dual.val ≤
      ENNReal.ofReal ‖uI‖ ^ p.val + ENNReal.ofReal ‖dI‖ ^ p.dual.val := by
  classical
  let X := PParabolic.FunctionSpaces.DirichletSpace hn p
    D.geometry.1 D.geometry.2.2.1
  letI : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b T
  let ZI : PParabolic.FunctionSpaces.Evolution.Time b T → X := fun t => Z t.val
  let hI : PParabolic.FunctionSpaces.Evolution.Time b T → StrongDual ℝ X :=
    fun t => h t.val
  let hZI : MemLp ZI p.q ν :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction hZcont p.q
  let hhi : MemLp hI p.dual.q ν :=
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction hhcont p.dual.q
  let uI : Lp X p.q ν := hZI.toLp ZI
  let dI : Lp (StrongDual ℝ X) p.dual.q ν := hhi.toLp hI
  let P : Lp (StrongDual ℝ X) p.dual.q ν →L[ℝ] StrongDual ℝ (Lp X p.q ν) :=
    (NormedSpace.inclusionInDoubleDual ℝ X).flip.lpPairing ν p.dual.q p.q
  let A := PParabolic.FunctionSpaces.Internal.Evolution.finiteSmoothSourceAction
    (n := n) (hn := hn) (p := p) (D := D.carrier)
    (ho := D.geometry.1) (hb := D.geometry.2.2.1) b T q hq hcq
  have hqTop : ContDiff ℝ (⊤ : ℕ∞) q := by simpa using hq
  have hZslice : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      ∃ (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => q (x,t.val)))
        (hcψ : HasCompactSupport (fun x => q (x,t.val)))
        (hsψ : tsupport (fun x => q (x,t.val)) ⊆ D.carrier),
        Z t.val = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          (fun x => q (x,t.val)) hψ hcψ hsψ := by
    intro t
    let qₜ : PParabolic.Space n → ℝ := fun x => q (x,t.val)
    have hqₜ : ContDiff ℝ (⊤ : ℕ∞) qₜ :=
      hqTop.comp (contDiff_id.prodMk contDiff_const)
    let S : Set (PParabolic.Space n) := Prod.fst '' tsupport q
    have hScompact : IsCompact S := hcq.isCompact.image continuous_fst
    have hqₜsupport : tsupport qₜ ⊆ S := by
      intro x hx
      have hx' := tsupport_comp_subset_preimage
        (f := fun x : PParabolic.Space n => (x,t.val)) q (by fun_prop) hx
      exact ⟨(x,t.val), hx', rfl⟩
    have hcqₜ : HasCompactSupport qₜ := by
      apply HasCompactSupport.of_support_subset_isCompact hScompact
      intro x hx
      exact hqₜsupport (subset_tsupport _ hx)
    have hsqₜ : tsupport qₜ ⊆ D.carrier := by
      intro x hx
      have hx' := tsupport_comp_subset_preimage
        (f := fun x : PParabolic.Space n => (x,t.val)) q (by fun_prop) hx
      exact (hsq hx').1
    have hqₜLp : MemLp qₜ p.q
        (PParabolic.FunctionSpaces.spatialMeasure D.carrier) :=
      (hqₜ.continuous.memLp_of_hasCompactSupport hcqₜ).restrict D.carrier
    have hcanonicalₜ :
        (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          qₜ hqₜ hcqₜ hsqₜ).scalarLp =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier] qₜ := by
      simpa only [PParabolic.FunctionSpaces.DirichletSpace.scalarLp,
        PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth,
        PParabolic.FunctionSpaces.DirichletSpace.fromClass,
        PParabolic.FunctionSpaces.Internal.supportedSmoothPair,
        WithLp.toLp_fst] using hqₜLp.coeFn_toLp
    have hrepₜ : (Z t.val).scalarLp =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D.carrier] qₜ := hZrep t.val
    have heq : Z t.val =
        PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          qₜ hqₜ hcqₜ hsqₜ :=
      PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
        (Lp.ext (hrepₜ.trans hcanonicalₜ.symm))
    exact ⟨hqₜ, hcqₜ, hsqₜ, heq⟩
  obtain ⟨hGradInt, hEnergy⟩ := source_action_profile_gradient_energy
    (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
    b T uI q hqTop hcq ZI hZI rfl hZslice
  have hAction := source_action_density_identity
    (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
    b T q hq hcq hI hhi
    (fun t v => hden t.val v)
  have hAction' : A = -P dI := by
    simpa only [A, P, dI, ν] using hAction
  have hPairInt :=
    (PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing
      ν p.q p.dual.q uI dI).1
  have hNorm : ‖A‖ ≤ ‖dI‖ := by
    letI : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    apply ContinuousLinearMap.opNorm_le_bound A (norm_nonneg dI)
    intro U
    change ‖A U‖ ≤ _
    rw [Real.norm_eq_abs]
    have hh :=
      PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing
        ν p.q p.dual.q U dI
    have hpairs : P dI U = ∫ t, dI t (U t) ∂ν := by
      change ((NormedSpace.inclusionInDoubleDual ℝ X).lpPairing ν p.q p.dual.q).flip
        dI U = _
      rw [ContinuousLinearMap.flip_apply,
        (NormedSpace.inclusionInDoubleDual ℝ X).lpPairing_eq_integral]
      rfl
    have hAU : A U = -(P dI U) := by
      calc
        A U = (-(P dI)) U := by rw [hAction']
        _ = -(P dI U) := by simp
    calc
      |A U| = |∫ t, dI t (U t) ∂ν| := by rw [hAU, hpairs, abs_neg]
      _ ≤ ‖dI‖ * ‖U‖ := hh.2
  have hEnergy' :
      (∫⁻ z, ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient q
          (z.1,z.2.val)‖ ^ p.val ∂μ) = ENNReal.ofReal ‖uI‖ ^ p.val := by
    simpa only [μ, uI] using hEnergy.symm
  refine ⟨hZI, hhi, hGradInt, hPairInt, hEnergy', ?_, hNorm, ?_⟩
  · exact hAction'
  · rw [hEnergy']
    have hDualCost : ENNReal.ofReal ‖A‖ ^ p.dual.val ≤
        ENNReal.ofReal ‖dI‖ ^ p.dual.val := by
      calc
        ENNReal.ofReal ‖A‖ ^ p.dual.val =
          ENNReal.ofReal (‖A‖ ^ p.dual.val) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg A) p.dual.pos.le]
        _ ≤ ENNReal.ofReal (‖dI‖ ^ p.dual.val) :=
          ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow (norm_nonneg A) hNorm p.dual.pos.le)
        _ = ENNReal.ofReal ‖dI‖ ^ p.dual.val := by
          rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg dI) p.dual.pos.le]
    have hSum := add_le_add_right hDualCost (ENNReal.ofReal ‖uI‖ ^ p.val)
    simpa only [uI, hZI, ZI, dI, hhi, hI, A] using hSum

end PParabolic.FunctionSpaces.DirichletSpace

end
