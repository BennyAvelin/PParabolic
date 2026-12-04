/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Energy.Raw
public import PParabolic.Equation.Weak.Trace.Coherence
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Test
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.Analysis.SmoothCompactCutoff
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Singular
end Wiener.Reception.Singular


/-! Original forced energy data produce genuine raw representatives and the joint forced equation. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.Reception.Singular
open Wiener Evolution LocalEnergy Upper.Energy
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

private theorem integrable_forcing_test (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (Mf : ℝ)
    (hb : Bornology.IsBounded D)
    (hf : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hfb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f y| ≤ Mf)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) :
    Integrable (fun y => f y * (φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hfi : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    memLp_one_iff_integrable.mp (MemLp.of_bound hf Mf hfb)
  obtain ⟨K,hK⟩ := φ.property.2.1.exists_bound_of_continuous φ.property.1.continuous
  exact hfi.mul_bdd
    (φ.property.1.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).aestronglyMeasurable
    (Eventually.of_forall fun y => hK (y.1,y.2.val))

private theorem forced_joint_equation_nonnegative
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hE : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (Mf : ℝ)
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d)
    (hf : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hfb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f y| ≤ Mf)
    (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u g)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T))
    (hφ0 : ∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) :
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, f y * (φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))))
  let F : PParabolic.Space n × ℝ → ℝ := fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y * u y
  let G : PParabolic.Space n × ℝ → ℝ := fun y => inner ℝ (PParabolic.Equation.pFlux p (g y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
  have hFi : Integrable F (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    exact (hraw.value_memLp.integrable p.q_one_lt.le).smul_of_top_right
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 ∞ _)
  have hGi : Integrable G (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hraw.gradient_memLp
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient φ.property.1 φ.property.2.1 p.q _)
  have hFsub : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => F (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hFi))
  have hGsub : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => G (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    memLp_one_iff_integrable.mp (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
      (memLp_one_iff_integrable.mpr hGi))
  obtain ⟨w,_,hgrad,hid⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.fullEnergy_nonnegative_joint_identity hp hbt P z d hE φ hφ0
  have hvalue (t : PParabolic.FunctionSpaces.Evolution.Time b T) : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => (φ : PParabolic.Space n × ℝ → ℝ) (x,t.val) := by
    let ψ : PParabolic.Space n → ℝ := fun x => (φ : PParabolic.Space n × ℝ → ℝ) (x,t.val)
    have hc : ContDiff ℝ (⊤ : ℕ∞) ψ :=
      φ.property.1.comp (contDiff_id.prodMk contDiff_const)
    have hs : HasCompactSupport ψ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section φ.property.2.1 t.val
    have hD : tsupport ψ ⊆ D := fun x hx =>
      (φ.property.2.2 (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset _ t.val hx)).1
    let v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hc hs hD
    have hvg : v.gradientLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t.val) := by
      filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_gradient_ae ψ hc hs hD] with x hx
      exact hx.trans (PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.spatialGradient_joint_section φ.property.1 t.val x)
    have hwv : w t = v := PParabolic.FunctionSpaces.DirichletSpace.gradientLp_injective (Lp.ext ((hgrad t).trans hvg.symm))
    rw [hwv]
    exact (v.toValueLp_ae hp).trans (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_scalar_ae ψ hc hs hD)
  let H : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun y => f y * (φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val)
  have hHi : Integrable H (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := integrable_forcing_test f Mf hb hf hfb φ
  have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, F (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t.val) *
        P.interior t x ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [hshare] with t ht
    apply integral_congr_ae
    filter_upwards [ht.1] with x hx
    exact congrArg (fun a : ℝ => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t.val)*a) hx
  have hright : (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t (w t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      fun t => (∫ x, H (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) - (∫ x, G (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [heq,hshare] with t ht hs
    have he := ht (w t)
    have hgi : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x)) ((w t).gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) = ∫ x, G (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hs.2,hgrad t] with x hx hdx
      dsimp only [G]
      rw [hx,hdx]
    rw [hgi] at he
    have hh : (∫ x, f (x,t) * ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)) x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, H (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hvalue t] with x hx
      exact congrArg (fun a : ℝ => f (x,t)*a) hx
    rw [hh] at he
    linarith only [he]
  have hbalance : -(∫ y, F y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) +
      (∫ y, G y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = ∫ y, H y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    have hFi' := hFsub.integral_prod_right
    have hGi' := hGsub.integral_prod_right
    have hHi' := hHi.integral_prod_right
    rw [integral_congr_ae hright,integral_sub hHi' hGi'] at hid
    rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T F,
      ← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T G]
    change -(∫ y, F (y.1,y.2.val) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) +
      (∫ y, G (y.1,y.2.val) ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) =
      ∫ y, H y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    rw [integral_prod_symm _ hFsub,integral_prod_symm _ hGsub,
      integral_prod_symm _ hHi,hleft]
    linarith only [hid]
  have hfun : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ = fun y => -F y+G y := by
    funext y
    dsimp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,F,G]
    ring
  rw [hfun]
  calc
    _ = -(∫ y, F y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)+
        ∫ y, G y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
      simpa only [Pi.neg_apply,integral_neg] using integral_add hFi.neg hGi
    _ = _ := hbalance

private theorem forced_joint_equation {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hE : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (Mf : ℝ)
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d)
    (hf : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hfb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f y| ≤ Mf)
    (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u g)
    (hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n))
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T)) :
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, f y * (φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχ1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    φ.property.2.1 (ho.prod isOpen_Ioo) φ.property.2.2
  obtain ⟨M,hM⟩ := φ.property.2.1.exists_bound_of_continuous φ.property.1.continuous
  let A := max M 0
  let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
    ⟨A • χ,hχ.const_smul A,hcχ.smul_left,
      (tsupport_smul_subset_right (fun _ => A) χ).trans hsχ⟩
  have hψ0 (y : PParabolic.Space n × ℝ) : 0 ≤ (ψ : PParabolic.Space n × ℝ → ℝ) y :=
    mul_nonneg (le_max_right M 0) (hχ01 y).1
  have hsum0 (y : PParabolic.Space n × ℝ) : 0 ≤ ((φ+ψ : PParabolic.Analysis.smoothTestSubmodule _) : PParabolic.Space n × ℝ → ℝ) y := by
    change 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y+A*χ y
    by_cases hy : y ∈ tsupport (φ : PParabolic.Space n × ℝ → ℝ)
    · rw [subset_of_mem_nhdsSet hχ1 hy,mul_one]
      have hbound := hM y
      rw [Real.norm_eq_abs] at hbound
      have hneg := neg_abs_le ((φ : PParabolic.Space n × ℝ → ℝ) y)
      have hMA : M ≤ A := le_max_left M 0
      linarith only [hbound,hneg,hMA]
    · rw [image_eq_zero_of_notMem_tsupport hy,zero_add]
      exact hψ0 y
  have hplus := forced_joint_equation_nonnegative hp hbt P z d hE f Mf heq hf hfb u g hraw hshare
    (φ+ψ) hsum0
  have hminus := forced_joint_equation_nonnegative hp hbt P z d hE f Mf heq hf hfb u g hraw hshare
    ψ hψ0
  have hlin : (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g (φ+ψ) y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)+
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g ψ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    have hfun : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g (φ+ψ) =
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ+PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g ψ :=
      funext fun y => PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.weakIntegrand_add_test p u g (φ.property.1.differentiable (by simp))
        (ψ.property.1.differentiable (by simp)) y
    rw [hfun]
    exact integral_add ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hraw) hb φ.property.1 φ.property.2.1))
      ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand (h := hraw) hb ψ.property.1 ψ.property.2.1))
  change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g
    ((φ : PParabolic.Space n × ℝ → ℝ)+(ψ : PParabolic.Space n × ℝ → ℝ)) y
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = _ at hplus
  rw [hplus,hminus] at hlin
  have hforcing :
      (∫ y, f y * ((φ+ψ : PParabolic.Analysis.smoothTestSubmodule _) : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      (∫ y, f y * (φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
        ∫ y, f y * (ψ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    change (∫ y, f y * ((φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) +
        (ψ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val)) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) = _
    simp_rw [mul_add]
    exact integral_add (integrable_forcing_test f Mf hb hf hfb φ)
      (integrable_forcing_test f Mf hb hf hfb ψ)
  change (∫ y, f y * ((φ+ψ : PParabolic.Analysis.smoothTestSubmodule _) : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) = _ at hlin
  rw [hforcing] at hlin
  linarith only [hlin]

theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.exists_raw_of_forced_fullEnergy :
    ∀ {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (_hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (Mf : ℝ),
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d →
    PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d →
    AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
    (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f y| ≤ Mf) →
    ∃ (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u g ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] P.interior t ∧
        (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).val.snd) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
        (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, f y * (φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  intro n hn p D ho hb hp b T hbt P z d f Mf hE heq hf hfb
  obtain ⟨u,g,hraw,hs⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_energy_of_profile ho hb z hE.1
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] P.interior t ∧
      (fun x => g (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).val.snd := by
    filter_upwards [hs,hE.2.2.1] with t ht hPt
    exact ⟨ht.1.trans hPt,ht.2⟩
  exact ⟨u,g,hraw,hshare,Wiener.Reception.Singular.forced_joint_equation hn p ho hb hp hbt P z d hE
    f Mf heq hf hfb u g hraw hshare⟩


/-- Assuming the energy bound `hraw`, joint equation `heq`, and source vanishing
`hsource`, restriction to `U` gives a local weak solution. -/
theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.sourceFree_of_forced_joint
    {U : Set (PParabolic.Space n)} {a c : ℝ}
    (hUD : U ⊆ D) (hba : b ≤ a) (hcT : c ≤ T)
    (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hraw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u g)
    (heq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, f y * (φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
    (hsource : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      y.1 ∈ U → y.2.val ∈ Ioo a c → f y = 0) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p U a c u g := by
  refine ⟨(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hraw) hUD (fun _ ht => ⟨hba.trans_lt ht.1,ht.2.trans_le hcT⟩))))),?_⟩
  intro φ
  have hs : tsupport (φ : PParabolic.Space n × ℝ → ℝ) ⊆ PParabolic.spaceTimeCylinder D b T := fun y hy =>
    let hm := φ.property.2.2 hy
    ⟨hUD hm.1,hba.trans_lt hm.2.1,hm.2.2.trans_le hcT⟩
  let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
    ⟨φ.val,φ.property.1,φ.property.2.1,hs⟩
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p u g φ.property.2.2,
    ← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p u g hs]
  change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u g ψ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) = 0
  rw [heq ψ]
  apply integral_eq_zero_of_ae
  filter_upwards [hsource] with y hy
  by_cases hφ : (φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) = 0
  · change f y * (φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) = 0
    rw [hφ,mul_zero]
  · have hm := φ.property.2.2 (subset_tsupport _ hφ)
    change f y * (φ : PParabolic.Space n × ℝ → ℝ) (y.1,y.2.val) = 0
    rw [hy hm.1 hm.2,zero_mul]

end Wiener.Reception.Singular
