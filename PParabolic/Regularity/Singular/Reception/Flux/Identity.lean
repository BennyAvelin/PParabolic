/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Annular.Energy
public import PParabolic.Regularity.Singular.Normalized.OriginalData
public import PParabolic.Regularity.Singular.Mass.JointFlux
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception
namespace Wiener.Reception.Singular
end Wiener.Reception.Singular


/-! The actual forced separable test identity from original full energy data. -/

public section
open Wiener Wiener.LocalEnergy MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
noncomputable section
namespace Wiener.Reception.Singular
open Evolution

theorem _root_.PParabolic.Regularity.Internal.Reception.Singular.forced_separable_test_identity {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    {U f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (Mf : ℝ) (_hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d)
    (_heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d)
    (_hU : AEStronglyMeasurable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (_hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] u.interior t)
    (_hf : AEStronglyMeasurable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (_hfbound : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, |f y| ≤ Mf)
    (_hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (_hGshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => G (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z t).val.snd)
    (φ : PParabolic.Space n → ℝ) (ζ : ℝ → ℝ)
    (_hφ : ContDiff ℝ ∞ φ) (_hcφ : HasCompactSupport φ) (_hsφ : tsupport φ ⊆ D)
    (_hζ : ContDiff ℝ ∞ ζ) (_hcζ : HasCompactSupport ζ) (_hsζ : tsupport ζ ⊆ Ioo b T) :
    Integrable (fun y => U y * φ y.1 * deriv ζ y.2.val) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1) * ζ y.2.val)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    (∫ y, f y * φ y.1 * ζ y.2.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
      -(∫ y, U y * φ y.1 * deriv ζ y.2.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) +
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1) * ζ y.2.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    unfold PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
    infer_instance
  obtain ⟨Bφ,hBφ⟩ := _hφ.continuous.norm.bddAbove_range_of_hasCompactSupport _hcφ.norm
  obtain ⟨Bζ,hBζ⟩ := _hζ.continuous.norm.bddAbove_range_of_hasCompactSupport _hcζ.norm
  obtain ⟨Bd,hBd⟩ := (_hζ.continuous_deriv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport _hcζ.deriv.norm
  obtain ⟨Bg,hBg⟩ :=
    (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (_hφ.of_le (by norm_num))).norm.bddAbove_range_of_hasCompactSupport
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient _hcφ).norm
  have hmφ : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => φ y.1)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := (_hφ.continuous.comp continuous_fst).aestronglyMeasurable
  have hmζ : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => ζ y.2.val)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (_hζ.continuous.comp (continuous_subtype_val.comp continuous_snd)).aestronglyMeasurable
  have hmd : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => deriv ζ y.2.val)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    ((_hζ.continuous_deriv (by norm_num)).comp
      (continuous_subtype_val.comp continuous_snd)).aestronglyMeasurable
  have hUp := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.full_raw_value_memLp hp _hu _hU _hshare
  have hUi := hUp.integrable p.q_one_lt.le
  have htemp : Integrable (fun y => U y * φ y.1 * deriv ζ y.2.val)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (hUi.mul_bdd hmφ (Eventually.of_forall fun y => hBφ (mem_range_self y.1))).mul_bdd hmd
      (Eventually.of_forall fun y => hBd (mem_range_self y.2.val))
  have hgtest : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1)
      p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    MemLp.of_bound ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (_hφ.of_le (by norm_num))).comp
      continuous_fst).aestronglyMeasurable Bg
      (Eventually.of_forall fun y => hBg (mem_range_self y.1))
  have hflux : Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y))
      (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1) * ζ y.2.val) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (PParabolic.Equation.Internal.integrable_pFlux_inner p _hG hgtest).mul_bdd hmζ
      (Eventually.of_forall fun y => hBζ (mem_range_self y.2.val))
  have hfi : Integrable f (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (MemLp.of_bound _hf Mf (_hfbound.mono fun y hy => by simpa only [Real.norm_eq_abs] using hy)
      : MemLp f 1 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)).integrable le_rfl
  have hsrc : Integrable (fun y => f y * φ y.1 * ζ y.2.val) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (hfi.mul_bdd hmφ (Eventually.of_forall fun y => hBφ (mem_range_self y.1))).mul_bdd hmζ
      (Eventually.of_forall fun y => hBζ (mem_range_self y.2.val))
  let v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth φ _hφ _hcφ _hsφ
  have hvvalue : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φ :=
    (v.toValueLp_ae hp).trans
      (((_hφ.continuous.memLp_of_hasCompactSupport _hcφ).restrict D).coeFn_toLp)
  have hvgrad : (v.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      PParabolic.FunctionSpaces.smoothSpatialGradient φ := (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p _hφ _hcφ).coeFn_toLp
  have htime : (fun t => inner ℝ (u.interior t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * deriv ζ t.val)
      =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => ∫ x, U (x,t) * φ x * deriv ζ t.val ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [_hshare] with t ht
    rw [L2.inner_def,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [ht,hvvalue] with x hx hvx
    rw [hvx,← hx,real_inner_comm]
    rfl
  have hd : (fun t => d t v * ζ t.val) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun t => (∫ x, f (x,t) * φ x * ζ t.val ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) * ζ t.val
          ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [_heq,_hGshare] with t ht hgt
    have he := ht v
    have hs : (∫ x, f (x,t) * ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, f (x,t) * φ x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hvvalue] with x hx
      rw [hx]
    have hg : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).val.snd x)) (v.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hgt,hvgrad] with x hx hvx
      rw [← hx,hvx]
    rw [hs,hg] at he
    rw [integral_mul_const,integral_mul_const]
    calc
      _ = ((∫ x, f (x,t) * φ x ∂PParabolic.FunctionSpaces.spatialMeasure D) -
          ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t))) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D) * ζ t.val := by rw [← he]; ring
      _ = _ := sub_mul _ _ _
  have hdist := _hu.2.2.2 v ζ _hζ _hcζ _hsζ
  rw [integral_congr_ae htime] at hdist
  have hdual : (∫ t, d t v * ζ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      (∫ y, f y * φ y.1 * ζ y.2.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) -
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ y.1) * ζ y.2.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
    rw [integral_congr_ae hd,integral_sub hsrc.integral_prod_right hflux.integral_prod_right]
    exact congrArg₂ (fun a b : ℝ => a-b)
      (integral_prod_symm _ hsrc).symm (integral_prod_symm _ hflux).symm
  have htempid : (∫ t, ∫ x, U (x,t) * φ x * deriv ζ t.val
      ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ y, U y * φ y.1 * deriv ζ y.2.val ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
    (integral_prod_symm _ htemp).symm
  rw [htempid,hdual] at hdist
  exact ⟨htemp,hflux,by linarith only [hdist]⟩
end Wiener.Reception.Singular
