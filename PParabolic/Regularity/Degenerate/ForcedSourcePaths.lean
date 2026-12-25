/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Trace.LocalPath
public import PParabolic.Regularity.Singular.GoodBottomComparisonSource
public import PParabolic.Analysis.SmoothCompactCutoff
import Mathlib.Tactic
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.Regularity.Plateau.EnergyPaths
public import PParabolic.Existence.Reaction.ReactionEvolutionExistenceUniqueness
public import PParabolic.Regularity.Singular.Extinction.BarrierEquation
public import PParabolic.Analysis.Geometry.ComparisonGeometry
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Regularity.Singular.Lower.BallBoundary
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace

/-! The reaction dual is retained explicitly; no Harnack or persistence premise is used. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.LocalEnergy.Weak.Trace
open Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

private theorem forced_productTest_identity {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hb : Bornology.IsBounded D) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    {f₀ : PParabolic.Space n × ℝ → ℝ} (hf₀ : MemLp f₀ p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (heq₀ : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G Φ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, f₀ y * Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    (ψ : PParabolic.Space n → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ) (hsψ : tsupport ψ ⊆ D)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ Ioo b T) :
    (∫ t in Ioo b T, (∫ x, V (x,t) * ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) * deriv φ t) =
      ∫ t in Ioo b T, (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
        (PParabolic.FunctionSpaces.smoothSpatialGradient ψ x) - f₀ (x,t)*ψ x ∂PParabolic.FunctionSpaces.spatialMeasure D) * φ t := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))))
  let f : PParabolic.Space n × ℝ → ℝ := fun y => V y * (ψ y.1 * deriv φ y.2)
  let g : PParabolic.Space n × ℝ → ℝ := fun y => inner ℝ (PParabolic.Equation.pFlux p (G y))
    (φ y.2 • PParabolic.FunctionSpaces.smoothSpatialGradient ψ y.1)
  have hψtop : MemLp ψ ∞ (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (hψ.continuous.memLp_of_hasCompactSupport hcψ).restrict D
  have hφtop : MemLp φ ∞ (volume.restrict (Ioo b T)) :=
    (hφ.continuous.memLp_of_hasCompactSupport hcφ).restrict _
  have hφ'top : MemLp (deriv φ) ∞ (volume.restrict (Ioo b T)) :=
    ((hφ.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcφ.deriv).restrict _
  have hft : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    have ht := (hE.value_memLp.integrable p.q_one_lt.le).smul_of_top_right
      ((hψtop.comp_fst _).mul (hφ'top.comp_snd _))
    apply ht.congr
    filter_upwards with y
    change (ψ y.1 * deriv φ y.2) * V y = V y * (ψ y.1 * deriv φ y.2)
    ring
  have hgt : Integrable g (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (PParabolic.Equation.Internal.memLp_pFlux p hE.gradient_memLp)
      ((hφtop.comp_snd _).smul
        ((PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hψ hcψ).comp_fst _))
  let Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T) :=
    ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ψ φ, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hψ hφ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hcψ hcφ,
      fun y hy => ⟨hsψ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hy).1, hsφ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.tsupport_productTest hy).2⟩⟩
  let r : PParabolic.Space n × ℝ → ℝ := fun y => f₀ y * (ψ y.1 * φ y.2)
  have hrt : Integrable r (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    have hi := (hf₀.integrable p.dual.q_one_lt.le).smul_of_top_right
      ((hψtop.comp_fst _).mul (hφtop.comp_snd _))
    apply hi.congr
    filter_upwards with y
    change (ψ y.1 * φ y.2) * f₀ y = f₀ y * (ψ y.1 * φ y.2)
    ring
  have heq : (∫ y, -f y + g y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, r y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    convert heq₀ Φ using 1
    apply integral_congr_ae
    filter_upwards with y
    change -f y + g y = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest ψ φ) y
    rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative hψ hφ,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hψ hφ]
    dsimp [f, g]
    ring
    rfl
  rw [show (∫ y, -f y + g y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      -(∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) + ∫ y, g y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T by
    simpa only [Pi.neg_apply, integral_neg] using (integral_add hft.neg hgt)] at heq
  have hfg : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      ∫ y, g y-r y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by
    rw [integral_sub hgt hrt]
    linarith only [heq]
  change (∫ y, f y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))) =
    ∫ y, g y-r y ∂(PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T)) at hfg
  rw [integral_prod_symm f hft, integral_prod_symm (fun y => g y-r y) (hgt.sub hrt)] at hfg
  convert hfg using 1
  · apply integral_congr_ae
    filter_upwards with t
    rw [← integral_mul_const]
    congr 1
    funext x
    dsimp [f]
    ring
  · apply integral_congr_ae
    filter_upwards with t
    rw [← integral_mul_const]
    congr 1
    funext x
    dsimp [g, r]
    rw [inner_smul_right]
    ring


/-- The original scalar forcing produces the localized reaction dual. -/
private theorem exists_localizedReaction_of_raw
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ 1 q) (hcq : HasCompactSupport q)
    (hsq : tsupport q ⊆ D)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    (hf : MemLp f p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)) :
    ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
      MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        Integrable (fun x => f (x,t) * (q x * v.scalarLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        d t v = ∫ x, f (x,t) * (q x * v.scalarLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
  let R := hf.toLp f
  obtain ⟨e, he, _⟩ := PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp hb b T (E := ℝ) p.dual
  let L : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) →L[ℝ] PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
    ((ContinuousLinearMap.compL ℝ _ _ _).flip (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.cutoffTestMap q hq hcq hsq)).comp
      PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual
  let d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb := fun t => L (e R t)
  refine ⟨d, L.comp_memLp' (Lp.memLp (e R)), ?_⟩
  have hraw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      R (x,t) = f (x,t) := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hf.coeFn_toLp
  filter_upwards [he R, hraw] with t ht htraw
  intro v
  have heq : (fun x => e R t x * (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.cutoffTestMap q hq hcq hsq v).scalarLp x)
      =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => f (x,t) * (q x * v.scalarLp x) := by
    filter_upwards [ht, htraw, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.cutoffTestMap_value_ae q hq hcq hsq v] with x hx hxf hqx
    rw [hx, hxf, hqx]
  refine ⟨(PParabolic.FunctionSpaces.DirichletSpace.integrable_reactionDensity (e R t)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.cutoffTestMap q hq hcq hsq v)).congr heq, ?_⟩
  change PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual (e R t)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.cutoffTestMap q hq hcq hsq v) = _
  rw [PParabolic.FunctionSpaces.DirichletSpace.reactionDensityToDual_apply]
  exact integral_congr_ae heq

/-- Forced weak data produce a closed path for every compact spatial multiplier. -/
private theorem exists_cutoff_energyPath_of_forcedEquation
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    {f : PParabolic.Space n × ℝ → ℝ} (hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (heq : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, f y * Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, |V y| ≤ M)
    (q : PParabolic.Space n → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hcq : HasCompactSupport q) (hsq : tsupport q ⊆ D) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => q x * V (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => q x • G (x,t.val) + V (x,t.val) • PParabolic.FunctionSpaces.smoothSpatialGradient q x) := by
  have hprof := @PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile n p D b T V G ho hb hE
  let z₀ : ℝ → PParabolic.Sobolev p ho := Classical.choose hprof
  have hz₀ : MemLp z₀ p.q (volume.restrict (Ioo b T)) := (Classical.choose_spec hprof).1
  have hshare₀ : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((z₀ t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => V (x,t)) ∧
      ((z₀ t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
        (fun x => G (x,t)) := (Classical.choose_spec hprof).2
  let zf : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun t => z₀ t.val
  have hz : MemLp zf p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_time hz₀
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((zf t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => V (x,t.val)) ∧
      ((zf t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => G (x,t.val)) := by
    exact (ae_restrict_iff_subtype measurableSet_Ioo).mp hshare₀
  have hrawbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, |V (x,t.val)| ≤ M :=
    (ae_restrict_iff_subtype measurableSet_Ioo).mp (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hbound)
  have hzbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      |(zf t).val.fst x| ≤ M := by
    filter_upwards [hshare, hrawbound] with t ht hMt
    filter_upwards [ht.1, hMt] with x hx hMx
    rw [hx]
    exact hMx
  have hq₁ : ContDiff ℝ 1 q := hq.of_le (by simp)
  let w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t =>
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffMultiplier hn hb q hq₁ hcq hsq (zf t)
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_cutoffProfile q hq₁ hcq hsq hz
  have hH : MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t)) ∞ (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_infty_cutoffValue hp q hq₁ hcq hsq hz hM hzbound
  obtain ⟨dF, hdF, hdFphys⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.exists_localizedFlux_of_raw (p := p) (hn := hn) (ho := ho) (hb := hb)
    q hq₁ hcq hsq (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hE.gradient_memLp)
  obtain ⟨dR, hdR, hdRphys⟩ := exists_localizedReaction_of_raw (p := p) (hn := hn) (ho := ho) (hb := hb)
    q hq₁ hcq hsq (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hf)
  let d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb := dF + dR
  have hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    change MemLp (dF + dR) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    exact MemLp.add (f := dF) (g := dR) hdF hdR
  have hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.weakIdentity_of_supportedSmooth hp hH hd
    intro ψ hψ hcψ hsψ φ hφ hcφ hsφ
    let v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth ψ hψ hcψ hsψ
    have hprod := forced_productTest_identity hb hE hf heq (q * ψ) (hq.mul hψ)
      (hcq.mul_right) (tsupport_mul_subset_left.trans hsq) φ hφ hcφ hsφ
    have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t in Ioo b T, (∫ x, V (x,t) * (q * ψ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) * deriv φ t := by
      rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp]
      apply integral_congr_ae
      filter_upwards [hshare] with t ht
      congr 1
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (w t),
        PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb q hq₁ hcq hsq (zf t), ht.1,
        PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp v, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_scalar_ae ψ hψ hcψ hsψ]
        with x hx hqx hVx hvx hψx
      change (w t).scalarLp x = q x * (zf t).val.fst x at hqx
      rw [hx, hqx, hVx, hvx, hψx]
      simp only [Real.inner_apply, Pi.mul_apply]
      ring
    have hright : -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        ∫ t in Ioo b T, (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
          (PParabolic.FunctionSpaces.smoothSpatialGradient (q * ψ) x) - f (x,t)*(q*ψ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) * φ t := by
      rw [← PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [hdFphys, hdRphys] with t htF htR
      have hdiff : (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
          (q x • v.gradientLp x + v.scalarLp x • PParabolic.FunctionSpaces.smoothSpatialGradient q x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) - (∫ x, f (x,t.val)*(q x*v.scalarLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t.val)))
            (PParabolic.FunctionSpaces.smoothSpatialGradient (q*ψ) x) - f (x,t.val)*(q*ψ) x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        rw [← integral_sub (htF v).1 (htR v).1]
        apply integral_congr_ae
        filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_scalar_ae ψ hψ hcψ hsψ,
          PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.ofSupportedSmooth_gradient_ae ψ hψ hcψ hsψ] with x hψx hgψx
        change v.scalarLp x = ψ x at hψx
        change v.gradientLp x = PParabolic.FunctionSpaces.smoothSpatialGradient ψ x at hgψx
        rw [hψx, hgψx, PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.smoothSpatialGradient_mul hq hψ]
        rfl
      change -((dF t v + dR t v)*φ t.val) = _
      rw [(htF v).2, (htR v).2, ← hdiff]
      ring
    exact hleft.trans (hprod.trans hright.symm)
  obtain ⟨P, ⟨hPw, _, hPd, _⟩, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_gelfand_energy_path hp hbt hw hd hH hweak
  let z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.dirichletToSobolev (w t)
  have hzfinal : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.dirichletToSobolev.comp_memLp' hw
  have hval : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] P.interior t := by
    filter_upwards [hPw] with t ht
    exact (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (w t)).symm.trans
      (Filter.EventuallyEq.of_eq (congrArg (fun a : PParabolic.FunctionSpaces.ValueLp D => (a : PParabolic.Space n → ℝ)) ht))
  refine ⟨P, z, d, ⟨hzfinal, hd, hval, hPd⟩, ?_, ?_⟩
  · filter_upwards [hval, hshare] with t hPt hzt
    apply hPt.symm.trans
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_value_ae hn hb q hq₁ hcq hsq (zf t), hzt.1]
      with x hx hVx
    change (z t).val.fst x = q x * (zf t).val.fst x at hx
    rw [hx, hVx]
  · filter_upwards [hshare] with t hzt
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.cutoffElement_gradient_ae hn hb q hq₁ hcq hsq (zf t),
      hzt.1, hzt.2] with x hx hVx hGx
    change (z t).val.snd x = q x • (zf t).val.snd x +
      (zf t).val.fst x • PParabolic.FunctionSpaces.smoothSpatialGradient q x at hx
    rw [hx, hVx, hGx]

open Singular.Comparison

/-- Compact interior spatial regions retain the original forced value and gradient. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.exists_interior_energyPath_of_forcedEquation
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val) (hbt : b < T)
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    {f : PParabolic.Space n × ℝ → ℝ} (hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (heq : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, f y * Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, |V y| ≤ M)
    (E : Set (PParabolic.Space n)) (hoE : IsOpen E) (hbE : Bornology.IsBounded E)
    (hcE : IsCompact (closure E)) (hED : closure E ⊆ D) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath E b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hoE)
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoE hbE),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoE hbE hp P z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E] fun x => V (x,t.val)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
          fun x => G (x,t.val)) := by
  obtain ⟨q,hq,hcq,hsq,_hq01,hqone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcE ho hED
  have hsub : E ⊆ D := subset_closure.trans hED
  have hqnear (x : PParabolic.Space n) (hx : x ∈ E) : q =ᶠ[𝓝 x] fun _ => 1 :=
    eventually_nhdsSet_iff_forall.mp hqone x (subset_closure hx)
  have hqvalue (x : PParabolic.Space n) (hx : x ∈ E) : q x = 1 := (hqnear x hx).self_of_nhds
  have hqgradient (x : PParabolic.Space n) (hx : x ∈ E) : PParabolic.FunctionSpaces.smoothSpatialGradient q x = 0 := by
    apply PiLp.ext
    intro i
    change fderiv ℝ q x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
    rw [(hqnear x hx).fderiv_eq, fderiv_const_apply]
    rfl
  obtain ⟨P,z,d,hfull,hraw,hgrad⟩ :=
    Wiener.LocalEnergy.Weak.Trace.exists_cutoff_energyPath_of_forcedEquation (hn := hn) (ho := ho) (hb := hb)
      hp hbt hE hf heq hM hbound q hq hcq hsq
  let zi : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p hoE := fun t => PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p ho hoE hsub (z t)
  let di : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hoE hbE := fun t => PParabolic.Regularity.Internal.LocalEnergy.Singular.Comparison.restrictDual hsub (d t)
  refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hsub P, zi, di,
    PParabolic.Regularity.Internal.LocalEnergy.fullEnergyWitness_spatial_restrict hfull hsub, ?_, ?_⟩
  · filter_upwards [hraw] with t ht
    filter_upwards [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hsub (P.interior t),
      ae_mono (Measure.restrict_mono hsub le_rfl) ht,
      ae_restrict_mem hoE.measurableSet] with x hx hxt hxE
    change (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue hsub (P.interior t)) x = V (x,t.val)
    rw [hx,hxt,hqvalue x hxE,one_mul]
  · filter_upwards [hgrad] with t ht
    filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_gradient_ae p ho hoE hsub (z t),
      ae_mono (Measure.restrict_mono hsub le_rfl) ht,
      ae_restrict_mem hoE.measurableSet] with x hx hxt hxE
    change (PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p ho hoE hsub (z t)).val.snd x = G (x,t.val)
    rw [hx,hxt,hqvalue x hxE,hqgradient x hxE,one_smul,smul_zero,add_zero]

/-- Forced raw energy produces every literal compact local source-energy path. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.forcedEquation_hasLocalSourceEnergyPaths
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val) (hbt : b < T)
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    {f : PParabolic.Space n × ℝ → ℝ} (hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (heq : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, f y * Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, |V y| ≤ M) :
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp D b T V G := by
  intro E hoE hbE hcE hED a c hba _hac hcT
  obtain ⟨P,z,d,hfull,hraw,hgrad⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.exists_interior_energyPath_of_forcedEquation (hn := hn) (ho := ho) (hb := hb)
      hp hbt hE hf heq hM hbound E hoE hbE hcE hED
  let P' := (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartPath P hba.le).restrictHorizon hcT.le
  let z' := fun t : PParabolic.FunctionSpaces.Evolution.Time a c => z (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hba.le (PParabolic.Existence.Evolution.horizonTimeInclusion hcT.le t))
  let d' := fun t : PParabolic.FunctionSpaces.Evolution.Time a c => d (PParabolic.Regularity.Internal.LocalEnergy.Singular.massRestartTime hba.le (PParabolic.Existence.Evolution.horizonTimeInclusion hcT.le t))
  have he : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p hoE hbE hp P' z' d' :=
    PParabolic.Regularity.Internal.LocalEnergy.fullEnergyWitness_restrictHorizon
      (PParabolic.Regularity.Internal.LocalEnergy.fullEnergyWitness_restart hfull hba.le) hcT.le
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E] (fun x => V (x,t.val)) ∧
      ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
        (fun x => G (x,t.val)) := by
    filter_upwards [hraw,hgrad] with t ht hg
    exact ⟨ht,hg⟩
  have hs := QuasiMeasurePreserving.ae
    (PParabolic.Existence.Internal.Evolution.quasiMeasurePreserving_horizonTimeInclusion hcT.le)
    (QuasiMeasurePreserving.ae
      (PParabolic.Regularity.Internal.LocalEnergy.Singular.quasiMeasurePreserving_massRestartTime hba.le) hshare)
  refine ⟨P',z',d',he,?_⟩
  filter_upwards [hs] with t ht
  exact ⟨ht.1.symm,ht.2.symm⟩

/-- The original bounded-forcing data suffice; no path or continuity is a premise. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.boundedForcedEquation_hasLocalSourceEnergyPaths
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val) (hbt : b < T)
    {V f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G) (m M F : ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (D ×ˢ Ioo b T)))
    (hF : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo b T), |f y| ≤ F)
    (heq : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G Φ.val y ∂volume.restrict (D ×ˢ Ioo b T)) =
        ∫ y, f y * Φ.val y ∂volume.restrict (D ×ˢ Ioo b T))
    (hbound : ∀ᵐ y ∂volume.restrict (D ×ˢ Ioo b T), m ≤ V y ∧ V y ≤ M) :
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp D b T V G := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (D ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo b T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo b T))))
  have hfLp : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    apply MemLp.of_bound (by rwa [hμ]) F
    rw [hμ]
    exact hF.mono (fun _ hy => by simpa only [Real.norm_eq_abs] using hy)
  have hVbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, |V y| ≤ |m|+|M| := by
    rw [hμ]
    filter_upwards [hbound] with y hy
    have hm := neg_abs_le m
    have hM := le_abs_self M
    have hm0 := abs_nonneg m
    have hM0 := abs_nonneg M
    exact abs_le.mpr ⟨by linarith only [hy.1,hm,hM0],by linarith only [hy.2,hM,hm0]⟩
  apply PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.forcedEquation_hasLocalSourceEnergyPaths (hn := hn) (ho := ho) (hb := hb)
    hp hbt hE hfLp _ (add_nonneg (abs_nonneg m) (abs_nonneg M)) hVbound
  intro Φ
  rw [hμ]
  exact heq Φ


/-- On every compact interior domain the forced raw solution has an AE-equal
energy representative, continuous at every supplied slice including its prescribed bottom. -/
private theorem exists_interior_forced_energy_representative
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val) (hbt : b < T)
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    {f : PParabolic.Space n × ℝ → ℝ} (hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (heq : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
        ∫ y, f y * Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, |V y| ≤ M)
    (E : Set (PParabolic.Space n)) (hoE : IsOpen E) (hbE : Bornology.IsBounded E)
    (hcE : IsCompact (closure E)) (hED : closure E ⊆ D)
    (g : PParabolic.Space n → ℝ) (hg : MemLp g 2 (PParabolic.FunctionSpaces.spatialMeasure E))
    (havg : Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
      ∫⁻ t in Ioo b (b+h), eLpNorm (fun x => V (x,t)-g x) 2 (PParabolic.FunctionSpaces.spatialMeasure E))
      (𝓝[>] 0) (𝓝 0)) :
    ∃ W : PParabolic.Space n × ℝ → ℝ,
      W =ᵐ[volume.restrict (E ×ˢ Ioo b T)] V ∧
      MemLp W ∞ (volume.restrict (E ×ˢ Ioo b T)) ∧
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp E b T W G ∧
      (∀ A : Set (PParabolic.Space n), IsOpen A → IsCompact (closure A) → closure A ⊆ E →
        ∀ t ∈ Ico b T,
          MemLp (fun x => W (x,t)) 2 (volume.restrict A) ∧
          Tendsto (fun a => eLpNorm (fun x => W (x,a)-W (x,t)) 2
            (volume.restrict A)) (𝓝[Ico b T] t) (𝓝 0)) ∧
      (fun x => W (x,b)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E] g := by
  obtain ⟨P,z,d,hfull,hraw,hgrad⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.exists_interior_energyPath_of_forcedEquation (hn := hn) ho hb
      hp hbt hE hf heq hM hbound E hoE hbE hcE hED
  have hsub : E ⊆ D := subset_closure.trans hED
  have hVm : AEStronglyMeasurable V (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E b T) :=
    hE.value_memLp.aestronglyMeasurable.mono_measure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hsub subset_rfl)
  obtain ⟨W,hWm,hWV,hWshare⟩ := PParabolic.Regularity.Internal.LocalEnergy.exists_shared_hpath_representative hbt P V hVm hraw
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E b T = volume.restrict (E ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have hWtop : MemLp W ∞ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E b T) := by
    apply memLp_top_of_bound hWm M
    filter_upwards [hWV,ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hsub subset_rfl) hbound] with y hy hVy
    rw [Real.norm_eq_abs,hy]
    exact hVy
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => W (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E] (P.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure E]
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hgrad] with t ht
    exact ⟨hWshare (PParabolic.FunctionSpaces.Evolution.Time.toClosed t),ht.symm⟩
  have hpaths := PParabolic.Regularity.Internal.LocalEnergy.localSourceEnergyPaths_of_fullEnergyWitness hfull subset_rfl le_rfl le_rfl W G hshare
  have hL2 := PParabolic.Regularity.Internal.LocalEnergy.localL2Path_of_shared_hpath P W subset_rfl le_rfl le_rfl
    (fun t => (hWshare t).symm)
  have hinit := PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.initial_value_eq_of_forward_average hbt P V g hg hraw havg
  refine ⟨W, ?_, ?_, hpaths, hL2, ?_⟩
  · rwa [← hμ]
  · rwa [← hμ]
  · exact (hWshare (PParabolic.FunctionSpaces.Evolution.initialTime hbt)).trans hinit

end Wiener.LocalEnergy.Weak.Trace
