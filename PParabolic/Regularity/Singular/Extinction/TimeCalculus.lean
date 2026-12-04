/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Extinction.ODE
public import PParabolic.Regularity.Singular.Extinction.Profile
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Scalar tensor paths and their actual original-dual distributional derivative. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution Wiener.Replacement

private theorem memLp_time_of_continuous {E : Type*} [NormedAddCommGroup E]
    {b T : ℝ} {f : ℝ → E} (hf : Continuous f) (q : ℝ≥0∞) :
    MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f t.val) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound (hf.comp continuous_subtype_val).aestronglyMeasurable C
    (Eventually.of_forall fun t => hC t.val ⟨t.property.1.le, t.property.2.le⟩)

/-- A literal scalar tensor path with its original continuous H values. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    (B : ℝ → ℝ) (hB : Continuous B) (F : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.FunctionSpaces.Evolution.HPath D b T :=
  ⟨fun t => B t.val • F, (hB.comp continuous_subtype_val).smul continuous_const⟩

/-- Pull the actual H inner product back by the original continuous V-to-H map. -/
def _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.valueDual {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (F : PParabolic.FunctionSpaces.ValueLp D) :
    PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb :=
  (innerSL ℝ F).comp (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.valueDual_apply {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {ho : IsOpen D} {hb : Bornology.IsBounded D}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (F : PParabolic.FunctionSpaces.ValueLp D)
    (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    PParabolic.Regularity.Internal.LocalEnergy.Singular.valueDual hp F v = inner ℝ F ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) := rfl

private theorem scalar_time_integration_by_parts {b T : ℝ} {B G : ℝ → ℝ}
    (hB : ∀ t, HasDerivAt B (G t) t) (hG : Continuous G)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioo b T) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, B t.val * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, G t.val * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hBc : Continuous B := continuous_iff_continuousAt.mpr fun t => (hB t).continuousAt
  have hφd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hi1 := (hG.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left (μ := volume)
  have hi2 := (hBc.mul hφd).integrable_of_hasCompactSupport hc.deriv.mul_left (μ := volume)
  have hi3 := (hBc.mul hφ.continuous).integrable_of_hasCompactSupport hc.mul_left (μ := volume)
  have he : (∫ t, B t * deriv φ t) = -(∫ t, G t * φ t) := by
    have hf : ∀ t, fderiv ℝ B t (1 : ℝ) = G t := fun t => by
      rw [fderiv_apply_one_eq_deriv, (hB t).deriv]
    have hi1' : Integrable (fun t => fderiv ℝ B t (1 : ℝ) * φ t) := by
      simpa only [hf, Pi.mul_def] using hi1
    have hi2' : Integrable (fun t => B t * fderiv ℝ φ t (1 : ℝ)) := hi2
    simpa only [fderiv_apply_one_eq_deriv, (hB _).deriv] using
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi1' hi2' hi3
        (fun t _ => (hB t).differentiableAt) (fun t _ => hφ.differentiable (by simp) t)
  have htime (f : ℝ → ℝ) :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, f t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = ∫ t in Ioo b T, f t :=
    integral_subtype_comap measurableSet_Ioo f
  rw [htime (fun t => B t * deriv φ t), htime (fun t => G t * φ t)]
  have hz1 : ∀ t, t ∉ Ioo b T → B t * deriv φ t = 0 := by
    intro t ht
    have hd : deriv φ t = 0 := by
      apply Function.notMem_support.mp
      intro hm
      exact ht (hs (support_deriv_subset hm))
    rw [hd, mul_zero]
  have hz2 : ∀ t, t ∉ Ioo b T → G t * φ t = 0 := by
    intro t ht
    rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hs h)), mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz2]
  exact he

private theorem scalarPath_distributional {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (F : PParabolic.FunctionSpaces.ValueLp D)
    {B G : ℝ → ℝ} (hB : Continuous B) (hderiv : ∀ t, HasDerivAt B (G t) t)
    (hG : Continuous G) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath B hB F)
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => G t.val • PParabolic.Regularity.Internal.LocalEnergy.Singular.valueDual hp F) := by
  intro v φ hφ hc hs
  have he := scalar_time_integration_by_parts hderiv hG φ hφ hc hs
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (B t.val • F) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * deriv φ t.val
    ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
    -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, (G t.val • PParabolic.Regularity.Internal.LocalEnergy.Singular.valueDual hp F) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
  simp only [inner_smul_left, conj_trivial, smul_apply, smul_eq_mul, PParabolic.Regularity.Internal.LocalEnergy.Singular.valueDual_apply]
  have hl : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, B t.val * inner ℝ F ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * deriv φ t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      inner ℝ F ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, B t.val * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by ring
  have hr : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, G t.val * inner ℝ F ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * φ t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      inner ℝ F ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, G t.val * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => by ring
  rw [hl, hr, he, mul_neg]


theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath_fullEnergyWitness {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (F : PParabolic.FunctionSpaces.ValueLp D)
    (Z : PParabolic.Sobolev p ho)
    (hZ : (Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] F)
    {B G : ℝ → ℝ} (hB : Continuous B) (hderiv : ∀ t, HasDerivAt B (G t) t)
    (hG : Continuous G) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp (PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath B hB F)
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => B t.val • Z) (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => G t.val • PParabolic.Regularity.Internal.LocalEnergy.Singular.valueDual hp F) := by
  refine ⟨Wiener.LocalEnergy.Singular.memLp_time_of_continuous (hB.smul continuous_const) p.q,
    Wiener.LocalEnergy.Singular.memLp_time_of_continuous (hG.smul continuous_const) p.dual.q, ?_,
    Wiener.LocalEnergy.Singular.scalarPath_distributional hp F hB hderiv hG⟩
  filter_upwards with t
  change ((B t.val • Z).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
    (B t.val • F : PParabolic.FunctionSpaces.ValueLp D)
  filter_upwards [Lp.coeFn_smul (B t.val) Z.val.fst,
    Lp.coeFn_smul (B t.val) F, hZ] with x hx hy hz
  change (B t.val • Z.val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x = _
  rw [hx, hy, Pi.smul_apply, Pi.smul_apply, hz]
end Wiener.LocalEnergy.Singular

