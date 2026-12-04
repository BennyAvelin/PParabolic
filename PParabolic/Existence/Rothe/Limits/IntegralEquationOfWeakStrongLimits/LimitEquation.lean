/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.FunctionSpaces.TimeDependent.StepProfiles
public import PParabolic.Analysis.ConjugateExponent
import PParabolic.Existence.Rothe.IntegralEulerEquationAllTests.Proof
import PParabolic.Equation.Evolution.SpaceTimeDualOperators

/-! Proof-specific integral equations for the selected weak/strong limits. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
open PParabolic PParabolic.FunctionSpaces PParabolic.FunctionSpaces.Evolution
open PParabolic.FunctionSpaces.Internal.Evolution

namespace PParabolic.Internal.TierA.IntegralEquationOfWeakStrongLimits

variable {n : ℕ} {D : Set (Space n)} (hn : 2 ≤ n)
  (p : Exponent) (ho : IsOpen D) (hb : Bornology.IsBounded D)
local notation "V" => DirichletSpace hn p ho hb
local notation "Vstar" => StrongDual ℝ V

/-- (manuscript, `supp:sec:discrete`): apply the exact-testing provider to each supplied finite
array, then transfer its integrability clauses and integrated identity to the supplied product
and time representatives. -/
theorem integral_equation_for_euler_family
    {b T : ℝ} (hbt : b < T)
    (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (dc : (j : ℕ) → Fin (K j) → Vstar)
    (Jc : (j : ℕ) → Fin (K j) → Lp (HilbertVec n) p.dual.q (spatialMeasure D))
    (Rc : (j : ℕ) → Fin (K j) → Lp ℝ p.dual.q (spatialMeasure D))
    (heq : ∀ j k v, dc j k v +
      (∫ x, inner ℝ (Jc j k x) (v.gradientLp x) ∂spatialMeasure D) =
        ∫ x, Rc j k x * v.scalarLp x ∂spatialMeasure D)
    (ds : ℕ → Lp Vstar p.dual.q (timeMeasure b T))
    (Js : ℕ → Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T))
    (Rs : ℕ → Lp ℝ p.dual.q (spaceTimeMeasure D b T))
    (hds : ∀ j, (fun t => ds j t) =ᵐ[timeMeasure b T]
      uniformStepProfile hbt (hK j) (dc j))
    (hJs : ∀ j, (fun y => Js j y) =ᵐ[spaceTimeMeasure D b T]
      (fun y => uniformStepProfile hbt (hK j) (Jc j) y.2 y.1))
    (hRs : ∀ j, (fun y => Rs j y) =ᵐ[spaceTimeMeasure D b T]
      (fun y => uniformStepProfile hbt (hK j) (Rc j) y.2 y.1)) :
    ∀ j, ∀ v : Lp V p.q (timeMeasure b T),
      Integrable (fun t => ds j t (v t)) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, inner ℝ (Js j (x, t)) ((v t).gradientLp x)
        ∂spatialMeasure D) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, Rs j (x, t) * (v t).scalarLp x
        ∂spatialMeasure D) (timeMeasure b T) ∧
      (∫ t, ds j t (v t) ∂timeMeasure b T) +
        (∫ t, ∫ x, inner ℝ (Js j (x, t)) ((v t).gradientLp x)
          ∂spatialMeasure D ∂timeMeasure b T) =
        ∫ t, ∫ x, Rs j (x, t) * (v t).scalarLp x
          ∂spatialMeasure D ∂timeMeasure b T := by
  let : IsFiniteMeasure (spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  intro j v
  let profD := uniformStepProfile hbt (hK j) (dc j)
  let profJ := uniformStepProfile hbt (hK j) (Jc j)
  let profR := uniformStepProfile hbt (hK j) (Rc j)
  have hprofile := integral_euler_equation_all_tests hn p ho hb hbt
    (hK j) (dc j) (Jc j) (Rc j) (heq j)
  have hprofileV := hprofile v
  rcases hprofileV with ⟨hDprof, hJprof, hRprof, heqprof⟩
  have hJsSections : ∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D,
      Js j (x, t) = profJ t x := by
    simpa only [Prod.swap_prod_mk] using
      (Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap
          (μ := timeMeasure b T) (ν := spatialMeasure D)).quasiMeasurePreserving.ae
          (hJs j)))
  have hRsSections : ∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D,
      Rs j (x, t) = profR t x := by
    simpa only [Prod.swap_prod_mk] using
      (Measure.ae_ae_of_ae_prod
        ((Measure.measurePreserving_swap
          (μ := timeMeasure b T) (ν := spatialMeasure D)).quasiMeasurePreserving.ae
          (hRs j)))
  have hDae : (fun t => ds j t (v t)) =ᵐ[timeMeasure b T]
      fun t => profD t (v t) := by
    filter_upwards [hds j] with t ht
    rw [ht]
  have hJpairAE : (fun t => ∫ x, inner ℝ (Js j (x, t)) ((v t).gradientLp x)
      ∂spatialMeasure D) =ᵐ[timeMeasure b T]
      fun t => ∫ x, inner ℝ (profJ t x) ((v t).gradientLp x)
        ∂spatialMeasure D := by
    filter_upwards [hJsSections] with t ht
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]
  have hRpairAE : (fun t => ∫ x, Rs j (x, t) * (v t).scalarLp x
      ∂spatialMeasure D) =ᵐ[timeMeasure b T]
      fun t => ∫ x, profR t x * (v t).scalarLp x ∂spatialMeasure D := by
    filter_upwards [hRsSections] with t ht
    apply integral_congr_ae
    filter_upwards [ht] with x hx
    rw [hx]
  have hJactual : Integrable (fun t => ∫ x, inner ℝ (Js j (x, t))
      ((v t).gradientLp x) ∂spatialMeasure D) (timeMeasure b T) :=
    hJprof.congr hJpairAE.symm
  have hRactual : Integrable (fun t => ∫ x, Rs j (x, t) * (v t).scalarLp x
      ∂spatialMeasure D) (timeMeasure b T) :=
    hRprof.congr hRpairAE.symm
  refine ⟨hDprof.congr hDae.symm, hJactual, hRactual, ?_⟩
  calc
    (∫ t, ds j t (v t) ∂timeMeasure b T) +
        (∫ t, ∫ x, inner ℝ (Js j (x, t)) ((v t).gradientLp x)
          ∂spatialMeasure D ∂timeMeasure b T) =
        (∫ t, profD t (v t) ∂timeMeasure b T) +
          (∫ t, ∫ x, inner ℝ (profJ t x) ((v t).gradientLp x)
            ∂spatialMeasure D ∂timeMeasure b T) := by
      rw [integral_congr_ae hDae, integral_congr_ae hJpairAE]
    _ = ∫ t, ∫ x, profR t x * (v t).scalarLp x
          ∂spatialMeasure D ∂timeMeasure b T := heqprof
    _ = ∫ t, ∫ x, Rs j (x, t) * (v t).scalarLp x
          ∂spatialMeasure D ∂timeMeasure b T :=
      (integral_congr_ae hRpairAE).symm

/-- (manuscript, `supp:sec:discrete`): pass the supplied weak derivative and flux limits and strong
reaction limit through the finite identities to obtain the integrated equation for every Bochner
`Lp` test. -/
theorem integral_equation_at_selected_weak_strong_limit
    {b T : ℝ} (hbt : b < T)
    (ds : ℕ → Lp Vstar p.dual.q (timeMeasure b T))
    (Js : ℕ → Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T))
    (Rs : ℕ → Lp ℝ p.dual.q (spaceTimeMeasure D b T))
    (d : Lp Vstar p.dual.q (timeMeasure b T))
    (Xi : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T))
    (r : Lp ℝ p.dual.q (spaceTimeMeasure D b T))
    (K : ℕ → ℕ) (hK : ∀ j, 0 < K j)
    (dc : (j : ℕ) → Fin (K j) → Vstar)
    (Jc : (j : ℕ) → Fin (K j) → Lp (HilbertVec n) p.dual.q (spatialMeasure D))
    (Rc : (j : ℕ) → Fin (K j) → Lp ℝ p.dual.q (spatialMeasure D))
    (heq : ∀ j k v, dc j k v +
      (∫ x, inner ℝ (Jc j k x) (v.gradientLp x) ∂spatialMeasure D) =
        ∫ x, Rc j k x * v.scalarLp x ∂spatialMeasure D)
    (hds : ∀ j, (fun t => ds j t) =ᵐ[timeMeasure b T]
      uniformStepProfile hbt (hK j) (dc j))
    (hJs : ∀ j, (fun y => Js j y) =ᵐ[spaceTimeMeasure D b T]
      (fun y => uniformStepProfile hbt (hK j) (Jc j) y.2 y.1))
    (hRs : ∀ j, (fun y => Rs j y) =ᵐ[spaceTimeMeasure D b T]
      (fun y => uniformStepProfile hbt (hK j) (Rc j) y.2 y.1))
    (hd : ∀ L : StrongDual ℝ (Lp Vstar p.dual.q (timeMeasure b T)),
      Tendsto (fun j => L (ds j)) atTop (𝓝 (L d)))
    (hJ : ∀ L : StrongDual ℝ (Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T)),
      Tendsto (fun j => L (Js j)) atTop (𝓝 (L Xi)))
    (hR : Tendsto Rs atTop (𝓝 r)) :
    ∀ v : Lp V p.q (timeMeasure b T),
      Integrable (fun t => d t (v t)) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, inner ℝ (Xi (x, t)) ((v t).gradientLp x)
        ∂spatialMeasure D) (timeMeasure b T) ∧
      Integrable (fun t => ∫ x, r (x, t) * (v t).scalarLp x
        ∂spatialMeasure D) (timeMeasure b T) ∧
      (∫ t, d t (v t) ∂timeMeasure b T) +
        (∫ t, ∫ x, inner ℝ (Xi (x, t)) ((v t).gradientLp x)
          ∂spatialMeasure D ∂timeMeasure b T) =
        ∫ t, ∫ x, r (x, t) * (v t).scalarLp x
          ∂spatialMeasure D ∂timeMeasure b T := by
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  let B : Vstar →L[ℝ] V →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ).flip
  let pairing : Lp Vstar p.dual.q (timeMeasure b T) →L[ℝ]
      Lp V p.q (timeMeasure b T) →L[ℝ] ℝ :=
    ContinuousLinearMap.lpPairing (timeMeasure b T) p.dual.q p.q B
  have hpairing_apply (f : Lp Vstar p.dual.q (timeMeasure b T))
      (w : Lp V p.q (timeMeasure b T)) :
      (pairing.flip w) f = ∫ t, f t (w t) ∂timeMeasure b T := by
    change (ContinuousLinearMap.lpPairing (timeMeasure b T) p.dual.q p.q B) f w = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [] with t
    simp only [B, ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply]
  have hpairing_integrable (f : Lp Vstar p.dual.q (timeMeasure b T))
      (w : Lp V p.q (timeMeasure b T)) :
      Integrable (fun t => f t (w t)) (timeMeasure b T) := by
    have hmem : MemLp (fun t : Time b T => B (f t) (w t)) 1 (timeMeasure b T) :=
      B.memLp_of_bilin 1 (Lp.memLp f) (Lp.memLp w)
    have hint : Integrable (fun t : Time b T => B (f t) (w t))
        (timeMeasure b T) := memLp_one_iff_integrable.mp hmem
    apply hint.congr
    filter_upwards [] with t
    simp only [B, ContinuousLinearMap.flip_apply, ContinuousLinearMap.apply_apply]
  have hfinite := integral_equation_for_euler_family hn p ho hb hbt K hK dc Jc Rc heq ds Js Rs hds hJs hRs
  obtain ⟨AF, AR, _hAF, _hAR, hmaps⟩ :=
    Equation.Internal.Evolution.exists_spaceTimeDensityToDual
      (hn := hn) (p := p) (ho := ho) (hb := hb) (b := b) (T := T)
  have hRweak : ∀ L : StrongDual ℝ (Lp ℝ p.dual.q (spaceTimeMeasure D b T)),
      Tendsto (fun j => L (Rs j)) atTop (𝓝 (L r)) := by
    intro L
    exact (L.continuous.tendsto r).comp hR
  have hweakDensity :=
    Equation.Internal.Evolution.tendsto_weak_dualDensityDifference
      (AF := AF) (AR := AR) (Fs := Js) (Rs := Rs) (F := Xi) (R := r) hJ hRweak
  have hcombined
      (L : StrongDual ℝ (Lp Vstar p.dual.q (timeMeasure b T))) :
      Tendsto (fun j => L (ds j) -
        L (Equation.Internal.Evolution.dualDensityDifference AF AR (Js j, Rs j))) atTop
        (𝓝 (L d - L (Equation.Internal.Evolution.dualDensityDifference AF AR (Xi, r)))) :=
    (hd L).sub (hweakDensity L)
  have hflux_ae (F : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T))
      (R : Lp ℝ p.dual.q (spaceTimeMeasure D b T))
      (w : Lp V p.q (timeMeasure b T)) :
      (fun t => AF F t (w t)) =ᵐ[timeMeasure b T]
        (fun t => ∫ x, inner ℝ (F (x, t)) ((w t).gradientLp x)
          ∂spatialMeasure D) := by
    filter_upwards [(hmaps F R).2] with t ht
    rcases ht (w t) with ⟨_, _, hAF, _, _, _⟩
    exact hAF
  have hreact_ae (F : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T))
      (R : Lp ℝ p.dual.q (spaceTimeMeasure D b T))
      (w : Lp V p.q (timeMeasure b T)) :
      (fun t => AR R t (w t)) =ᵐ[timeMeasure b T]
        (fun t => ∫ x, R (x, t) * (w t).scalarLp x ∂spatialMeasure D) := by
    filter_upwards [(hmaps F R).2] with t ht
    rcases ht (w t) with ⟨_, _, _, hAR, _, _⟩
    exact hAR
  have hAF_integral (F : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T))
      (R : Lp ℝ p.dual.q (spaceTimeMeasure D b T))
      (w : Lp V p.q (timeMeasure b T)) :
      (pairing.flip w) (AF F) = ∫ t, ∫ x, inner ℝ (F (x, t)) ((w t).gradientLp x)
        ∂spatialMeasure D ∂timeMeasure b T := by
    rw [hpairing_apply]
    exact integral_congr_ae (hflux_ae F R w)
  have hAR_integral (F : Lp (HilbertVec n) p.dual.q (spaceTimeMeasure D b T))
      (R : Lp ℝ p.dual.q (spaceTimeMeasure D b T))
      (w : Lp V p.q (timeMeasure b T)) :
      (pairing.flip w) (AR R) = ∫ t, ∫ x, R (x, t) * (w t).scalarLp x
        ∂spatialMeasure D ∂timeMeasure b T := by
    rw [hpairing_apply]
    exact integral_congr_ae (hreact_ae F R w)
  intro v
  have hdInt := hpairing_integrable d v
  have hfluxLimit := hflux_ae Xi r v
  have hreactLimit := hreact_ae Xi r v
  have hfluxInt : Integrable
      (fun t => ∫ x, inner ℝ (Xi (x, t)) ((v t).gradientLp x)
        ∂spatialMeasure D) (timeMeasure b T) := by
    exact (hpairing_integrable (AF Xi) v).congr hfluxLimit
  have hreactInt : Integrable
      (fun t => ∫ x, r (x, t) * (v t).scalarLp x ∂spatialMeasure D)
        (timeMeasure b T) := by
    exact (hpairing_integrable (AR r) v).congr hreactLimit
  have hzero (j : ℕ) :
      (pairing.flip v) (ds j) - (pairing.flip v)
        (Equation.Internal.Evolution.dualDensityDifference AF AR (Js j, Rs j)) = 0 := by
    rcases hfinite j v with ⟨_, _, _, heqj⟩
    calc
      (pairing.flip v) (ds j) - (pairing.flip v)
          (Equation.Internal.Evolution.dualDensityDifference AF AR (Js j, Rs j)) =
          (∫ t, ds j t (v t) ∂timeMeasure b T) -
            ((∫ t, ∫ x, Rs j (x, t) * (v t).scalarLp x
              ∂spatialMeasure D ∂timeMeasure b T) -
              (∫ t, ∫ x, inner ℝ (Js j (x, t)) ((v t).gradientLp x)
                ∂spatialMeasure D ∂timeMeasure b T)) := by
        rw [hpairing_apply, Equation.Internal.Evolution.dualDensityDifference_apply,
          map_sub, hAR_integral (Js j) (Rs j) v, hAF_integral (Js j) (Rs j) v]
      _ = 0 := by linarith
  have hconst : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hzeroT : Tendsto
      (fun j => (pairing.flip v) (ds j) - (pairing.flip v)
        (Equation.Internal.Evolution.dualDensityDifference AF AR (Js j, Rs j))) atTop (𝓝 0) :=
    hconst.congr' (Eventually.of_forall fun j => (hzero j).symm)
  have hvalue : (pairing.flip v) d - (pairing.flip v)
      (Equation.Internal.Evolution.dualDensityDifference AF AR (Xi, r)) = 0 :=
    tendsto_nhds_unique (hcombined (pairing.flip v)) hzeroT
  have hvalueInt :
      (∫ t, d t (v t) ∂timeMeasure b T) -
        ((∫ t, ∫ x, r (x, t) * (v t).scalarLp x
          ∂spatialMeasure D ∂timeMeasure b T) -
          (∫ t, ∫ x, inner ℝ (Xi (x, t)) ((v t).gradientLp x)
            ∂spatialMeasure D ∂timeMeasure b T)) = 0 := by
    calc
      _ = (pairing.flip v) d - (pairing.flip v)
          (Equation.Internal.Evolution.dualDensityDifference AF AR (Xi, r)) := by
        rw [hpairing_apply, Equation.Internal.Evolution.dualDensityDifference_apply,
          map_sub, hAR_integral Xi r v, hAF_integral Xi r v]
      _ = 0 := hvalue
  refine ⟨hdInt, hfluxInt, hreactInt, ?_⟩
  linarith [hvalueInt]

end PParabolic.Internal.TierA.IntegralEquationOfWeakStrongLimits
