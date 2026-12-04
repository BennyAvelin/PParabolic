/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.API.ExponentGuards

public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
public import PParabolic.FunctionSpaces.TimeDependent.GelfandEnergyPath
public import PParabolic.FunctionSpaces.TimeDependent.DerivativeSub
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Normed.Module.Convex
public import PParabolic.Analysis.BoundedSuperposition
namespace Wiener
end Wiener
namespace Wiener.DirichletSpace
end Wiener.DirichletSpace
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.HasLateralAgreement
end Wiener.Evolution.HasLateralAgreement
namespace Wiener.Evolution.IsFullEnergyWitness
end Wiener.Evolution.IsFullEnergyWitness


/-! Difference identities for the full Sobolev energy class.
Only the difference has zero lateral data; neither individual profile is
required to lie in the Dirichlet space. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.DirichletSpace
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D}

/-- The literal inclusion of the gradient-norm Dirichlet space in full W1p. -/
def _root_.PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb →L[ℝ] PParabolic.Sobolev p ho :=
  (PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho).toContinuousLinearMap.comp
    (PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv (hn := hn) (p := p) (ho := ho) (hb := hb)).toContinuousLinearMap

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_fst (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap w).val.fst = w.scalarLp := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
    (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap w).val.snd = w.gradientLp := rfl

/-- Shared H values identify the full Sobolev difference, including its gradient. -/
theorem _root_.PParabolic.FunctionSpaces.DirichletSpace.toSobolev_eq_sub_of_value_ae
    (hp : PParabolic.IsEnergyExponent n p)
    (w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (z₁ z₂ : PParabolic.Sobolev p ho)
    (v₁ v₂ : PParabolic.FunctionSpaces.ValueLp D)
    (h₁ : (z₁.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v₁)
    (h₂ : (z₂.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v₂)
    (hw : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp) = v₁ - v₂) :
    PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap w = z₁ - z₂ := by
  apply PParabolic.Sobolev.value_injective p ho
  change w.scalarLp = (z₁ - z₂).val.fst
  change w.scalarLp = z₁.val.fst - z₂.val.fst
  apply Lp.ext
  filter_upwards [w.toValueLp_ae hp, h₁, h₂,
    Lp.coeFn_sub z₁.val.fst z₂.val.fst, Lp.coeFn_sub v₁ v₂] with x hJ hz₁ hz₂ hz hH
  rw [← hJ, hw, hH, hz]
  change v₁ x - v₂ x = z₁.val.fst x - z₂.val.fst x
  rw [hz₁, hz₂]

end Wiener.DirichletSpace

namespace Wiener.Evolution
variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

theorem _root_.PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement.refl
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp u u := by
  refine ⟨fun _ => 0, MemLp.zero, Eventually.of_forall fun t => ?_⟩
  rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_zero, sub_self]

theorem _root_.PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement.symm
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {u v : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (h : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp u v) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u := by
  obtain ⟨w, hw, hJ⟩ := h
  refine ⟨fun t => -w t, hw.neg, ?_⟩
  filter_upwards [hJ] with t ht
  change PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLinear hp (-w t) = _
  rw [map_neg]
  change -(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w t)) = _
  rw [ht]
  abel

theorem _root_.PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement.trans
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) {u v r : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    (h₁ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp u v)
    (h₂ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v r) :
    PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp u r := by
  obtain ⟨w₁, hw₁, hJ₁⟩ := h₁
  obtain ⟨w₂, hw₂, hJ₂⟩ := h₂
  refine ⟨fun t => w₁ t + w₂ t, hw₁.add hw₂, ?_⟩
  filter_upwards [hJ₁, hJ₂] with t ht₁ ht₂
  rw [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_add, ht₁, ht₂]
  abel

/-- The lateral witness is the actual full Sobolev difference almost everywhere. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness.ae_sobolev_difference
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z₁ z₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h₁ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u₁ z₁ d₁)
    (h₂ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u₂ z₂ d₂)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hJ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = u₁.interior t - u₂.interior t) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t) = z₁ t - z₂ t := by
  filter_upwards [h₁.2.2.1, h₂.2.2.1, hJ] with t ht₁ ht₂ ht
  exact PParabolic.FunctionSpaces.DirichletSpace.toSobolev_eq_sub_of_value_ae hp (w t) (z₁ t) (z₂ t)
    (u₁.interior t) (u₂.interior t) ht₁ ht₂ ht

/-- The shared H path uniquely identifies the full spatial Sobolev profiles. -/
private theorem IsFullEnergyWitness.ae_eq_profiles_of_path_eq
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z₁ z₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h₁ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u₁ z₁ d₁)
    (h₂ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u₂ z₂ d₂)
    (hpath : u₁ = u₂) : z₁ =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T] z₂ := by
  subst u₂
  filter_upwards [h₁.2.2.1, h₂.2.2.1] with t ht₁ ht₂
  apply PParabolic.Sobolev.value_injective p ho
  exact Lp.ext (ht₁.trans ht₂.symm)

/-- Full energy paths with common lateral data have the original all-closed-time
quadratic difference identity. Energy is derived from their original derivatives. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness.difference_energy_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {u₁ u₂ : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z₁ z₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {d₁ d₂ : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (h₁ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u₁ z₁ d₁)
    (h₂ : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u₂ z₂ d₂)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hJ : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = u₁.interior t - u₂.interior t) :
    Integrable (fun t => (d₁ t - d₂ t) (w t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
        (1/2 : ℝ) * ‖(u₁ - u₂) t‖^2 - (1/2 : ℝ) * ‖(u₁ - u₂) s‖^2 =
          ∫ τ, (d₁ τ - d₂ τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hdiff : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (u₁ - u₂)
      (fun t => d₁ t - d₂ t) :=
    h₁.2.2.2.sub hp h₂.2.2.2 h₁.2.1 h₂.2.1
  have hshared : (fun t => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (u₁ - u₂).interior := hJ
  have hH := (memLp_congr_ae hshared).2 ((u₁ - u₂).memLp_interior ∞)
  have hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp))
        ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, (d₁ t - d₂ t) v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    intro v φ hφ hc hs
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ ((u₁ - u₂).interior t)
          ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards [hshared] with t ht
        rw [ht]
      _ = _ := hdiff v φ hφ hc hs
  obtain ⟨U, ⟨hU, hpair, _, henergy⟩, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_gelfand_energy_path hp hbt hw (h₁.2.1.sub h₂.2.1) hH hweak
  have hpath : U = u₁ - u₂ :=
    PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt U (u₁ - u₂) (hU.symm.trans hshared)
  subst U
  exact ⟨hpair, henergy⟩

end Wiener.Evolution
