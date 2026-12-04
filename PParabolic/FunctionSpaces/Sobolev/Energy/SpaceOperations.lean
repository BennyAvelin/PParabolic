/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceLinear
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
namespace Wiener
end Wiener
namespace Wiener.EnergySpace
end Wiener.EnergySpace


/-! Literal operations on the zero-trace gradient/value graph. -/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Wiener.EnergySpace

/-- The zero value and zero gradient form an energy graph element. -/
def _root_.PParabolic.FunctionSpaces.EnergySpace.zero {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) : PParabolic.FunctionSpaces.EnergySpace p D :=
  ⟨(0, 0), by
    obtain ⟨w, hwv, hwg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_zero D p
    refine ⟨w, ?_, ?_⟩
    · rw [hwv]
      exact Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
    · rw [hwg]
      exact Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)⟩

/-- Addition uses exactly the sum of the two value and gradient classes. -/
def _root_.PParabolic.FunctionSpaces.EnergySpace.add {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (u v : PParabolic.FunctionSpaces.EnergySpace p D) : PParabolic.FunctionSpaces.EnergySpace p D :=
  ⟨(u.gradient + v.gradient, u.value + v.value), by
    obtain ⟨uw, huv, hug⟩ := u.represents
    obtain ⟨vw, hvv, hvg⟩ := v.represents
    obtain ⟨w, hwv, hwg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_add hD p uw vw
    refine ⟨w, ?_, ?_⟩
    · rw [hwv]
      exact (Lp.coeFn_add u.value v.value).trans (huv.add hvv)
    · rw [hwg]
      filter_upwards [Lp.coeFn_add u.gradient v.gradient, hug, hvg] with x hx hu hv
      rw [hx, Pi.add_apply, hu, hv]
      rfl⟩

/-- Scalar multiplication fixes the scaled gradient and value classes. -/
def _root_.PParabolic.FunctionSpaces.EnergySpace.smul {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (c : ℝ) (u : PParabolic.FunctionSpaces.EnergySpace p D) : PParabolic.FunctionSpaces.EnergySpace p D :=
  ⟨(c • u.gradient, c • u.value), by
    obtain ⟨uw, huv, hug⟩ := u.represents
    obtain ⟨w, hwv, hwg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_smul p c uw
    refine ⟨w, ?_, ?_⟩
    · rw [hwv]
      filter_upwards [Lp.coeFn_smul c u.value, huv] with x hx hu
      rw [hx, Pi.smul_apply, hu]
      rfl
    · rw [hwg]
      filter_upwards [Lp.coeFn_smul c u.gradient, hug] with x hx hu
      rw [hx, Pi.smul_apply, hu]
      rfl⟩

/-- Subtraction fixes the difference of the gradient and value classes. -/
def _root_.PParabolic.FunctionSpaces.EnergySpace.sub {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (u v : PParabolic.FunctionSpaces.EnergySpace p D) : PParabolic.FunctionSpaces.EnergySpace p D :=
  ⟨(u.gradient - v.gradient, u.value - v.value), by
    obtain ⟨uw, huv, hug⟩ := u.represents
    obtain ⟨vw, hvv, hvg⟩ := v.represents
    obtain ⟨w, hwv, hwg⟩ := PParabolic.FunctionSpaces.Internal.exists_w10p_sub hD p uw vw
    refine ⟨w, ?_, ?_⟩
    · rw [hwv]
      exact (Lp.coeFn_sub u.value v.value).trans (huv.sub hvv)
    · rw [hwg]
      filter_upwards [Lp.coeFn_sub u.gradient v.gradient, hug, hvg] with x hx hu hv
      rw [hx, Pi.sub_apply, hu, hv]
      rfl⟩

@[simp] theorem _root_.PParabolic.FunctionSpaces.EnergySpace.value_zero {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) :
    (PParabolic.FunctionSpaces.EnergySpace.zero p D).value = 0 := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.EnergySpace.gradient_zero {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) :
    (PParabolic.FunctionSpaces.EnergySpace.zero p D).gradient = 0 := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.EnergySpace.value_add {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (u v : PParabolic.FunctionSpaces.EnergySpace p D) :
    (PParabolic.FunctionSpaces.EnergySpace.add hD u v).value = u.value + v.value := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.EnergySpace.gradient_add {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (u v : PParabolic.FunctionSpaces.EnergySpace p D) :
    (PParabolic.FunctionSpaces.EnergySpace.add hD u v).gradient = u.gradient + v.gradient := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.EnergySpace.value_smul {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (c : ℝ) (u : PParabolic.FunctionSpaces.EnergySpace p D) :
    (PParabolic.FunctionSpaces.EnergySpace.smul c u).value = c • u.value := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.EnergySpace.gradient_smul {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (c : ℝ) (u : PParabolic.FunctionSpaces.EnergySpace p D) :
    (PParabolic.FunctionSpaces.EnergySpace.smul c u).gradient = c • u.gradient := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.EnergySpace.value_sub {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (u v : PParabolic.FunctionSpaces.EnergySpace p D) :
    (PParabolic.FunctionSpaces.EnergySpace.sub hD u v).value = u.value - v.value := rfl

@[simp] theorem _root_.PParabolic.FunctionSpaces.EnergySpace.gradient_sub {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (u v : PParabolic.FunctionSpaces.EnergySpace p D) :
    (PParabolic.FunctionSpaces.EnergySpace.sub hD u v).gradient = u.gradient - v.gradient := rfl

end Wiener.EnergySpace
end
