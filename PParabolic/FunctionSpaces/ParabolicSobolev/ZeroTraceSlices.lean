/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.FunctionSpaces.Sobolev.SobolevZero
import PParabolic.Equation.Weak.Basic.Profiles

/-! Reusable zero-trace properties of spatial slices of energy profiles. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace PParabolic.FunctionSpaces.Evolution

/-- A profile that agrees almost everywhere with zero-trace Sobolev slices has
zero trace with its coherent energy gradient. -/
theorem ae_memSobolevZero_of_matching_profile {n : ℕ} (p : Exponent)
    {D : Set (Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {b T : ℝ} (u : Space n × ℝ → ℝ) (G : Space n × ℝ → HilbertVec n)
    (hE : Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G)
    (w : ℝ → FunctionSpaces.ZeroTraceClass p hD)
    (hwval : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ((w t).val.fst : Space n → ℝ) =ᵐ[volume.restrict D]
        fun x => u (x,t)) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemSobolevZero p D (fun x => u (x,t)) (fun x => G (x,t)) := by
  obtain ⟨z, hz, hzsec⟩ :=
    Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile hD hDb hE
  filter_upwards [hwval, hzsec] with t hwt ⟨hzu, hzg⟩
  have hsobValue :
      (FunctionSpaces.ZeroTraceClass.toSobolev p hD (w t)).val.fst =
        (z t).val.fst := by
    apply Lp.ext
    exact hwt.trans hzu.symm
  have hsob : FunctionSpaces.ZeroTraceClass.toSobolev p hD (w t) = z t :=
    Sobolev.value_injective p hD hsobValue
  have hgradLp : (w t).val.snd = (z t).val.snd := by
    have h := congrArg (fun q : Sobolev p hD => q.val.snd) hsob
    change (w t).val.snd = (z t).val.snd at h
    exact h
  have hgrad : (w t).val.snd =ᵐ[volume.restrict D] fun x => G (x,t) :=
    (Lp.ext_iff.mp hgradLp).trans hzg
  exact (FunctionSpaces.Internal.memSobolevZero_iff p hD
    (fun x => u (x,t)) (fun x => G (x,t))).2 ⟨w t, hwt, hgrad⟩

end PParabolic.FunctionSpaces.Evolution
