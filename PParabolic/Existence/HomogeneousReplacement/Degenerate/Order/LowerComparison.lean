/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.BochnerIdeal
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.UpperComparison
import PParabolic.Equation.Evolution.TruncationDissipativity
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Lower comparison for arbitrary full Sobolev candidates. The negative-part
Dirichlet test is produced internally from the original full background and
genuine lateral difference; it is never an extra premise. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Function
open scoped ENNReal ContDiff
namespace Wiener.Replacement
open Wiener.Evolution Wiener.Replacement.Order

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- Full-class negative-part admissibility, including Bochner measurability,
the exact H representative and the actual masked physical full gradient. -/
private theorem exists_full_negativePart
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {v u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zv zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {dv du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v zv dv)
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (hun : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u.interior t x)
    (hl : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart ((-v).interior t - 0)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => if 0 < -v.interior t x then -(zv t).val.snd x else 0) := by
  obtain ⟨a, ha, hJ⟩ := hl
  let w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (zu t) (a t)
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Existence.Internal.Replacement.Order.memLp_lowerTest hu.1 ha
  have hclass : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t) = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (-(zv t)) := by
    filter_upwards [hun, hu.2.2.1, hv.ae_sobolev_difference hp hu hJ] with t ht hzu hdiff
    have hnonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ (zu t).val.fst x := by
      filter_upwards [ht, hzu] with x hx hy
      exact hy.symm ▸ hx
    exact PParabolic.Existence.Internal.Replacement.Order.lowerTest_toSobolev_of_nonneg (zu t) (zv t) (a t) hnonneg hdiff
  refine ⟨w, hw, ?_, ?_⟩
  · filter_upwards [hclass, hv.2.2.1] with t ht hval
    have hs : (w t).scalarLp = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (-(zv t))).val.fst :=
      congrArg (fun z : PParabolic.Sobolev p ho => z.val.fst) ht
    apply Lp.ext
    filter_upwards [(w t).toValueLp_ae hp,
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (-(zv t)), Lp.coeFn_neg (zv t).val.fst, hval,
      Lp.coeFn_posPart ((-v).interior t - 0),
      Lp.coeFn_neg (v.interior t)] with x hJw hpos hneg hvx hHpos hHneg
    rw [hJw, hs, hpos]
    change max ((-(zv t).val.fst) x) 0 = _
    rw [hneg, Pi.neg_apply, hvx, hHpos]
    simp only [sub_zero, PParabolic.FunctionSpaces.Evolution.HPath.interior, ContinuousMap.neg_apply] at hHneg ⊢
    rw [hHneg]
    rfl
  · filter_upwards [hclass, hv.2.2.1] with t ht hval
    have hg : (w t).gradientLp = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (-(zv t))).val.snd :=
      congrArg (fun z : PParabolic.Sobolev p ho => z.val.snd) ht
    rw [hg]
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae (-(zv t)),
      Lp.coeFn_neg (zv t).val.fst, Lp.coeFn_neg (zv t).val.snd, hval] with x hx hn₁ hn₂ hvx
    rw [hx]
    change (if 0 < (-(zv t).val.fst) x then (-(zv t).val.snd) x else 0) = _
    rw [hn₁, hn₂, Pi.neg_apply, Pi.neg_apply, hvx]

/-- Nonnegative original full initial and lateral data imply nonnegativity at
every closed time. The actual negative-part admissibility is consumed internally. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.full_energy_homogeneous_nonneg
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {v u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zv zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {dv du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v zv dv)
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (heV : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) zv dv)
    (hun : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u.interior t x)
    (hl : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u)
    (hi : v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ v t x := by
  obtain ⟨w, hw, hH, hG⟩ := Wiener.Replacement.exists_full_negativePart hp hv hu hun hl
  have hsign : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (-dv t) (w t) ≤ 0 := by
    filter_upwards [heV, hG] with t ht hg
    have hflux : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zv t).val.snd x))
        ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ 0 := by
      apply integral_nonpos_of_ae
      filter_upwards [hg] with x hx
      rw [hx]
      split_ifs
      · rw [inner_neg_right]
        apply neg_nonpos.mpr
        simpa only [PParabolic.Equation.Internal.pFlux_zero, sub_zero] using PParabolic.Equation.Internal.pFlux_monotone p ((zv t).val.snd x) 0
      · simp only [inner_zero_right, Pi.zero_apply, le_refl]
    have he := ht (w t)
    simp only [zero_mul, integral_zero] at he
    change -dv t (w t) ≤ 0
    linarith only [he, hflux]
  have hweakNeg : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp (-v) (fun t => -dv t) := by
    simpa only [neg_one_smul] using hv.2.2.2.neg hp
  obtain ⟨_, hE⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt (-v) 0 hv.2.1.neg hw hweakNeg hH
  have hclosed : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u t x := by
    have hn : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ u.interior t x := by
      filter_upwards [hun] with t ht
      filter_upwards [ht, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
      simpa only [hz, Pi.zero_apply] using hx
    have hc := PParabolic.Analysis.Internal.Analysis.order_closed_paths_of_ae hbt
      (fun _ : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => (0 : PParabolic.FunctionSpaces.ValueLp D)) u continuous_const u.continuous hn
    intro t
    filter_upwards [hc t, Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    simpa only [hz, Pi.zero_apply] using hx
  have hzero : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((-v) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) 0 = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    change ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, (-(v (PParabolic.FunctionSpaces.Evolution.initialTime hbt))) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x
    rw [hi]
    filter_upwards [hclosed (PParabolic.FunctionSpaces.Evolution.initialTime hbt), Lp.coeFn_neg (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hn hz
    rw [hn, hz]
    exact neg_nonpos.mpr hx
  intro t
  have hEt := hE (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  rw [hzero, sub_zero] at hEt
  have hI : (∫ τ, (-dv τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    integral_nonpos_of_ae (hsign.filter_mono (ae_mono Measure.restrict_le_self))
  have hzE := le_antisymm (hEt.trans_le hI) (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _)
  have ho := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp hzE
  filter_upwards [ho, Lp.coeFn_neg (v t), Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hn hz
  change (-(v t)) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x at hx
  rw [hn, hz] at hx
  exact neg_nonpos.mp hx

end Wiener.Replacement
