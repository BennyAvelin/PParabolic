/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.BochnerIdeal
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Comparison of a zero-Dirichlet evolution with a nonnegative full-energy
solution on the same domain. The positive-part test needs no lateral equality. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Wiener.Evolution Wiener.Replacement Wiener.Replacement.Order

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The order ideal constructs the positive part of inner minus outer, with
its actual H value and strict mask of the full physical gradient difference. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_zeroDirichlet_full_positivePart
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {v u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {dv du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) v zv dv)
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (hun : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u.interior t x) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart ((v - u).interior t - 0)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => if 0 < v.interior t x - u.interior t x then
            (zv t).gradientLp x - (zu t).val.snd x else 0) := by
  let z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho :=
    fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv t)
  have hvf : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v z dv := hv.toFullEnergyWitness hp
  let w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (zu t) (-zv t)
  have hw : MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := PParabolic.Existence.Internal.Replacement.Order.memLp_lowerTest hu.1 hv.1.neg
  have hclass : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w t) = PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (z t - zu t) := by
    filter_upwards [hun, hu.2.2.1] with t ht hzu
    have hnonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ (zu t).val.fst x := by
      filter_upwards [ht, hzu] with x hx hy
      exact hy.symm ▸ hx
    change PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (PParabolic.Existence.Internal.Replacement.Order.lowerTest (zu t) (-zv t)) = _
    rw [PParabolic.Existence.Internal.Replacement.Order.lowerTest_toSobolev, neg_neg, PParabolic.Existence.Internal.Replacement.Order.positivePartClass_eq_of_nonneg (zu t) hnonneg]
  refine ⟨w, hw, ?_, ?_⟩
  · filter_upwards [hclass, hvf.2.2.1, hu.2.2.1] with t ht hvval huval
    have hs : (w t).scalarLp = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (z t - zu t)).val.fst :=
      congrArg (fun a : PParabolic.Sobolev p ho => a.val.fst) ht
    apply Lp.ext
    filter_upwards [(w t).toValueLp_ae hp,
      PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (z t - zu t),
      Lp.coeFn_sub (z t).val.fst (zu t).val.fst, hvval, huval,
      Lp.coeFn_posPart ((v - u).interior t - 0),
      Lp.coeFn_sub (v.interior t) (u.interior t)] with x hJw hpos hsub hvx hux hHpos hHsub
    rw [hJw, hs, hpos]
    change max (((z t).val.fst - (zu t).val.fst) x) 0 = _
    rw [hsub, Pi.sub_apply, hvx, hux, hHpos]
    simp only [sub_zero, PParabolic.FunctionSpaces.Evolution.HPath.interior, ContinuousMap.sub_apply] at hHsub ⊢
    rw [hHsub]
    rfl
  · filter_upwards [hclass, hvf.2.2.1, hu.2.2.1] with t ht hvval huval
    have hg : (w t).gradientLp = (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (z t - zu t)).val.snd :=
      congrArg (fun a : PParabolic.Sobolev p ho => a.val.snd) ht
    rw [hg]
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_gradient_ae (z t - zu t),
      Lp.coeFn_sub (z t).val.fst (zu t).val.fst,
      Lp.coeFn_sub (z t).val.snd (zu t).val.snd, hvval, huval] with x hx hsub hgrad hvx hux
    rw [hx]
    change (if 0 < ((z t).val.fst - (zu t).val.fst) x then
      ((z t).val.snd - (zu t).val.snd) x else 0) = _
    rw [hsub, hgrad, Pi.sub_apply, Pi.sub_apply, hvx, hux]
    rfl

/-- A zero-Dirichlet homogeneous solution stays below a nonnegative full-energy
homogeneous solution from ordered actual initial values, at every closed time. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.zeroDirichlet_le_full_of_initial_le
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {v u : PParabolic.FunctionSpaces.Evolution.HPath D b T}
    {zv : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {dv du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) v zv dv)
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) zu du)
    (hun : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u.interior t x)
    (hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v t x ≤ u t x := by
  obtain ⟨w, hw, hwH, hwG⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_zeroDirichlet_full_positivePart hp hv hu hun
  have heV : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0)
      (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (zv t)) dv := by
    filter_upwards [hv.2.2.2.2] with t ht
    intro a
    simpa only [PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht a
  have hpair := PParabolic.Existence.Internal.Replacement.full_difference_positivePart_pairing_nonpos hp heV heU
    (Eventually.of_forall fun _ => le_rfl) hwH hwG
  obtain ⟨_, hE⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt (v - u) 0
    (hv.2.1.sub hu.2.1) hw
    (hv.2.2.2.1.sub hp hu.2.2.2 hv.2.1 hu.2.1) hwH
  have hzE : PParabolic.Analysis.Internal.Analysis.positivePartEnergy ((v - u) (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) 0 = 0 := by
    apply (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr
    filter_upwards [hi, Lp.coeFn_sub (v (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) (u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)),
      Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hs hz
    change (v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) - u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x
    rw [hs, hz]
    exact sub_nonpos.mpr hx
  intro t
  have hEt := hE (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  rw [hzE, sub_zero] at hEt
  have hI : (∫ τ, (dv τ - du τ) (w τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t) ≤ 0 :=
    integral_nonpos_of_ae (hpair.filter_mono (ae_mono Measure.restrict_le_self))
  have he0 := le_antisymm (hEt.trans_le hI)
    (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_nonneg ((v - u) t) 0)
  have ho := (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mp he0
  filter_upwards [ho, Lp.coeFn_sub (v t) (u t),
    Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hsub hzero
  change (v t - u t) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x at hx
  rw [hsub, hzero] at hx
  exact sub_nonpos.mp hx

end Wiener.LocalEnergy.Singular
