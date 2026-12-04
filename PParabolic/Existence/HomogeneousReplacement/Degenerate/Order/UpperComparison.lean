/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Existence.HomogeneousReplacement.Degenerate.FullComparison
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletTruncation
public import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeIdentity
import Mathlib.MeasureTheory.Measure.Prod
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement


/-! Upper comparison in the full Sobolev class. The actual lateral difference
produces the positive-part test, including its physical gradient and Bochner
measurability. Both original V-star derivatives are retained. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Replacement
open Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- The positive part is internally constructed from the original lateral
agreement. Its gradient is the strict mask of the full Sobolev gradient difference. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_full_difference_positivePart
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {v u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zv zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {dv du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v zv dv)
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (hl : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u) :
    ∃ w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      MemLp w p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart ((v - u).interior t - 0)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => if 0 < (v.interior t x - u.interior t x) then
            (zv t).val.snd x - (zu t).val.snd x else 0) := by
  obtain ⟨a, ha, hJ⟩ := hl
  obtain ⟨c, w, hc, hw, hfull⟩ :=
    PParabolic.FunctionSpaces.DirichletSpace.exists_positivePart_memLp a ha (le_refl (0 : ℝ))
  have hc0 : c = 0 := Lp.ext (hc.trans (Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)).symm)
  subst c
  refine ⟨w, hw, ?_, ?_⟩
  · filter_upwards [hJ] with t ht
    simpa only [ht, PParabolic.FunctionSpaces.Evolution.HPath.interior, ContinuousMap.sub_apply] using
      ((hfull t).2.2.2 hp).1
  · filter_upwards [hJ, PParabolic.Existence.Internal.Replacement.ae_full_gradient_difference hp hv hu hJ] with t ht hg
    filter_upwards [(hfull t).2.1, (a t).toValueLp_ae hp,
      Lp.coeFn_sub (v.interior t) (u.interior t),
      Lp.coeFn_sub (zv t).val.snd (zu t).val.snd] with x hx hax hvx hzx
    rw [hx]
    change (if 0 < (a t).scalarLp x then (a t).gradientLp x else 0) = _
    rw [← hax, ht, hvx, hg, hzx]
    rfl

/-- Literal forcing sign and monotonicity make the original derivative
difference nonpositive on the internally produced positive part. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.full_difference_positivePart_pairing_nonpos
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    {v u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zv zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {dv du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (heV : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) zv dv)
    (heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f zu du)
    (hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y)
    {w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    (hwH : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp) = Lp.posPart ((v - u).interior t - 0))
    (hwG : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((w t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => if 0 < (v.interior t x - u.interior t x) then
          (zv t).val.snd x - (zu t).val.snd x else 0)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (dv t - du t) (w t) ≤ 0 := by
  have hft : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ f (x, t) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hf)
  filter_upwards [heV, heU, hwH, hwG, hft] with t hV hU hH hG hsign
  have hn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x) := by
    rw [hH]
    filter_upwards [Lp.coeFn_posPart ((v - u).interior t - 0)] with x hx
    rw [hx]
    exact le_max_right _ _
  have hload : 0 ≤ ∫ x, f (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    apply integral_nonneg_of_ae
    filter_upwards [hsign, hn] with x hx hy
    exact mul_nonneg hx hy
  have hflux : 0 ≤ (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zv t).val.snd x))
      ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
      ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((zu t).val.snd x))
        ((w t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [← integral_sub
      (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zv t).val.snd) (Lp.memLp (w t).gradientLp))
      (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (zu t).val.snd) (Lp.memLp (w t).gradientLp))]
    apply integral_nonneg_of_ae
    filter_upwards [hG] with x hx
    rw [← inner_sub_left, hx]
    split_ifs
    · exact PParabolic.Equation.Internal.pFlux_monotone p _ _
    · simp only [inner_zero_right, Pi.zero_apply, le_refl]
  have hVeq := hV (w t)
  have hUeq := hU (w t)
  simp only [zero_mul, integral_zero] at hVeq
  change dv t (w t) - du t (w t) ≤ 0
  linarith only [hVeq, hUeq, hload, hflux]

/-- Upper comparison holds at every closed time, including both endpoints,
for arbitrary full energy candidates sharing initial and lateral data. -/
private theorem full_energy_homogeneous_le_forced
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    {v u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zv zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {dv du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v zv dv)
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (heV : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) zv dv)
    (heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f zu du)
    (hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y)
    (hl : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u)
    (hi : v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v t x ≤ u t x := by
  obtain ⟨w, hw, hwH, hwG⟩ := PParabolic.Existence.Internal.Replacement.exists_full_difference_positivePart hp hv hu hl
  have hpair := PParabolic.Existence.Internal.Replacement.full_difference_positivePart_pairing_nonpos hp heV heU hf hwH hwG
  obtain ⟨_, hE⟩ := PParabolic.FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity hp hbt (v - u) 0
    (hv.2.1.sub hu.2.1) hw
    (hv.2.2.2.sub hp hu.2.2.2 hv.2.1 hu.2.1) hwH
  have hz : (v - u) (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0 := sub_eq_zero.mpr hi
  have hzE : PParabolic.Analysis.Internal.Analysis.positivePartEnergy (0 : PParabolic.FunctionSpaces.ValueLp D) 0 = 0 :=
    (PParabolic.Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff _ _).mpr (Eventually.of_forall fun _ => le_refl _)
  intro t
  have hEt := hE (PParabolic.FunctionSpaces.Evolution.initialTime hbt) t t.property.1
  rw [hz, hzE, sub_zero] at hEt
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

/-- Exact original-U upper conclusion; no new representative is selected. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.full_energy_homogeneous_le_original
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {f U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ}
    {v u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {zv zu : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho}
    {dv du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hv : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v zv dv)
    (hu : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u zu du)
    (heV : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) zv dv)
    (heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f zu du)
    (hf : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y)
    (hl : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u)
    (hi : v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt))
    (hU : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U (x, t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v.interior t x ≤ U (x, t) := by
  have horder := Wiener.Replacement.full_energy_homogeneous_le_forced hp hbt hv hu heV heU hf hl hi
  filter_upwards [hU] with t ht
  filter_upwards [ht, horder (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hy
  exact hy.trans_eq hx.symm

end Wiener.Replacement
