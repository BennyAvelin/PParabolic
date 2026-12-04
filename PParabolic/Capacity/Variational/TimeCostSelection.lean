/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.GelfandTriple.DirichletTimeReflection
public import PParabolic.GeneralReference.ReferenceDomain

/-! Select a smoothing width with a finite time cost bound. -/

public section
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.GeneralReference

set_option linter.style.haveILetI false in

/-- For the fixed smoothing sequence and dual density, construct the actual finite-time
Bochner `Lp` restrictions of the smooth profiles and their dual derivatives. Transfer
both supplied graph limits to those restrictions, and select one width whose combined
norm-power cost is below three halves of the original input energy.
-/
theorem exists_time_width_with_cost_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    {b T : ℝ} (hbt : b < T)
    (u : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hEpos : 0 < ‖u‖ ^ p.val + ‖L‖ ^ p.dual.val)
    (d : Lp (StrongDual ℝ (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hdL : (letI : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm;
      ((NormedSpace.inclusionInDoubleDual ℝ
        (PParabolic.FunctionSpaces.DirichletSpace hn p
          D.geometry.1 D.geometry.2.2.1)).flip.lpPairing
            (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
            p.dual.q p.q d = L)))
    (hdnorm : ‖d‖ = ‖L‖)
    (f : ℕ → ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (hf : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (f j))
    (hvalueLimit : Tendsto (fun j => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val - u t)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0))
    (hdualLimit : Tendsto (fun j => eLpNorm
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
        PParabolic.FunctionSpaces.DirichletSpace.valueToDual
          ((PParabolic.isEnergyExponent_iff n p).2
            (PParabolic.old_energy_exponent_bridge hn hp2))
          (deriv (f j) t.val) - d t)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0)) :
    let X := PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1
    let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
    let J := PParabolic.FunctionSpaces.DirichletSpace.valueToDual
      ((PParabolic.isEnergyExponent_iff n p).2
        (PParabolic.old_energy_exponent_bridge hn hp2))
    let F : ℕ → Lp X p.q ν := fun j =>
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
        (hf j).continuous p.q).toLp
          (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val)
    let G : ℕ → Lp (StrongDual ℝ X) p.dual.q ν := fun j =>
      (PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
        (J.continuous.comp ((hf j).continuous_deriv (by simp))) p.dual.q).toLp
          (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
            J (deriv (f j) t.val))
    (let _ : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm;
      ((NormedSpace.inclusionInDoubleDual ℝ X).flip.lpPairing ν p.dual.q p.q d = L) ∧
        ‖d‖ = ‖L‖) ∧ Tendsto F atTop (𝓝 u) ∧ Tendsto G atTop (𝓝 d) ∧
      ∀ ε₀ : ℝ, 0 < ε₀ → ∃ j : ℕ,
        (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j).val < ε₀ ∧
        (‖F j‖ ^ p.val + ‖G j‖ ^ p.dual.val <
          3 * (‖u‖ ^ p.val + ‖L‖ ^ p.dual.val) / 2) := by
  let X := PParabolic.FunctionSpaces.DirichletSpace hn p
    D.geometry.1 D.geometry.2.2.1
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  letI : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  letI : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  let J : X →L[ℝ] StrongDual ℝ X :=
    PParabolic.FunctionSpaces.DirichletSpace.valueToDual
      ((PParabolic.isEnergyExponent_iff n p).2
        (PParabolic.old_energy_exponent_bridge hn hp2))
  let Fmem : ∀ j, MemLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val)
      p.q ν := fun j =>
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
      (hf j).continuous p.q
  let Gmem : ∀ j, MemLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => J (deriv (f j) t.val))
      p.dual.q ν := fun j =>
    PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction
      (J.continuous.comp ((hf j).continuous_deriv (by simp))) p.dual.q
  let F : ℕ → Lp X p.q ν := fun j => (Fmem j).toLp
    (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => f j t.val)
  let G : ℕ → Lp (StrongDual ℝ X) p.dual.q ν := fun j => (Gmem j).toLp
    (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => J (deriv (f j) t.val))
  have hFconv' : Tendsto F atTop
      (𝓝 ((Lp.memLp u).toLp (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => u t))) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) => f j t.val)
      Fmem (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => u t)
      (Lp.memLp u)).2 hvalueLimit
    simpa only [F] using h
  have hu : (Lp.memLp u).toLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => u t) = u :=
    Lp.toLp_coeFn u (Lp.memLp u)
  have hFconv : Tendsto F atTop (𝓝 u) := by simpa only [hu] using hFconv'
  have hGconv' : Tendsto G atTop
      (𝓝 ((Lp.memLp d).toLp
        (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t))) := by
    have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (fun (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.Time b T) =>
        J (deriv (f j) t.val))
      Gmem (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t)
      (Lp.memLp d)).2 hdualLimit
    simpa only [G] using h
  have hd : (Lp.memLp d).toLp
      (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => d t) = d :=
    Lp.toLp_coeFn d (Lp.memLp d)
  have hGconv : Tendsto G atTop (𝓝 d) := by simpa only [hd] using hGconv'
  have hFnorm : Tendsto (fun j => ‖F j‖) atTop (𝓝 ‖u‖) :=
    continuous_norm.tendsto u |>.comp hFconv
  have hGnorm : Tendsto (fun j => ‖G j‖) atTop (𝓝 ‖d‖) :=
    continuous_norm.tendsto d |>.comp hGconv
  have hFpow : Tendsto (fun j => ‖F j‖ ^ p.val) atTop (𝓝 (‖u‖ ^ p.val)) :=
    (Real.continuous_rpow_const p.pos.le).tendsto (‖u‖) |>.comp hFnorm
  have hGpow : Tendsto (fun j => ‖G j‖ ^ p.dual.val) atTop
      (𝓝 (‖L‖ ^ p.dual.val)) := by
    have hpow := (Real.continuous_rpow_const p.dual.pos.le).tendsto (‖d‖) |>.comp hGnorm
    have hpow' : Tendsto (fun j => ‖G j‖ ^ p.dual.val) atTop
        (𝓝 (‖d‖ ^ p.dual.val)) := by
      simpa only [Function.comp_def] using hpow
    simpa only [hdnorm] using hpow'
  let E : ℝ := ‖u‖ ^ p.val + ‖L‖ ^ p.dual.val
  have hcost : Tendsto (fun j => ‖F j‖ ^ p.val + ‖G j‖ ^ p.dual.val)
      atTop (𝓝 E) := by
    simpa only [E] using hFpow.add hGpow
  have hEbound : E < 3 * E / 2 := by
    have hEpos' : 0 < E := by simpa only [E] using hEpos
    nlinarith
  have hcostEventually : ∀ᶠ j : ℕ in atTop,
      ‖F j‖ ^ p.val + ‖G j‖ ^ p.dual.val < 3 * E / 2 :=
    hcost.eventually (isOpen_Iio.mem_nhds hEbound)
  have hwidth : Tendsto
      (fun j => (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j).val)
      atTop (𝓝 0) :=
    PParabolic.FunctionSpaces.Internal.Evolution.tendsto_gelfandSmoothingWidth hbt
  refine ⟨⟨hdL, hdnorm⟩, hFconv, hGconv, ?_⟩
  intro ε₀ hε₀
  have hwidthEventually : ∀ᶠ j : ℕ in atTop,
      (PParabolic.FunctionSpaces.Internal.Evolution.gelfandSmoothingWidth hbt j).val < ε₀ :=
    hwidth.eventually (isOpen_Iio.mem_nhds hε₀)
  obtain ⟨j, hj⟩ := hwidthEventually.and hcostEventually |>.exists
  refine ⟨j, hj.1, ?_⟩
  simpa only [E] using hj.2

end PParabolic.GeneralReference

end
