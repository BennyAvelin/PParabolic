/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Evolution.SpaceTimeDualOperators
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! The raw finite all-V equation determines the original dual Bochner class.
One pair of physical density maps is fixed before all finite and limit fields.
Weak flux and strong reaction convergence then give weak derivative convergence
against every continuous dual test, without time-dual compactness. -/

public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T : ℝ}

/-- A product AE fact holds on spatial sections on one full-measure time set. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.ae_spatial_sections_of_ae_spaceTime {P : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → Prop}
    (h : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, P y) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, P (x, t) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae h)

/-- Fixed physical maps turn any actual finite raw PDE and genuine density
convergence into equality and weak convergence in the original time-dual Lp.
The exceptional set precedes every mesh index and every original V test. -/
theorem _root_.PParabolic.Existence.Internal.Evolution.exists_spaceTimeDensityLimit_maps :
    ∃ (AF : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
        Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
      (AR : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →L[ℝ]
        Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
      ‖AF‖ ≤ 1 ∧ ‖AR‖ ≤ PParabolic.FunctionSpaces.DirichletSpace.reactionDualConstant hn p ho hb ∧
      ∀ (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
        (f : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
        (r : ℕ → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
        (ds : ℕ → PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
        (hf : ∀ j, MemLp (f j) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
        (hr : ∀ j, MemLp (r j) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
        (hd : ∀ j, MemLp (ds j) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
        (σ : ℕ → ℕ)
        (F : Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
        (R : Lp ℝ p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
          ds j t v + (∫ x, inner ℝ (f j (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
            ∫ x, r j (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) →
        (∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)),
          Tendsto (fun j => L ((hf (σ j)).toLp (f (σ j)))) atTop (𝓝 (L F))) →
        Tendsto (fun j => (hr (σ j)).toLp (r (σ j))) atTop (𝓝 R) →
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j,
          ds j t = PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR ((hf j).toLp (f j), (hr j).toLp (r j)) t) ∧
        (∀ j, (hd j).toLp (ds j) =
          PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR ((hf j).toLp (f j), (hr j).toLp (r j))) ∧
        (∀ L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)),
          Tendsto (fun j => L ((hd (σ j)).toLp (ds (σ j)))) atTop
            (𝓝 (L (PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR (F, R))))) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
          Integrable (fun x => inner ℝ (F (x, t)) (v.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
          Integrable (fun x => R (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x)) (PParabolic.FunctionSpaces.spatialMeasure D) ∧
          PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR (F, R) t v +
            (∫ x, inner ℝ (F (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
              ∫ x, R (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
  obtain ⟨AF, AR, hAF, hAR, hmaps⟩ := PParabolic.Equation.Internal.Evolution.exists_spaceTimeDensityToDual
    (hn := hn) (p := p) (ho := ho) (hb := hb) (b := b) (T := T)
  refine ⟨AF, AR, hAF, hAR, ?_⟩
  intro hp f r ds hf hr hd σ F R heq hF hR
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j,
      ((hf j).toLp (f j) : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n) ∘ (fun x => (x, t))
          =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => f j (x, t)) ∧
      ((hr j).toLp (r j) : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) ∘ (fun x => (x, t))
          =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => r j (x, t)) := by
    apply ae_all_iff.mpr
    intro j
    exact (PParabolic.Existence.Internal.Evolution.ae_spatial_sections_of_ae_spaceTime (hf j).coeFn_toLp).and
      (PParabolic.Existence.Internal.Evolution.ae_spatial_sections_of_ae_spaceTime (hr j).coeFn_toLp)
  have hfinite := ae_all_iff.mpr (fun j => (hmaps ((hf j).toLp (f j))
    ((hr j).toLp (r j))).2)
  have hae : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ j,
      ds j t = PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR ((hf j).toLp (f j), (hr j).toLp (r j)) t := by
    filter_upwards [hsections, hfinite, heq] with t hs hm he
    intro j
    apply ContinuousLinearMap.ext
    intro v
    have hflux : (∫ x, inner ℝ ((hf j).toLp (f j) (x, t)) (v.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure D) = ∫ x, inner ℝ (f j (x, t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [(hs j).1] with x hx
      rw [Function.comp_apply] at hx
      rw [hx]
    have hreact : (∫ x, (hr j).toLp (r j) (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, r j (x, t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [(hs j).2] with x hx
      rw [Function.comp_apply] at hx
      rw [hx]
    have hlinear := ((hm j v).2.2.2.2.2 hp).2.2
    rw [hflux, hreact] at hlinear
    exact add_right_cancel ((he j v).trans hlinear.symm)
  have hclass (j : ℕ) : (hd j).toLp (ds j) =
      PParabolic.Equation.Internal.Evolution.dualDensityDifference AF AR ((hf j).toLp (f j), (hr j).toLp (r j)) := by
    apply Lp.ext
    exact (hd j).coeFn_toLp.trans (hae.mono fun t ht => ht j)
  refine ⟨hae, hclass, ?_, ?_⟩
  · intro L
    simp only [hclass]
    exact PParabolic.Equation.Internal.Evolution.tendsto_weak_dualDensityDifference AF AR hF
      (fun K => (K.continuous.tendsto R).comp hR) L
  · filter_upwards [(hmaps F R).2] with t ht
    intro v
    exact ⟨(ht v).1, ((ht v).2.2.2.2.2 hp).1, ((ht v).2.2.2.2.2 hp).2.2⟩

end Wiener.Evolution
end
