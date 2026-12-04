/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- The energy identity uses the continuous path, while the physical pairing is
controlled by the product Hölder estimate. -/
module

public import PParabolic.FunctionSpaces.TimeDependent.GelfandEnergyPath
public import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
public import PParabolic.Equation.Evolution.ReactionSuperposition
public import PParabolic.Equation.Operator.FluxLpContinuity
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution


/-! Physical linearized energy before nonlinear flux identification. The
limiting equation and energy calculation are calculus results for given raw
limit data, not an evolution existence statement. The independent physical flux
is not identified with the nonlinear p-flux. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff
namespace Wiener.Evolution

variable {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
  {ho : IsOpen D} {hb : Bornology.IsBounded D} {b T M : ℝ}
  {g : PParabolic.Space n → PParabolic.FunctionSpaces.Evolution.Time b T → ℝ → ℝ}

/-- The original distributional derivative and raw Bochner profiles produce
integrable dual energy and the identity at every ordered pair of closed times.
The H essential bound is derived from the given continuous path.
-/
theorem _root_.PParabolic.Existence.Internal.Evolution.raw_energy_identity_of_distributional_derivative
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    {u : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hshared : (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      u.interior)
    (hderiv : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u d) :
    Integrable (fun t => d t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      (1/2 : ℝ) * ‖u t‖^2 - (1/2 : ℝ) * ‖u s‖^2 =
        ∫ τ, d τ (z τ) ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  have hH : MemLp (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) ∞
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    exact (memLp_congr_ae hshared).mpr (u.memLp_interior ∞)
  have hweak : ∀ (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) (φ : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo b T →
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t))
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
        -(∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, d t v * φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    intro v φ hφ hc hs
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (u.interior t)
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) * deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
        apply integral_congr_ae
        filter_upwards [hshared] with t ht
        rw [ht]
      _ = _ := hderiv v φ hφ hc hs
  obtain ⟨v, ⟨hAE, hpair, _, henergy⟩, _⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.existsUnique_gelfand_energy_path hp hbt hz hd hH hweak
  have hv : v = u := PParabolic.FunctionSpaces.Internal.Evolution.closedTime_path_eq_of_ae_eq hbt v u (hAE.symm.trans hshared)
  subst v
  exact ⟨hpair, henergy⟩

/-- For given raw linear limit data, product Holder integrability and the
all-V equation give the physical linear energy at every ordered closed pair.
Neither nonlinear flux identification nor an energy premise is required.
-/
theorem _root_.PParabolic.Existence.Internal.Evolution.linearized_energy_identity
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (hbt : b < T)
    (hg : PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction D b T M g)
    {U : PParabolic.FunctionSpaces.Evolution.HPath D b T} {z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb}
    {d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb}
    (hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hshared : (fun t => PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      U.interior)
    (hderiv : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp U d)
    {u : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ} {G F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n}
    (hrep : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p ho hb U z u G)
    (hu : MemLp u 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hF : MemLp F p.dual.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T))
    (hlinear : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      d t v + (∫ x, inner ℝ (F (x,t)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, g x t (U.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp v) x
          ∂PParabolic.FunctionSpaces.spatialMeasure D) :
    Integrable (fun t => d t (z t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun y => inner ℝ (F y) (G y)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    Integrable (fun y => g y.1 y.2 (u y) * u y) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) ∧
    Integrable (fun t => ∫ x, inner ℝ (F (x,t)) (G (x,t)) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    Integrable (fun t => ∫ x, g x t (u (x,t)) * u (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
    ∀ s t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val →
      ‖U t‖^2 / 2 +
        (∫ τ, ∫ x, inner ℝ (F (x,τ)) (G (x,τ))
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t) =
      ‖U s‖^2 / 2 +
        ∫ τ, ∫ x, g x τ (u (x,τ)) * u (x,τ)
          ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hflux : Integrable (fun y => inner ℝ (F y) (G y))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := PParabolic.Analysis.Internal.integrable_dual_inner p hF hG
  have hreact : Integrable (fun y => g y.1 y.2 (u y) * u y)
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := ((PParabolic.Equation.Evolution.IsBoundedNonincreasingReaction.Internal.comp_memLp (hg := hg) hb hrep.1 2)).integrable_mul hu
  have hftime := hflux.integral_prod_right
  have hrtime := hreact.integral_prod_right
  have hsp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      d t (z t) + (∫ x, inner ℝ (F (x,t)) (G (x,t)) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, g x t (u (x,t)) * u (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [hshared, hlinear, hrep.2.2] with t hJ he hs
    have hgradEq :
        (∫ x, inner ℝ (F (x,t)) ((z t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          ∫ x, inner ℝ (F (x,t)) (G (x,t)) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_congr_ae
      filter_upwards [hs.2] with x hx
      rw [hx]
    have hreactEq :
        (∫ x, g x t (U.interior t x) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t)) x
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x, g x t (u (x,t)) * u (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      rw [hJ]
      apply integral_congr_ae
      filter_upwards [hs.1] with x hx
      rw [hx]
    rw [← hgradEq, ← hreactEq]
    exact he (z t)
  obtain ⟨hpair, henergy⟩ :=
    PParabolic.Existence.Internal.Evolution.raw_energy_identity_of_distributional_derivative hp hbt hz hd hshared hderiv
  refine ⟨hpair, hflux, hreact, hftime, hrtime, ?_⟩
  intro s t hst
  have hdensity : (fun τ => d τ (z τ)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      (fun τ => (∫ x, g x τ (u (x,τ)) * u (x,τ) ∂PParabolic.FunctionSpaces.spatialMeasure D) -
        ∫ x, inner ℝ (F (x,τ)) (G (x,τ)) ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hsp] with τ hτ
    linarith only [hτ]
  have hi := integral_congr_ae (μ := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t)
    (hdensity.filter_mono (ae_mono (Measure.restrict_le_self)))
  have hrSlice := hrtime.mono_measure
    (show PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T from Measure.restrict_le_self)
  have hfSlice := hftime.mono_measure
    (show PParabolic.FunctionSpaces.Evolution.timeSliceMeasure s t ≤ PParabolic.FunctionSpaces.Evolution.timeMeasure b T from Measure.restrict_le_self)
  rw [integral_sub hrSlice hfSlice] at hi
  have he := henergy s t hst
  linarith only [hi, he]

end Wiener.Evolution
end
