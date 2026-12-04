/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Entropy.Estimate.UnitMass
public import PParabolic.Regularity.Entropy.Estimate.LocalAE
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Singular
end Wiener.LocalEnergy.Upper.Singular


/-! Raw spacetime mass obtained from the actual source entropy trace. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Upper.Singular

/-- Finiteness of the physical bounded ball cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.ball_cylinder_finite (n : ℕ) (r a b : ℝ) :
    IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) r) a b) := by
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) r)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall r).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  dsimp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
  infer_instance

/-- The essential initial trace determines a nonnegative initial mass. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.initial_mass_nonneg {n : ℕ} {p : PParabolic.Exponent}
    {u : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} {M : ℝ}
    {u0 : PParabolic.Space n → ℝ}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall 1) 0 1 u g)
    (hb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1, |u y| ≤ M)
    (hn : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1, 0 ≤ u y)
    (hi : Integrable u0 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 1)))
    (ht : Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 1
      (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 1))) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1) (𝓝 0)) :
    0 ≤ ∫ x in PParabolic.euclideanBall 1, u0 x := by
  have h0 := (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.actual_entropy_initial_trace
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) 1) h.toHasLocalEnergy hb hn hi ht
    (e := 0) le_rfl (q := fun _ => 0) aestronglyMeasurable_const
    (ae_of_all _ (fun _ => ⟨le_rfl, zero_le_one⟩))).1
  exact integral_nonneg_of_ae h0

/-- The source entropy trace estimate, with its shared time window, gives a
raw product-mass bound.
No continuity or trace path is assumed for the raw representative. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.exists_raw_unit_mass_constant (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ)
      (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M : ℝ) (u0 : PParabolic.Space n → ℝ),
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall 1) 0 1 u g → 0 ≤ M →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1, |u y| ≤ M) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1, 0 ≤ u y) →
      Integrable u0 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 1)) →
      Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 1
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall 1))) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1) (𝓝 0) →
      (∫ y, u y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (3/4)) 0 1) ≤
        C*(1+∫ x in PParabolic.euclideanBall 1, u0 x) := by
  obtain ⟨C,hC,hunit⟩ := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.singular_mass_unit n hn p hp hp2
  refine ⟨C,hC,?_⟩
  intro u g M u0 h hM hb hnn hi ht
  obtain ⟨P,hshare,hmass⟩ := hunit u g M u0 h hM hb hnn hi ht
  have hs : PParabolic.euclideanBall (n := n) (3/4) ⊆ PParabolic.euclideanBall 1 := by
    intro x hx
    exact lt_trans (show PParabolic.spatialLength x < (3/4:ℝ) from hx) (by norm_num)
  have hmu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hs (Subset.refl (Ioo (0:ℝ) 1))
  let := PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.ball_cylinder_finite n (3/4) 0 1
  have hui : Integrable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (3/4)) 0 1) :=
    (MemLp.of_bound (h.value_aestronglyMeasurable.mono_measure hmu) M
      (ae_mono hmu hb) : MemLp u 1 _).integrable le_rfl
  have htime : ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1),
      (∫ x in PParabolic.euclideanBall (3/4), u (x,t)) ≤ C*(1+∫ x in PParabolic.euclideanBall 1, u0 x) := by
    apply PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.ae_on_unit_of_time_windows
    intro w
    filter_upwards [hshare w] with t ht
    exact (integral_congr_ae ht.symm).le.trans
      (hmass ⟨t.val,w.property.1.trans t.property.1,t.property.2.trans w.property.2.2⟩)
  change Integrable u ((PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (3/4))).prod
    (volume.restrict (Ioo (0:ℝ) 1))) at hui
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, integral_prod_symm _ hui]
  have htint := integral_mono_ae hui.integral_prod_right
    (integrable_const (C*(1+∫ x in PParabolic.euclideanBall 1, u0 x))) htime
  simpa only [integral_const, Measure.real, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, smul_eq_mul,
    one_mul] using htint

end Wiener.LocalEnergy.Upper.Singular
