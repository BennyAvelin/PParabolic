/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.WeightedMoment
public import PParabolic.Regularity.Degenerate.ReplacementFlux.TimeExponents
public import PParabolic.Regularity.Degenerate.ReplacementFlux.AEMassSmoothing
public import PParabolic.Regularity.Degenerate.ReplacementFlux.EssSupMass
public import PParabolic.Equation.Weak.Trace.LocalPath
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.Necessity
open Evolution

/-- The actual homogeneous raw data give the quantitative J1 bound, including
product integrability. The mass-smoothing estimate is proved internally. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_homogeneous_J1_constant (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (R b T S : ℝ), 0 < R → b < T → 0 < S →
      ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (4*R)) b T V G →
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall (4*R)) b T V G → ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) b T, 0 ≤ V y ∧ V y ≤ M) →
      essSup (fun t : ℝ => ∫ x in PParabolic.euclideanBall (4*R), V (x,t)) (volume.restrict (Ioo b T)) ≤ S →
      (T-b)*S^(p.val-2) ≤ c*R^((n:ℝ)*(p.val-2)+p.val) →
      Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => (y.2.val-b)^(-(1:ℝ)/2)*(V (y.1,y.2.val))^(p.val/2))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (2*R)) b T) ∧
      (∫ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, (y.2.val-b)^(-(1:ℝ)/2)*(V (y.1,y.2.val))^(p.val/2)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (2*R)) b T) ≤
        C*S^(1+p.val*(p.val-2)/(2*((n:ℝ)*(p.val-2)+p.val)))*(T-b)^(p.val/(2*((n:ℝ)*(p.val-2)+p.val))) := by
  obtain ⟨c,Cm,hc,hCm,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_ae_interior_mass_smoothing_constant n hn p hp
  let L := (n:ℝ)*(p.val-2)+p.val
  have hL : 0 < L := add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg n) (by linarith)) p.pos
  let e := p.val/(2*L)
  have he : 0 < e := div_pos p.pos (mul_pos (by norm_num) hL)
  let C := Cm^(p.val/2-1)/e
  have hC : 0 < C := div_pos (Real.rpow_pos_of_pos hCm _) he
  refine ⟨c,C,hc,hC,?_⟩
  intro R b T S hR hbt hS V G hraw hweak M hr hmass hsmall
  let D := PParabolic.euclideanBall (n := n) (4*R)
  let B := PParabolic.euclideanBall (n := n) (2*R)
  have hBD : B ⊆ D := by
    intro x hx
    change PParabolic.spatialLength x < 4*R
    change PParabolic.spatialLength x < 2*R at hx
    linarith
  have hB3 : B ⊆ PParabolic.euclideanBall (n := n) (3*R) := by
    intro x hx
    change PParabolic.spatialLength x < 3*R
    change PParabolic.spatialLength x < 2*R at hx
    linarith
  have hm := (PParabolic.Regularity.Internal.Necessity.ae_raw_mass_of_essSup_bound p (PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)) hbt V G hraw M S hr hmass).2
  have hsmooth := H R b T S hR hbt hS V G hraw hweak M hr hm hsmall
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)).measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  have hv := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.memLp_on_spaceTime hraw.value_memLp
  have hi : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => V (y.1,y.2.val)) (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := hv.integrable (show 1 ≤ p.q from Fact.out)
  have hvr : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ V (y.1,y.2.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr (hr.mono fun _ h => h.1)
  have hle : (PParabolic.FunctionSpaces.spatialMeasure B).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T :=
    Measure.prod_mono (Measure.restrict_mono hBD le_rfl) le_rfl
  have hib := hi.mono_measure hle
  have hnb := ae_mono hle hvr
  have hns := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hvr
  have hmT : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (∫ x, V (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure B) ≤ S := by
    have hmt : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (∫ x, V (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ S := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hm
    filter_upwards [hi.prod_left_ae,hns,hmt] with t hit hnt hmt
    exact (setIntegral_mono_set hit hnt (Filter.Eventually.of_forall hBD)).trans hmt
  have hsbRaw := ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hB3 (Subset.refl _)) hsmooth
  have hsb : ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure B).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      V (y.1,y.2.val) ≤ Cm*(y.2.val-b)^(-(n:ℝ)/L)*S^(p.val/L) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hsbRaw
  have etime : 1+(-(1:ℝ)/2)-((n:ℝ)/L)*(p.val/2-1) = e := by
    have ee := (PParabolic.Regularity.Internal.Necessity.homogeneous_moment_time_exponents n p hp).2.2.2.1
    dsimp only [e]
    calc
      _ = 1/2-(n:ℝ)*(p.val-2)/(2*L) := by ring_nf
      _ = _ := ee
  have Hm := PParabolic.Regularity.Internal.Necessity.weighted_product_moment_bound (PParabolic.FunctionSpaces.spatialMeasure B) hbt (fun y => V (y.1,y.2.val))
    hib.aestronglyMeasurable hib.prod_left_ae Cm S (-(1:ℝ)/2) ((n:ℝ)/L) (p.val/L) (p.val/2)
    hCm.le hS (by linarith) hnb (by simpa only [neg_div] using hsb) hmT (by rw [etime]; exact he)
  refine ⟨Hm.1,Hm.2.trans_eq ?_⟩
  have eS : 1+(p.val/L)*(p.val/2-1) = 1+p.val*(p.val-2)/(2*L) := by ring_nf
  rw [eS,etime]
  change (Cm^(p.val/2-1)*S^(1+p.val*(p.val-2)/(2*L)))*((T-b)^e/e) =
    C*S^(1+p.val*(p.val-2)/(2*L))*(T-b)^e
  dsimp only [C]
  ring
end Wiener.Necessity
