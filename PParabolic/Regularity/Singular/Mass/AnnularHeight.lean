/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Singular.Mass.Terminal
public import PParabolic.Regularity.Singular.Mass.Geometry
public import PParabolic.Regularity.Singular.Mass.LocalCover
public import PParabolic.Existence.Reaction.HorizonRestriction
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular


/-! Actual annular height from original initial support and the energy terminal theorem. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Singular
open Evolution

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_annular_height_constant
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (R : ℝ) (_hR : 0 < R) (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
      (T : ℝ) (hT : 0 < T) (a : ℝ)
      (u0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall (6*R))) (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (6*R)) 0 T),
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), 0 ≤ u0 x ∧ u0 x ≤ a) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)), x ∉ PParabolic.euclideanBall R → u0 x = 0) →
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (6*R))
        (PParabolic.Analysis.isBounded_euclideanBall (6*R)) hp hT u0 (fun _ _ _ => 0) u →
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
      ∀ᵐ x ∂volume.restrict {x | 3*R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 9*R/2},
        u t x ≤ C*(t.val/(R/2)^p.val)^(1/(2-p.val)) := by
  obtain ⟨C,hC,hsmooth⟩ := PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_mass_terminal_smoothing_constant n hn p hpLow hpHigh
    (1/2) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro R hR hp T hT a u0 u hb hs hu t ht
  apply PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_ae_of_physical_ball_neighborhoods _
    (r := (1/2)*(R/2)) (by positivity)
  intro x0 hx0
  have hgeo := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_annular_ball_geometry hR hx0
  have hlim : 0+t.val ≤ T := by simpa only [zero_add] using t.property.2
  have hpos : 0 < 0+t.val := by simpa only [zero_add] using ht
  have hshort := hu.restrictHorizon hpos hlim
  have hsm := hsmooth (PParabolic.euclideanBall (6*R)) (PParabolic.Analysis.isOpen_euclideanBall (6*R))
    (PParabolic.Analysis.isBounded_euclideanBall (6*R)) hp x0 0 (R/2) t.val a u0
    (u.restrictHorizon hlim) (by positivity) ht
    (fun _ hx => (hgeo hx).1) hb hshort
  have heval : (u.restrictHorizon hlim) (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right 0 ht)) = u t := by
    apply congrArg u
    apply Subtype.ext
    exact zero_add t.val
  rw [heval] at hsm
  have hm := PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_annular_ball_initial_mass_zero hR u0 hs hx0
  have hq : p.val / PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val ≠ 0 :=
    (div_pos p.pos (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos hpLow)).ne'
  rw [hm,Real.zero_rpow hq,mul_zero,zero_add] at hsm
  exact hsm

/-- The bound holds for a genuine joint representative throughout each actual
initial time slice. The upper height uses the terminal time of that slice. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.mass_joint_annular_height
    {n : ℕ} (p : PParabolic.Exponent) (hpHigh : p.val < 2) {R T C : ℝ}
    (hR : 0 < R) (hC : 0 ≤ C) (hT : 0 < T)
    {u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (6*R)) 0 T}
    {U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T → ℝ}
    (hU : AEStronglyMeasurable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (6*R)) 0 T))
    (hshare : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure 0 T,
      (fun x => U (x,τ)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R))] u.interior τ)
    (hbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T, 0 < t.val →
      ∀ᵐ x ∂volume.restrict {x | 3*R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 9*R/2},
        u t x ≤ C*(t.val/(R/2)^p.val)^(1/(2-p.val)))
    (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 T) :
    ∀ᵐ y ∂PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure (PParabolic.euclideanBall (6*R)) (PParabolic.FunctionSpaces.Evolution.initialTime hT) t,
      y.1 ∈ {x | 3*R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 9*R/2} →
        U y ≤ C*(t.val/(R/2)^p.val)^(1/(2-p.val)) := by
  let A := {x : PParabolic.Space n | 3*R < PParabolic.spatialLength x ∧ PParabolic.spatialLength x < 9*R/2}
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hA : MeasurableSet A := by
    exact (measurableSet_lt measurable_const hlen.measurable).inter
      (measurableSet_lt hlen.measurable measurable_const)
  have hD : A ⊆ PParabolic.euclideanBall (6*R) := by
    intro x hx
    change PParabolic.spatialLength x < 6*R
    linarith only [hx.2,hR]
  let ν := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Evolution.initialTime hT) t
  let μ := PParabolic.Regularity.LocalEnergy.Caccioppoli.cylinderSliceMeasure (PParabolic.euclideanBall (n := n) (6*R)) (PParabolic.FunctionSpaces.Evolution.initialTime hT) t
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (6*R))) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (6*R)).measure_lt_top.ne
  let : IsFiniteMeasure ν := by dsimp [ν,PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  have htime : ∀ᵐ τ ∂ν, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
      x ∈ A → U (x,τ) ≤ C*(t.val/(R/2)^p.val)^(1/(2-p.val)) := by
    filter_upwards [hshare.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (PParabolic.FunctionSpaces.Internal.Evolution.measurableSet_timeSlice (PParabolic.FunctionSpaces.Evolution.initialTime hT) t)] with τ hτ hτt
    have hbτ := hbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed τ) τ.property.1
    have hbτ' : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
        x ∈ A → u.interior τ x ≤ C*(τ.val/(R/2)^p.val)^(1/(2-p.val)) := by
      apply (ae_restrict_iff' hA).mp
      simpa only [A,PParabolic.FunctionSpaces.spatialMeasure,Measure.restrict_restrict hA,inter_eq_left.mpr hD,
        PParabolic.FunctionSpaces.Evolution.HPath.interior,PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hbτ
    filter_upwards [hτ,hbτ'] with x hx hbx
    intro hxin
    rw [hx]
    exact (hbx hxin).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg τ.property.1.le (Real.rpow_nonneg (by positivity) _))
        (div_le_div_of_nonneg_right hτt.2 (Real.rpow_nonneg (by positivity) _))
        (one_div_nonneg.mpr (sub_pos.mpr hpHigh).le)) hC)
  let V := hU.mk U
  have hUV : U =ᵐ[μ] V :=
    hU.ae_eq_mk.filter_mono (ae_mono (PParabolic.Regularity.Internal.LocalEnergy.Caccioppoli.cylinderSliceMeasure_le _ _))
  have hUVtime : ∀ᵐ τ ∂ν, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
      U (x,τ) = V (x,τ) :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hUV)
  have htimeV : ∀ᵐ τ ∂ν, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (6*R)),
      x ∈ A → V (x,τ) ≤ C*(t.val/(R/2)^p.val)^(1/(2-p.val)) := by
    filter_upwards [htime,hUVtime] with τ htτ heτ
    filter_upwards [htτ,heτ] with x hx hex
    rwa [← hex]
  have hmeas : MeasurableSet {y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time 0 T |
      y.1 ∈ A → V y ≤ C*(t.val/(R/2)^p.val)^(1/(2-p.val))} := by
    simp only [imp_iff_not_or]
    exact
      (hA.preimage measurable_fst).compl.union
      (measurableSet_le hU.stronglyMeasurable_mk.measurable measurable_const)
  have hV : ∀ᵐ y ∂μ,
      y.1 ∈ A → V y ≤ C*(t.val/(R/2)^p.val)^(1/(2-p.val)) :=
    (Measure.ae_prod_iff_ae_ae hmeas).mpr ((Measure.ae_ae_comm hmeas).mpr htimeV)
  filter_upwards [hV,hUV] with y hy he
  rwa [he]

end Wiener.LocalEnergy.Singular
