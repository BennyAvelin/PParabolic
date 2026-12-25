/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.RemovalBallSignClosedTimePrimitives
public import PParabolic.Capacity.CompactCapacityHeightConsistency
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
open scoped ENNReal
open scoped Topology

/-- A continuous slice mass bounded almost everywhere on an open time interval
obeys the same bound at both endpoints and every interior time. -/
private theorem continuous_slice_bound_every_closed_time
    (b T M : ℝ) (hbt : b < T) (F : ℝ → ℝ) (hF : Continuous F)
    (hbound : ∀ᵐ t ∂volume.restrict (Ioo b T), F t ≤ M) :
    ∀ t ∈ Icc b T, F t ≤ M := by
  have hz : (fun t => max (F t - M) 0) =ᵐ[volume.restrict (Ioo b T)] fun _ => 0 := by
    filter_upwards [hbound] with t ht
    exact max_eq_right (sub_nonpos.mpr ht)
  have hc : ContinuousOn (fun t => max (F t - M) 0) (Ioo b T) :=
    continuous_max.comp_continuousOn ((hF.continuousOn.sub continuousOn_const).prodMk continuousOn_const)
  have hp := Measure.eqOn_open_of_ae_eq hz isOpen_Ioo hc continuousOn_const
  have hinside : Ioo b T ⊆ {t : ℝ | F t ≤ M} := by
    intro t ht
    have hzero : max (F t-M) 0 = 0 := hp ht
    have h := le_max_left (F t-M) 0
    rw [hzero] at h
    exact sub_nonpos.mp h
  have hclosed : IsClosed {t : ℝ | F t ≤ M} := isClosed_le hF continuous_const
  have hclosure := closure_minimal hinside hclosed
  rw [closure_Ioo hbt.ne] at hclosure
  exact hclosure
/-- The spatial integral of an L²-continuous trace path is continuous when
the spatial reference has finite measure. -/
private theorem finite_ball_hpath_integral_continuous {n : ℕ}
    (R b T : ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T) :
    Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T =>
      ∫ x, (P t : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
  let hOne : MemLp (fun _ : PParabolic.Space n => (1 : ℝ)) 2 μ := memLp_const 1
  let one : Lp ℝ 2 μ := hOne.toLp (fun _ => 1)
  let I : Lp ℝ 2 μ →L[ℝ] ℝ :=
    ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2).flip one
  have hI (v : Lp ℝ 2 μ) : I v = ∫ x, v x ∂μ := by
    change ((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ 2 2 v) one = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [hOne.coeFn_toLp] with x hx
    change v x * one x = v x
    rw [show one x = 1 from hx,mul_one]
  have hc : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => I (P t)) :=
    I.continuous.comp P.continuous
  apply hc.congr
  intro t
  exact hI (P t)
/-- An almost-everywhere source bound on a finite-ball L² trace path
extends to the actual path integral at every closed time. -/
private theorem finite_ball_hpath_integral_bound_every_time {n : ℕ}
    (R b T M : ℝ) (hbt : b < T) (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hbound : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (∫ x, (P (Set.projIcc b T hbt.le t) : PParabolic.Space n → ℝ) x
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) ≤ M) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (∫ x, (P t : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) ≤ M := by
  let F : ℝ → ℝ := fun t => ∫ x, (P (Set.projIcc b T hbt.le t) : PParabolic.Space n → ℝ) x
    ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)
  have hF : Continuous F :=
    (finite_ball_hpath_integral_continuous R b T P).comp (continuous_projIcc (h := hbt.le))
  have hAll := continuous_slice_bound_every_closed_time b T M hbt F hF hbound
  intro t
  have ht := hAll t.val t.property
  dsimp only [F] at ht
  simpa only [Set.projIcc_of_mem hbt.le t.property,Subtype.coe_eta] using ht
/-- A nonnegative extended slice bound for an integrable representative
extends, through its actual L² trace path, to every closed time. -/
private theorem finite_ball_trace_all_time_mass_bound {n : ℕ}
    (R b T M : ℝ) (hbt : b < T) (hM : 0 ≤ M)
    (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T) (w : PParabolic.Space n × ℝ → ℝ)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P.interior t : PParabolic.Space n → ℝ))
    (hint : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, Integrable (fun x => w (x,t.val)) (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)))
    (hmass : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (∫⁻ x, ENNReal.ofReal (w (x,t.val)) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) ≤ ENNReal.ofReal M) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (∫ x, (P t : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) ≤ M := by
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (∫ x, (P (Set.projIcc b T hbt.le t.val) : PParabolic.Space n → ℝ) x
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) ≤ M := by
    filter_upwards [hrep,hint,hmass] with t ht hi hm
    have hip := hi.pos_part
    have hn : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ max (w (x,t.val)) 0 :=
      ae_of_all _ (fun x => le_max_right _ _)
    have hlin := ofReal_integral_eq_lintegral_ofReal hip hn
    have heq : (∫⁻ x, ENNReal.ofReal (max (w (x,t.val)) 0)
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
        ∫⁻ x, ENNReal.ofReal (w (x,t.val)) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) := by
      apply lintegral_congr_ae
      filter_upwards with x
      simp [ENNReal.ofReal_max]
    rw [← heq,← hlin] at hm
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
    rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),ENNReal.toReal_ofReal hM] at hreal
    have hle : (∫ x, w (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) ≤
        ∫ x, max (w (x,t.val)) 0 ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) :=
      integral_mono_ae hi hip (ae_of_all _ (fun x => le_max_left _ _))
    have hpath : (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (P (Set.projIcc b T hbt.le t.val) : PParabolic.Space n → ℝ) := by
      simpa only [Set.projIcc_of_mem hbt.le ⟨t.property.1.le,t.property.2.le⟩, PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.toClosed] using ht
    exact (integral_congr_ae hpath).symm.le.trans (hle.trans hreal)
  have hreal := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := b) (T := T)
    (P := fun t => (∫ x, (P (Set.projIcc b T hbt.le t) : PParabolic.Space n → ℝ) x
      ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) ≤ M)).mp htime
  exact finite_ball_hpath_integral_bound_every_time R b T M hbt P hreal
/-- Spatial zero extension preserves the actual trace integral on every
closed-time slice when the inner open domain lies in the outer domain. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.hpath_zero_extension_preserves_trace_integral {n : ℕ}
    (U D : Set (PParabolic.Space n)) (hU : IsOpen U) (hUD : U ⊆ D)
    (b T : ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath U b T) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
    (∫ x, ((P.spatialZeroExtension hU hUD) t : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      ∫ x, (P t : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure U := by
  change (∫ x, (PParabolic.Obstacle.Internal.Evolution.valueZeroExtension hU hUD (P t) : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) = _
  calc
    _ = ∫ x, U.indicator (P t : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D :=
      integral_congr_ae (PParabolic.Obstacle.Internal.Evolution.valueZeroExtension_ae hU hUD (P t))
    _ = ∫ x in U, (P t : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D := integral_indicator hU.measurableSet
    _ = ∫ x, (P t : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure U := by
      rw [PParabolic.FunctionSpaces.spatialMeasure,Measure.restrict_restrict_of_subset hUD]

theorem _root_.PParabolic.Boundary.Internal.Necessity.removal_ball_capacity_mass_every_trace_time {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R b T a tstar : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 < a)
    (ψ φ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hφ : Continuous φ)
    (hcψ : HasCompactSupport ψ) (hcφ : HasCompactSupport φ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hsφ : tsupport φ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hψa : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (hφa : ∀ y, 0 ≤ φ y ∧ φ y ≤ a)
    (hend : ∀ y, tstar < y.2 → φ y = 0) (j : ℕ) :
    let D := PParabolic.euclideanBall (n := n) R
    let Q := PParabolic.spaceTimeCylinder D b T
    let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
    ∃ hpE : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ (u z v : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U Z V : PParabolic.Space n × ℝ → ℝ)
      (GU GZ GV : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) u ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) φ) z ∧
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        hpE hbT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) (fun y => max (ψ y) (φ y))) v ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T U GU ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T Z GZ ∧ PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V GV ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => Z (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (z.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (v.interior t : PParabolic.Space n → ℝ)) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        tstar < t.val →
          ((j+1:ℕ):ℝ)*max (max (ψ (x,t.val)) (φ (x,t.val))-max (V (x,t.val)) 0) 0 ≤
          ((j+1:ℕ):ℝ)*max (ψ (x,t.val)-max (U (x,t.val)) 0) 0) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ V y-U y) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule Q, (∀ y, 0 ≤ η.val y) →
        (∀ y ∈ tsupport η.val, tstar < y.2) →
        (∫ y, -(V y-U y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val y +
          inner ℝ (PParabolic.Equation.pFlux p (GV y)-PParabolic.Equation.pFlux p (GU y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0) ∧
      (∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
        MemLp (fun x => V (x,t)) 2 (volume.restrict D) ∧
        MemLp (fun x => U (x,t)) 2 (volume.restrict D) ∧
        (∫ x in D, |V (x,t)|^2)+(∫ x in D, |U (x,t)|^2) ≤ C) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        (fun x => V (x,t)-U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.toFun ∧
        (fun x i => (GV (x,t)-GU (x,t)) i) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] w.toW1pFunction.grad) ∧
      (∀ k : ℝ, 0 < k →
        ∃ P : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ),
          (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy k ((PParabolic.spaceTimeCylinder D b T).indicator (fun y => V y-U y) (x,t.val))) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
            (fun t => P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, P t ≤ k*(∫ y, (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤
          ∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        (∫⁻ x in D, ENNReal.ofReal (V (x,t)-U (x,t))) ≤ cap) ∧
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 0 ≤ Z y ∧ Z y ≤ a) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ ((v t-u t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ∧
        ((v t-u t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ≤ a) ∧
      (Integrable (fun y => ((j+1:ℕ):ℝ)*max (φ y-Z y) 0) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (∫ x, ((v t-u t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
          ∫ y, (((j+1:ℕ):ℝ)*max (φ y-Z y) 0) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (Integrable (fun y => ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T)) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (∫ x, ((v t-u t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
          ∫ y, (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (∫ x, ((v t-u t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
          (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T).toReal) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (∫ x, ((v t-u t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ cap.toReal) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (∫ x, (((v-u).spatialZeroExtension (PParabolic.Analysis.isOpen_euclideanBall R) (subset_univ D)) t : PParabolic.Space n → ℝ) x
          ∂PParabolic.FunctionSpaces.spatialMeasure (univ : Set (PParabolic.Space n))) ≤
          ∫ y, (((j+1:ℕ):ℝ)*max (φ y-Z y) 0) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  obtain ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,hshare,hlate,hpositive,
    hunforced,hL2,htrace,hprim,hmass,hmasscap⟩ :=
      PParabolic.Boundary.Internal.Necessity.removal_ball_sign_test_closed_time_primitives hn p hp2 R b T a tstar hR hbT ha
        ψ φ hψ hφ hcψ hcφ hsψ hsφ hψa hφa hend j
  refine ⟨hpE,u,z,v,U,Z,V,GU,GZ,GV,hu,hz,hv,hEU,hEZ,hEV,hshare,hlate,hpositive,
    hunforced,hL2,htrace,hprim,hmass,hmasscap,?_⟩
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let : IsFiniteMeasure μ := by
    change IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo b T)))
    infer_instance
  let cap := PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
    ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
  let W : PParabolic.FunctionSpaces.Evolution.HPath D b T := v-u
  have hrepW : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)-U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (W.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hshare] with t ht
    change (fun x => V (x,t.val)-U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      ((v.interior t - u.interior t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ)
    exact (ht.2.2.sub ht.1).trans (Lp.coeFn_sub (v.interior t) (u.interior t)).symm
  obtain ⟨C,hL2'⟩ := hL2
  have hintW : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      Integrable (fun x => V (x,t.val)-U (x,t.val)) (PParabolic.FunctionSpaces.spatialMeasure D) := by
    have hh := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hL2'
    filter_upwards [hh] with t ht
    exact (ht.1.sub ht.2.1).integrable (by norm_num)
  obtain ⟨_μ,_hl,_hr,_hrep,_hsupp,_hmem,_hupper,_hsup,_heq,_hid,_hidreal,_hcapμ,_hSup,_hreal,_hrealSet,hfin,_hfinreal⟩ :=
    PParabolic.Capacity.Internal.Capacity.compactCapacity_height_source_consistency hn p (Or.inr hp2)
      ⟨R,b,T,a,tsupport φ,hR,hbT,ha,hcφ,hsφ⟩
  have hmassW : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (∫⁻ x, ENNReal.ofReal (V (x,t.val)-U (x,t.val)) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ ENNReal.ofReal cap.toReal := by
    have hh := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hmasscap
    filter_upwards [hh] with t ht
    rw [ENNReal.ofReal_toReal hfin.ne]
    exact ht
  have hsourceCap := PParabolic.Boundary.Internal.Necessity.removal_raw_penalty_source_capacity_bound hn p hp2 R b T a hR hbT ha
    φ hφ hcφ hsφ hφa j hpE z hz Z GZ hEZ (hshare.mono fun _ ht => ht.2.1)
  have hsourceFin : (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0)
      ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hsourceCap hfin)
  let M := (∫⁻ y, ENNReal.ofReal (((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0)
    ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T).toReal
  have hmassSource : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (∫⁻ x, ENNReal.ofReal (V (x,t.val)-U (x,t.val)) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ ENNReal.ofReal M := by
    have hh := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hmass
    filter_upwards [hh] with t ht
    rw [ENNReal.ofReal_toReal hsourceFin]
    exact ht
  let f : PParabolic.Space n × ℝ → ℝ := fun y => ((j+1:ℕ):ℝ)*max (φ y-max (Z y) 0) 0
  have hfmeas : AEStronglyMeasurable f μ := by
    dsimp only [f]
    exact (aemeasurable_const.mul ((hφ.aemeasurable.sub
      (hEZ.value_memLp.aestronglyMeasurable.aemeasurable.max aemeasurable_const)).max aemeasurable_const)).aestronglyMeasurable
  have hfbound (y : PParabolic.Space n × ℝ) : ‖f y‖ ≤ ((j+1:ℕ):ℝ)*a := by
    dsimp only [f]
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))]
    exact mul_le_mul_of_nonneg_left
      (max_le ((sub_le_self _ (le_max_right _ _)).trans (hφa y).2) ha.le) (Nat.cast_nonneg _)
  have hfmem : MemLp f (⊤ : ℝ≥0∞) μ := MemLp.of_bound hfmeas _ (ae_of_all _ hfbound)
  have hfint : Integrable f μ := hfmem.integrable le_top
  have hf0 : ∀ᵐ y ∂μ, 0 ≤ f y := ae_of_all _ (fun _ => mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
  have hMval : M = ∫ y, f y ∂μ := by
    dsimp [M]
    rw [← ofReal_integral_eq_lintegral_ofReal hfint hf0, ENNReal.toReal_ofReal (integral_nonneg_of_ae hf0)]
  have hSourceAll := Wiener.Necessity.finite_ball_trace_all_time_mass_bound R b T M hbT ENNReal.toReal_nonneg W
      (fun y => V y-U y) hrepW hintW hmassSource
  have hZbounds := PParabolic.Boundary.Internal.Necessity.removal_actual_raw_penalty_bounds hn p hp2 R b T a hR hbT ha.le
    φ hφ hcφ hsφ hφa (j+1) hpE z hz Z GZ hEZ (hshare.mono fun _ ht => ht.2.1)
  let χ : PParabolic.Space n × ℝ → ℝ := fun y => max (ψ y) (φ y)
  have hχ : Continuous χ := hψ.max hφ
  have hχa (y : PParabolic.Space n × ℝ) : 0 ≤ χ y ∧ χ y ≤ a :=
    ⟨(hψa y).1.trans (le_max_left _ _),max_le (hψa y).2 (hφa y).2⟩
  have horder := PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_evolution_le_add_of_obstacle_le_add hn p D
    (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hpE b T hbT (j+1)
    a a ha.le ha.le ψ χ hψ hχ hψa hχa 0 le_rfl
    (fun y => by simpa only [add_zero,χ] using le_max_left (ψ y) (φ y)) u v hu hv
  have hi : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x ∧ (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ a := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    rw [hx]
    exact ⟨le_rfl,ha.le⟩
  have hgbound := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T)
    (j+1) a ha.le χ hχ hχa
  have hVbound := hv.interval_invariant hpE hbT hgbound hi
    (Filter.Eventually.of_forall fun y => (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound (j+1) a ha.le χ hχa y.1 y.2 0).1)
    (Filter.Eventually.of_forall fun y => by
      unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
      rw [max_eq_left ha.le, max_eq_right (by linarith [(hχa (y.1,y.2.val)).2])]
      simp only [mul_zero,le_refl])
  have hUgbound := PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T)
    (j+1) a ha.le ψ hψ hψa
  have hUbound := hu.interval_invariant hpE hbT hUgbound hi
    (Filter.Eventually.of_forall fun y => (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_source_bound (j+1) a ha.le ψ hψa y.1 y.2 0).1)
    (Filter.Eventually.of_forall fun y => by
      unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
      rw [max_eq_left ha.le, max_eq_right (by linarith [(hψa (y.1,y.2.val)).2])]
      simp only [mul_zero,le_refl])
  have hAllOrder : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      0 ≤ ((v t-u t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ∧
      ((v t-u t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ≤ a := by
    intro t
    filter_upwards [horder t,hUbound t,hVbound t,Lp.coeFn_sub (v t) (u t)] with x hord hu' hv' heq
    change (v t-u t : PParabolic.FunctionSpaces.ValueLp D) x = v t x-u t x at heq
    rw [heq]
    simp only [add_zero] at hord
    constructor <;> linarith [hu'.1,hv'.2]
  have hfEq : f =ᵐ[μ] (fun y => ((j+1:ℕ):ℝ)*max (φ y-Z y) 0) := by
    filter_upwards [hZbounds] with y hy
    dsimp [f]
    rw [max_eq_left hy.1]
  have hfLiteral : Integrable (fun y => ((j+1:ℕ):ℝ)*max (φ y-Z y) 0) μ := hfint.congr hfEq
  have hIntEq := integral_congr_ae hfEq
  refine ⟨hZbounds,hAllOrder,hfLiteral,?_,hfint,?_,hSourceAll,?_,?_⟩
  · intro t
    rw [← hIntEq, ← hMval]
    exact hSourceAll t
  · intro t
    rw [← hMval]
    exact hSourceAll t
  · exact Wiener.Necessity.finite_ball_trace_all_time_mass_bound R b T cap.toReal hbT ENNReal.toReal_nonneg W
      (fun y => V y-U y) hrepW hintW hmassW
  · intro t
    rw [PParabolic.Boundary.Internal.Necessity.hpath_zero_extension_preserves_trace_integral D univ (PParabolic.Analysis.isOpen_euclideanBall R) (subset_univ D) b T W t]
    change (∫ x, ((v t-u t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ _
    rw [← hIntEq, ← hMval]
    exact hSourceAll t

end Wiener.Necessity
