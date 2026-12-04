/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Energy.Half
public import PParabolic.Regularity.Upper.Physical.Singular
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Energy
end Wiener.LocalEnergy.Upper.Energy


/-! Terminal-time singular smoothing for bounded L²-continuous energy paths. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Upper.Energy
open Scaling Evolution

set_option linter.unusedVariables false in
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_terminal_smoothing_constant
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2)
    (theta : ℝ) (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n)
      (t0 R T : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
      (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M : ℝ) (u0 : PParabolic.Space n → ℝ),
      ∀ (P : PParabolic.FunctionSpaces.Evolution.HPath D t0 (t0+T)),
      ∀ (hR : 0 < R) (hT : 0 < T),
      PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ⊆ D →
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) t0 (t0+T) u g →
      0 ≤ M →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) t0 (t0+T), |u y| ≤ M) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) t0 (t0+T), 0 ≤ u y) →
      Integrable u0 (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) →
      Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 1
        (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t0 (t0+T)) (𝓝 0) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure t0 (t0+T),
        (fun x => u (x,t.val)) =ᵐ[volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)]
          (P.interior t : PParabolic.Space n → ℝ)) →
      ∀ᵐ x ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (theta*R)),
        P (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right t0 hT)) x ≤
          C*(T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
            (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
            (T/R^p.val)^(1/(2-p.val))) := by
  obtain ⟨C0,hC0,hhalf⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_half_terminal_smoothing_constant n hn p hpLow hpHigh
  let a := (1-theta)/2
  let A := ((a^p.val)⁻¹)^(1/(2-p.val))
  have ha : 0 < a := div_pos (sub_pos.mpr htheta1) (by norm_num)
  have hA : 0 < A := Real.rpow_pos_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos ha _)) _
  refine ⟨C0*(1+A),mul_pos hC0 (add_pos zero_lt_one hA),?_⟩
  intro D x0 t0 R T u g M u0 P hR hT hD h hM hb hnn hi ht hshare
  let r := a*R
  let B := PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (theta*R)
  have hr : 0 < r := mul_pos ha hR
  have h0 := PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.initial_trace_nonneg hpHigh x0 t0 hR hT h hb hnn hi ht
  have hq : 0 ≤ p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val :=
    (div_pos p.pos (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos hpLow)).le
  have htime : 0 ≤ T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val) := Real.rpow_nonneg hT.le _
  have hterm : 0 ≤ T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
      (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val) :=
    mul_nonneg htime (Real.rpow_nonneg (integral_nonneg_of_ae h0) _)
  have hK : 0 < (T/R^p.val)^(1/(2-p.val)) :=
    Real.rpow_pos_of_pos (div_pos hT (Real.rpow_pos_of_pos hR _)) _
  have hrad : (T/r^p.val)^(1/(2-p.val)) = A*(T/R^p.val)^(1/(2-p.val)) :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.amplitude_radius_factor ha hR hT
  have hlocal (x : B) : ∀ᵐ z ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x.val (r*(1/2))),
      P (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right t0 hT)) z ≤
        (C0*(1+A))*(T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
          (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
          (T/R^p.val)^(1/(2-p.val))) := by
    have hs : PParabolic.FunctionSpaces.quantitativePhysicalBall x.val r ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R :=
      PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.centered_inner_ball_subset x0 htheta1 hR x.property
    have hmu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hs (Subset.refl (Ioo t0 (t0+T)))
    have hm : (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x.val r, u0 z) ≤
        ∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z :=
      integral_mono_measure (Measure.restrict_mono hs le_rfl) h0 hi
    have hm0 : 0 ≤ ∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x.val r, u0 z :=
      integral_nonneg_of_ae (ae_mono (Measure.restrict_mono hs le_rfl) h0)
    have hshares : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure t0 (t0+T),
        (fun z => u (z,t.val)) =ᵐ[volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x.val r)]
          (P.interior t : PParabolic.Space n → ℝ) := by
      filter_upwards [hshare] with t ht
      exact ae_mono (Measure.restrict_mono hs le_rfl) ht
    have he := hhalf D x.val t0 r T u g M u0 P hr hT (hs.trans hD)
      ((PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.restrict (h := h) hs le_rfl le_rfl)) hM (ae_mono hmu hb) (ae_mono hmu hnn)
      (hi.mono_measure (Measure.restrict_mono hs le_rfl))
      (PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.initial_trace_restrict hs ht) hshares
    filter_upwards [he] with z hz
    calc
      _ ≤ C0*(T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
          (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x.val r, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
          (T/r^p.val)^(1/(2-p.val))) := hz
      _ ≤ C0*(T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
          (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
          A*(T/R^p.val)^(1/(2-p.val))) := by
        rw [hrad]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm0 hm hq) htime)
            le_rfl) hC0.le
      _ ≤ C0*((1+A)*(T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
          (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
          (T/R^p.val)^(1/(2-p.val)))) := by
        apply mul_le_mul_of_nonneg_left _ hC0.le
        nlinarith only [mul_nonneg hA.le hterm,hK]
      _ = _ := by ring
  let U : B → Set (PParabolic.Space n) := fun x => PParabolic.FunctionSpaces.quantitativePhysicalBall x.val (r*(1/2))
  have hcover : B ⊆ ⋃ x : B, U x := by
    intro x hx
    apply mem_iUnion.mpr
    refine ⟨⟨x,hx⟩,?_⟩
    change PParabolic.spatialLength (x-x) < r*(1/2)
    rw [sub_self,PParabolic.Analysis.spatialLength_eq_norm]
    change ‖(0 : PParabolic.HilbertVec n)‖ < r*(1/2)
    rw [norm_zero]
    exact mul_pos hr (by norm_num)
  obtain ⟨S,hS,hcov⟩ := (HereditarilyLindelofSpace.isLindelof B).elim_countable_subcover
    U (fun x => PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x.val (r*(1/2))) hcover
  have hall := (ae_restrict_biUnion_iff (μ := (volume : Measure (PParabolic.Space n))) U hS
    (fun x => P (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right t0 hT)) x ≤
      (C0*(1+A))*(T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
        (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
        (T/R^p.val)^(1/(2-p.val))))).mpr (fun x _ => hlocal x)
  exact ae_mono (Measure.restrict_mono hcov le_rfl) hall

end Wiener.LocalEnergy.Upper.Energy
