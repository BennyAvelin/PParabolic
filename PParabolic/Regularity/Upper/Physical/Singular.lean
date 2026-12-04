/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Physical.Singular.Half
import PParabolic.Equation.Weak.Basic.Restriction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Physical
end Wiener.LocalEnergy.Upper.Physical
namespace Wiener.LocalEnergy.Upper.Physical.Singular
end Wiener.LocalEnergy.Upper.Physical.Singular


/-! Bounded physical singular smoothing at every point of an arbitrary inner ball. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Upper.Physical.Singular
open Scaling

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.initial_trace_restrict {n : ℕ} {D U : Set (PParabolic.Space n)} (hUD : U ⊆ D)
    {t0 T : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {u0 : PParabolic.Space n → ℝ}
    (ht : Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 1
      (volume.restrict D)) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t0 (t0+T)) (𝓝 0)) :
    Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 1
      (volume.restrict U)) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t0 (t0+T)) (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun _ => eLpNorm_mono_measure _ (Measure.restrict_mono hUD le_rfl))

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.centered_inner_ball_subset {n : ℕ} (x0 : PParabolic.Space n) {theta R : ℝ}
    (htheta : theta < 1) (hR : 0 < R) {x : PParabolic.Space n}
    (hx : x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (theta*R)) :
    PParabolic.FunctionSpaces.quantitativePhysicalBall x ((1-theta)/2*R) ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R := by
  intro z hz
  have htri : PParabolic.spatialLength (z-x0) ≤ PParabolic.spatialLength (z-x)+PParabolic.spatialLength (x-x0) := by
    have hid : z-x0 = (z-x)+(x-x0) := (sub_add_sub_cancel z x x0).symm
    simp only [PParabolic.Analysis.spatialLength_eq_norm]
    change ‖(PParabolic.HilbertVec.ofVecL n) (z-x0)‖ ≤
      ‖(PParabolic.HilbertVec.ofVecL n) (z-x)‖+‖(PParabolic.HilbertVec.ofVecL n) (x-x0)‖
    rw [hid, map_add]
    exact norm_add_le _ _
  change PParabolic.spatialLength (z-x0) < R
  have hh := add_lt_add (show PParabolic.spatialLength (z-x) < (1-theta)/2*R from hz)
    (show PParabolic.spatialLength (x-x0) < theta*R from hx)
  have hgap : (1-theta)/2*R+theta*R < R := by nlinarith only [htheta,hR]
  exact htri.trans_lt (hh.trans hgap)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.amplitude_radius_factor {p a R T : ℝ} (ha : 0 < a) (hR : 0 < R) (hT : 0 < T) :
    (T/(a*R)^p)^(1/(2-p)) =
      ((a^p)⁻¹)^(1/(2-p))*(T/R^p)^(1/(2-p)) := by
  rw [Real.mul_rpow ha.le hR.le]
  have he : T/(a^p*R^p) = (a^p)⁻¹*(T/R^p) := by ring
  rw [he, Real.mul_rpow (inv_pos.mpr (Real.rpow_pos_of_pos ha p)).le
    (div_pos hT (Real.rpow_pos_of_pos hR p)).le]


theorem _root_.PParabolic.IsPParabolic.L1_Linfty_smoothing_singular
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2)
    (theta : ℝ) (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x0 : PParabolic.Space n) (t0 R T : ℝ)
      (u : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
      (M : ℝ) (u0 : PParabolic.Space n → ℝ),
      0 < R → 0 < T →
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) t0 (t0+T) u g →
      0 ≤ M →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) t0 (t0+T), |u y| ≤ M) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) t0 (t0+T), 0 ≤ u y) →
      Integrable u0 (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) →
      Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 1
        (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t0 (t0+T)) (𝓝 0) →
      ContinuousOn u (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ Ioc t0 (t0+T)) →
      ∀ x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (theta*R), u (x,t0+T) ≤
        C*(T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
          (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
          (T/R^p.val)^(1/(2-p.val))) := by
  obtain ⟨C0,hC0,hhalf⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.exists_half_smoothing_constant n hn p hpLow hpHigh
  let a := (1-theta)/2
  let D := ((a^p.val)⁻¹)^(1/(2-p.val))
  have haRange : a ∈ Ioo (0:ℝ) (1/2) := by
    constructor
    · exact div_pos (sub_pos.mpr htheta1) (by norm_num)
    · dsimp only [a]
      linarith only [htheta0]
  have ha : 0 < a := haRange.1
  have hD : 0 < D := Real.rpow_pos_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos ha _)) _
  refine ⟨C0*(1+D),mul_pos hC0 (add_pos zero_lt_one hD),?_⟩
  intro x0 t0 R T u g M u0 hR hT h hM hb hnn hi ht hc x hx
  let r := a*R
  have hr : 0 < r := mul_pos ha hR
  have hs : PParabolic.FunctionSpaces.quantitativePhysicalBall x r ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.centered_inner_ball_subset x0 htheta1 hR hx
  have hmu := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hs (Subset.refl (Ioo t0 (t0+T)))
  have h0 := PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.initial_trace_nonneg hpHigh x0 t0 hR hT h hb hnn hi ht
  have hm : (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x r, u0 z) ≤
      ∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z :=
    integral_mono_measure (Measure.restrict_mono hs le_rfl) h0 hi
  have hm0 : 0 ≤ ∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x r, u0 z :=
    integral_nonneg_of_ae (ae_mono (Measure.restrict_mono hs le_rfl) h0)
  have hreceiver : x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x (r*(1/2)) := by
    change PParabolic.spatialLength (x-x) < r*(1/2)
    rw [sub_self, PParabolic.Analysis.spatialLength_eq_norm]
    change ‖(0 : PParabolic.HilbertVec n)‖ < r*(1/2)
    rw [norm_zero]
    exact mul_pos hr (by norm_num)
  have he := hhalf x t0 r T u g M u0 hr hT ((PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.restrict (h := h) hs le_rfl le_rfl))
    hM (ae_mono hmu hb) (ae_mono hmu hnn)
    (hi.mono_measure (Measure.restrict_mono hs le_rfl))
    (PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.initial_trace_restrict hs ht) (hc.mono (Set.prod_mono hs (Subset.refl _)))
    x hreceiver
  have hq : 0 ≤ p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val :=
    (div_pos p.pos (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos hpLow)).le
  have hmass := Real.rpow_le_rpow hm0 hm hq
  have htime : 0 ≤ T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val) := Real.rpow_nonneg hT.le _
  have hterm : 0 ≤ T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
      (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val) :=
    mul_nonneg htime (Real.rpow_nonneg (integral_nonneg_of_ae h0) _)
  have hK : 0 < (T/R^p.val)^(1/(2-p.val)) :=
    Real.rpow_pos_of_pos (div_pos hT (Real.rpow_pos_of_pos hR _)) _
  have hrad : (T/r^p.val)^(1/(2-p.val)) = D*(T/R^p.val)^(1/(2-p.val)) :=
    PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.amplitude_radius_factor ha hR hT
  calc
    u (x,t0+T) ≤ C0*(T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
        (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x r, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
        (T/r^p.val)^(1/(2-p.val))) := he
    _ ≤ C0*(T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
        (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
        D*(T/R^p.val)^(1/(2-p.val))) := by
      rw [hrad]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hmass htime) le_rfl) hC0.le
    _ ≤ C0*((1+D)*(T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
        (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
        (T/R^p.val)^(1/(2-p.val)))) := by
      apply mul_le_mul_of_nonneg_left _ hC0.le
      nlinarith only [mul_nonneg hD.le hterm, hK]
    _ = _ := by ring

end Wiener.LocalEnergy.Upper.Physical.Singular
