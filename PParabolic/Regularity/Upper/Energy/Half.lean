/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Energy.Trace
public import PParabolic.Regularity.Upper.Physical.Singular.Transport
import PParabolic.Equation.Weak.Basic.Restriction
import Mathlib.Tactic.Ring
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Energy
end Wiener.LocalEnergy.Upper.Energy


/-! Physical half-ball terminal smoothing for a bounded energy path. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Upper.Energy
open Scaling Evolution

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_half_terminal_smoothing_constant
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (x0 : PParabolic.Space n)
      (t0 R T : ℝ) (u : PParabolic.Space n × ℝ → ℝ)
      (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (M : ℝ) (u0 : PParabolic.Space n → ℝ),
      ∀ (P : PParabolic.FunctionSpaces.Evolution.HPath D t0 (t0+T)), ∀ (_hR : 0 < R) (hT : 0 < T),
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
      ∀ᵐ x ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*(1/2))),
        P (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right t0 hT)) x ≤
          C*(T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
            (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
            (T/R^p.val)^(1/(2-p.val))) := by
  obtain ⟨C,hC,hunit⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Singular.exists_initial_mass_smoothing_constant
    n hn p hpLow hpHigh
  refine ⟨C,hC,?_⟩
  intro D x0 t0 R T u g M u0 P hR hT hD h hM hb hnn hi ht hshare
  let K := PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude p.val R T
  have hK : 0 < K := PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude_pos hR hT
  have hv := PParabolic.Equation.Internal.LocalEnergy.Scaling.singular_normalization hpHigh x0 t0 hR hT h
  have hvb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1,
      |PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u y| ≤ K⁻¹*M := by
    filter_upwards [PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.ae_scaled_ball x0 t0 hR hT _ hb] with y hy
    change |K⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T y)| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.mpr hK)]
    exact mul_le_mul_of_nonneg_left hy (inv_pos.mpr hK).le
  have hvn : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1,
      0 ≤ PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u y := by
    filter_upwards [PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.ae_scaled_ball x0 t0 hR hT _ hnn] with y hy
    exact mul_nonneg (inv_pos.mpr hK).le hy
  have hvi := PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.integrable_scaled_trace x0 hR K hi
  have hvt := PParabolic.Equation.Internal.LocalEnergy.Scaling.initial_trace_scaled_ball x0 t0 hR hT K u u0 ht
  have he := hunit (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u)
    (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K g) (K⁻¹*M)
    (fun z => K⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R z)) hv
    (mul_nonneg (inv_pos.mpr hK).le hM) hvb hvn hvi hvt
  let Q := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (1/2)) (1/2) 1
  have hsub : Q ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1 :=
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono
      (show PParabolic.euclideanBall (n := n) (1/2) ⊆ PParabolic.euclideanBall 1 from fun _ hx =>
        lt_trans (show PParabolic.spatialLength _ < (1/2:ℝ) from hx) (by norm_num))
      (fun _ hy => ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans_lt hy.1,hy.2⟩)
  have hupper : ∀ᵐ y ∂Q, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u y ≤ K⁻¹*M :=
    by
      filter_upwards [ae_mono hsub hvb] with y hy
      exact (le_abs_self _).trans hy
  have hess : ∀ᵐ y ∂Q, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u y ≤
      C*((∫ z in PParabolic.euclideanBall 1, K⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R z))^
        (p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+1) :=
    (ae_le_essSup (isBoundedUnder_of_eventually_le hupper)).mono (fun _ hy => hy.trans he)
  have hA : 0 ≤ ∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z :=
    integral_nonneg_of_ae
      (PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.initial_trace_nonneg hpHigh x0 t0 hR hT h hb hnn hi ht)
  have hid : K*(C*((∫ z in PParabolic.euclideanBall 1, K⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R z))^
      (p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+1)) =
      C*(T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
        (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
        (T/R^p.val)^(1/(2-p.val))) := by
    calc
      _ = C*(K*((K⁻¹*(R^n)⁻¹*(∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z))^
          (p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val))+K) := by
        rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.initial_mass_affine x0 hR]
        ring
      _ = _ := by
        rw [PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.mass_scaling_identity n hpHigh
          (PParabolic.Regularity.Internal.LocalEnergy.Moser.Singular.lambda_pos hpLow) hR hT hA]
        rfl
  have hraw : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*(1/2)))
      (t0+T*(1/2)) (t0+T), u y ≤
        C*(T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
          (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
          (T/R^p.val)^(1/(2-p.val))) := by
    have hh := PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff x0 t0 hR hT
      (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*(1/2)))
      (Ioo (t0+T*(1/2)) (t0+T*1))
      (fun y => u y ≤ C*(T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)*
        (∫ z in PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R, u0 z)^(p.val/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val)+
        (T/R^p.val)^(1/(2-p.val))))
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR, PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 hT] at hh
    have hout := hh.mp (hess.mono (fun y hy => by
      have hz := mul_le_mul_of_nonneg_left hy hK.le
      rw [hid] at hz
      have hc : K*PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u y = u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T y) := by
        change K*(K⁻¹*u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T y)) = _
        rw [← mul_assoc,mul_inv_cancel₀ hK.ne',one_mul]
      rwa [hc] at hz))
    simpa only [mul_one,PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hout
  have hsmall : PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*(1/2)) ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R :=
    fun z hx => (show PParabolic.spatialLength (z-x0) < R*(1/2) from hx).trans
      (by linarith only [hR])
  apply PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.terminal_le_of_ae_cylinder (hsmall.trans hD)
    (PParabolic.FunctionSpaces.Internal.isBounded_quantitativePhysicalBall x0 (R*(1/2)))
    (by linarith only [hT]) (by linarith only [hT]) P u _ hraw
  filter_upwards [hshare] with t ht
  exact ae_mono (Measure.restrict_mono hsmall le_rfl) ht

end Wiener.LocalEnergy.Upper.Energy
