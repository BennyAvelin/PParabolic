/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Scaling.Equation
public import PParabolic.Equation.Scaling.Intrinsic
public import PParabolic.Equation.Scaling.InitialTrace
public import PParabolic.Equation.Scaling.EssSup
public import PParabolic.Equation.Scaling.Integrals
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling


/-! Physical-ball normalizations for degenerate upper and singular smoothing
estimates. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.LocalEnergy.Scaling

private theorem isLocalWeakSubsolution_scaled_ball {n : ℕ} {p : PParabolic.Exponent}
    (x0 : PParabolic.Space n) (t0 r : ℝ) {R T K : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hK : 0 < K)
    (hscale : T*K^(p.val-2)/R^p.val = 1)
    {u : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r))
      t0 (t0+T) u g) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.euclideanBall r) 0 1
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u) (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K g) := by
  have hh := PParabolic.Equation.Internal.LocalEnergy.Scaling.isLocalWeakSubsolution_scaled (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 (R*r))
    h x0 t0 hR hT hK hscale
  change PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p
    (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r))
    ((t0-t0)/T) ((t0+T-t0)/T) _ _ at hh
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR, sub_self, zero_div,
    add_sub_cancel_left, div_self hT.ne'] using hh

private theorem isLocalWeakSolution_scaled_ball {n : ℕ} {p : PParabolic.Exponent}
    (x0 : PParabolic.Space n) (t0 r : ℝ) {R T K : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hK : 0 < K)
    (hscale : T*K^(p.val-2)/R^p.val = 1)
    {u : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r))
      t0 (t0+T) u g) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall r) 0 1
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u) (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K g) := by
  have hh := PParabolic.Equation.Internal.LocalEnergy.Scaling.isLocalWeakSolution_scaled (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 (R*r))
    h x0 t0 hR hT hK hscale
  change PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p
    (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*r))
    ((t0-t0)/T) ((t0+T-t0)/T) _ _ at hh
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR, sub_self, zero_div,
    add_sub_cancel_left, div_self hT.ne'] using hh

/-- Assuming an original weak subsolution (`h`), its physical rescaling satisfies
the normalized weak subsolution conditions. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerate_normalization {n : ℕ} {p : PParabolic.Exponent} (hp : 2 < p.val)
    (x0 : PParabolic.Space n) (t0 : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {u : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (2*R))
      t0 (t0+T) u g) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p (PParabolic.euclideanBall 2) 0 1
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T (PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerateAmplitude p.val R T) u)
      (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T (PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerateAmplitude p.val R T) g) := by
  apply Wiener.LocalEnergy.Scaling.isLocalWeakSubsolution_scaled_ball x0 t0 2 hR hT
    (PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerateAmplitude_pos hR hT) (PParabolic.Equation.Internal.LocalEnergy.Scaling.degenerate_scaling_balance hp hR hT)
  simpa only [mul_comm R 2] using h

/-- Assuming an original weak solution (`h`), its physical rescaling satisfies
the normalized weak solution conditions. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.singular_normalization {n : ℕ} {p : PParabolic.Exponent} (hp : p.val < 2)
    (x0 : PParabolic.Space n) (t0 : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {u : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)
      t0 (t0+T) u g) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall 1) 0 1
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T (PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude p.val R T) u)
      (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T (PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude p.val R T) g) := by
  apply Wiener.LocalEnergy.Scaling.isLocalWeakSolution_scaled_ball x0 t0 1 hR hT
    (PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude_pos hR hT) (PParabolic.Equation.Internal.LocalEnergy.Scaling.singular_scaling_balance hp hR hT)
  simpa only [mul_one] using h

/-- Assuming the initial trace condition (`htrace`), affine rescaling carries it
to the unit ball. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.initial_trace_scaled_ball {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (K : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (u0 : PParabolic.Space n → ℝ)
    (htrace : Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 1
      (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t0 (t0+T)) (𝓝 0)) :
    Tendsto (fun s => eLpNorm
      (fun y => PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u (y,s)-K⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y)) 1
      (volume.restrict (PParabolic.euclideanBall 1))) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter 0 1) (𝓝 0) := by
  have hh := PParabolic.Equation.Internal.LocalEnergy.Scaling.initial_trace_affine x0 t0 hR hT K (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*1)) u u0
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR] at hh
  simp only [mul_one] at hh
  exact hh htrace

end Wiener.LocalEnergy.Scaling
