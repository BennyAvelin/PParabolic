/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Singular.Terminal
public import PParabolic.Equation.Scaling.Physical
import PParabolic.Equation.Weak.Basic.Restriction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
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


/-! Affine transport, positivity of the original trace, and exact mass scaling. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Upper.Physical.Singular
open Scaling


theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.ae_scaled_ball {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    (P : PParabolic.Space n × ℝ → Prop)
    (hP : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) t0 (t0+T), P z) :
    ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall 1) 0 1,
      P (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T z) := by
  have hh := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpaceTime_iff x0 t0 hR hT
    (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*1)) (Ioo (t0+T*0) (t0+T*1)) P).2
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR, PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo t0 hT] at hh
  simpa only [mul_one, mul_zero, add_zero, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using
    hh (by simpa only [mul_one, mul_zero, add_zero, PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hP)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.integrable_scaled_trace {n : ℕ} (x0 : PParabolic.Space n) {R : ℝ}
    (hR : 0 < R) (K : ℝ) {u0 : PParabolic.Space n → ℝ}
    (hi : Integrable u0 (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R))) :
    Integrable (fun y => K⁻¹*u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y))
      (volume.restrict (PParabolic.euclideanBall 1)) := by
  have hh := (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff x0 hR (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*1))
    u0 1).2 (by simpa only [mul_one] using memLp_one_iff_integrable.mpr hi)
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR] at hh
  exact (memLp_one_iff_integrable.mp hh).const_mul K⁻¹

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.continuousOn_scaled_ball {n : ℕ} (x0 : PParabolic.Space n) (t0 : ℝ)
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (K : ℝ)
    {u : PParabolic.Space n × ℝ → ℝ}
    (hc : ContinuousOn u (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ Ioc t0 (t0+T))) :
    ContinuousOn (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u) (PParabolic.euclideanBall 1 ×ˢ Ioc (0:ℝ) 1) := by
  have hmaps : MapsTo (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T)
      (PParabolic.euclideanBall 1 ×ˢ Ioc (0:ℝ) 1)
      (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ Ioc t0 (t0+T)) := by
    intro z hz
    constructor
    · have hh : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R z.1 ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*1) := by
        rw [← mem_preimage, PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR]
        exact hz.1
      simpa only [mul_one, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime] using hh
    · change t0 < t0+T*z.2 ∧ t0+T*z.2 ≤ t0+T
      exact ⟨lt_add_of_pos_right _ (mul_pos hT hz.2.1),
        add_le_add_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hz.2.2 hT.le) _⟩
  have hcmap : Continuous (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 t0 R T) :=
    (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph x0 t0 hR hT).continuous
  exact continuousOn_const.mul (hc.comp hcmap.continuousOn hmaps)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.mass_scaling_identity (n : ℕ) {p R T A : ℝ}
    (hp : p < 2) (hl : 0 < PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p)
    (hR : 0 < R) (hT : 0 < T) (hA : 0 ≤ A) :
    PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude p R T *
      ((PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude p R T)⁻¹*(R^n)⁻¹*A)^(p/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p) =
    T^(-(n:ℝ)/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p)*A^(p/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p) := by
  let K := PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude p R T
  let q := p/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p
  have hK : 0 < K := PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude_pos hR hT
  have hlit : PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p = p-(n:ℝ)*(2-p) := by
    dsimp only [PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda]
    ring
  have hc := PParabolic.Equation.Internal.LocalEnergy.Scaling.singular_mass_coefficient n hp (by simpa only [← hlit] using hl) hR hT
  rw [← hlit] at hc
  have hex : -(n:ℝ)*(p/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p) =
      -(n:ℝ)*p/PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p := by ring
  have hRp : ((R^n)⁻¹)^q = R^(-(n:ℝ)*q) := by
    rw [Real.inv_rpow (pow_nonneg hR.le n), ← Real.rpow_natCast,
      ← Real.rpow_mul hR.le, ← Real.rpow_neg hR.le]
    congr 1
    ring
  have hKp : K*(K⁻¹)^q = K^(1-q) := by
    rw [Real.inv_rpow hK.le, ← Real.rpow_neg hK.le]
    calc
      K*K^(-q) = K^(1:ℝ)*K^(-q) := by rw [Real.rpow_one]
      _ = K^(1-q) := by rw [← Real.rpow_add hK]; congr 1
  rw [Real.mul_rpow (mul_nonneg (inv_nonneg.mpr hK.le)
    (inv_nonneg.mpr (pow_nonneg hR.le n))) hA,
    Real.mul_rpow (inv_nonneg.mpr hK.le) (inv_nonneg.mpr (pow_nonneg hR.le n)),
    ← mul_assoc, ← mul_assoc, hKp, hRp]
  dsimp only [q, K]
  rw [hex, hc]


theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Physical.Singular.initial_trace_nonneg {n : ℕ} {p : PParabolic.Exponent} (hp : p.val < 2)
    (x0 : PParabolic.Space n) (t0 : ℝ) {R T : ℝ} (hR : 0 < R) (hT : 0 < T)
    {u : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {M : ℝ} {u0 : PParabolic.Space n → ℝ}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) t0 (t0+T) u g)
    (hb : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) t0 (t0+T), |u y| ≤ M)
    (hnn : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) t0 (t0+T), 0 ≤ u y)
    (hi : Integrable u0 (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)))
    (ht : Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 1
      (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter t0 (t0+T)) (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R), 0 ≤ u0 x := by
  let K := PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude p.val R T
  have hK : 0 < K := PParabolic.Equation.Internal.LocalEnergy.Scaling.singularAmplitude_pos hR hT
  have hv := PParabolic.Equation.Internal.LocalEnergy.Scaling.singular_normalization hp x0 t0 hR hT h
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
  have hv0 := (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.actual_entropy_initial_trace
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) 1) hv.toHasLocalEnergy hvb hvn hvi hvt
    (e := 0) le_rfl (q := fun _ => 0) aestronglyMeasurable_const
    (ae_of_all _ (fun _ => ⟨le_rfl, zero_le_one⟩))).1
  have hh : ∀ᵐ y ∂volume.restrict (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*1)),
      0 ≤ u0 (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R y) := by
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineSpace_preimage_ball x0 hR]
    exact hv0.mono (fun _ hy => (mul_nonneg_iff_of_pos_left (inv_pos.mpr hK)).mp hy)
  have hout := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineSpace_iff x0 hR (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (R*1))
    (fun x => 0 ≤ u0 x)).1 hh
  simpa only [mul_one] using hout


end Wiener.LocalEnergy.Upper.Physical.Singular
