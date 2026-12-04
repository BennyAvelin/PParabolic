/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/-
Direct weak-gradient linearity on the local Sobolev carriers.
-/
module

public import PParabolic.FunctionSpaces.Sobolev.SobolevWitness


/-! Direct linearity of weak gradients with test-product integrability proved from Lp. -/

public section

open MeasureTheory
open scoped ENNReal Topology

namespace Wiener

/-- An Lp representative times a supported continuous test function is integrable. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.integrable_mul_test_of_memLp {n : ℕ} {U : Set (PParabolic.Space n)}
    (hU : IsOpen U) (p : PParabolic.Exponent) {f φ : PParabolic.Space n → ℝ}
    (hf : PParabolic.FunctionSpaces.Internal.MemLpOn U p.q f) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    Integrable (fun x => f x * φ x) (volume.restrict U) := by
  have hK := (PParabolic.FunctionSpaces.Internal.memLp_locallyIntegrableOn hU p hf).integrableOn_compact_subset
    hs hc.isCompact
  have hprod : IntegrableOn (fun x => f x * φ x) (tsupport φ) volume := by
    simpa only [smul_eq_mul] using
      hK.smul_continuousOn hφ.continuousOn hc.isCompact
  exact hprod.of_forall_sdiff_eq_zero hU.measurableSet (by
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport hx.2, mul_zero])

/-- Addition of genuine finite-exponent Sobolev representatives adds their weak gradients. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp {n : ℕ} {U : Set (PParabolic.Space n)}
    (hU : IsOpen U) (p : PParabolic.Exponent) {u v : PParabolic.Space n → ℝ}
    {g h : PParabolic.Space n → PParabolic.Space n} (hu : PParabolic.FunctionSpaces.Internal.MemLpOn U p.q u) (hv : PParabolic.FunctionSpaces.Internal.MemLpOn U p.q v)
    (hg : PParabolic.FunctionSpaces.Internal.GradMemLpOn U p.q g) (hh : PParabolic.FunctionSpaces.Internal.GradMemLpOn U p.q h)
    (hgu : PParabolic.FunctionSpaces.HasWeakGradientOn U u g) (hhv : PParabolic.FunctionSpaces.HasWeakGradientOn U v h) :
    PParabolic.FunctionSpaces.HasWeakGradientOn U (fun x => u x + v x) (fun x i => g x i + h x i) := by
  intro i φ hφ hc hs
  have hDcont : Continuous (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDc : HasCompactSupport (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hDs : tsupport (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) ⊆ U :=
    (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)).trans hs
  have huφ := PParabolic.FunctionSpaces.Internal.integrable_mul_test_of_memLp hU p hu hDcont hDc hDs
  have hvφ := PParabolic.FunctionSpaces.Internal.integrable_mul_test_of_memLp hU p hv hDcont hDc hDs
  have hgφ := PParabolic.FunctionSpaces.Internal.integrable_mul_test_of_memLp hU p (hg i) hφ.continuous hc hs
  have hhφ := PParabolic.FunctionSpaces.Internal.integrable_mul_test_of_memLp hU p (hh i) hφ.continuous hc hs
  simp_rw [add_mul]
  rw [integral_add huφ hvφ, integral_add hgφ hhφ,
    hgu i φ hφ hc hs, hhv i φ hφ hc hs, neg_add]

/-- Constant real scaling preserves the weak-gradient identity. -/
theorem _root_.PParabolic.FunctionSpaces.Internal.weakGradient_smul {n : ℕ} {U : Set (PParabolic.Space n)}
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.Space n}
    (c : ℝ) (hu : PParabolic.FunctionSpaces.HasWeakGradientOn U u g) :
    PParabolic.FunctionSpaces.HasWeakGradientOn U (fun x => c • u x) (fun x i => c • g x i) := by
  intro i φ hφ hc hs
  simp_rw [smul_eq_mul, mul_assoc]
  rw [integral_const_mul, integral_const_mul, hu i φ hφ hc hs, mul_neg]

end Wiener


namespace PParabolic.FunctionSpaces.Internal

/-- If `u` agrees a.e. with `G + v`, then `u`'s weak gradient agrees a.e. with the sum of their weak gradients. -/
theorem weak_gradient_eq_add_of_ae_eq_add {n : ℕ}
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (hD : IsOpen D) (u G : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (v : PParabolic.FunctionSpaces.W10pFunction D p.q)
    (hvalue : u.toFun =ᵐ[volume.restrict D]
      (fun x => G.toFun x + v.toW1pFunction.toFun x)) :
    ∀ᵐ x ∂volume.restrict D,
      PParabolic.HilbertVec.ofVec (u.grad x) =
        PParabolic.HilbertVec.ofVec (G.grad x) +
          PParabolic.HilbertVec.ofVec (v.toW1pFunction.grad x) := by
  have hsumWeak : PParabolic.FunctionSpaces.HasWeakGradientOn D
      (fun x => G.toFun x + v.toW1pFunction.toFun x)
      (fun x i => G.grad x i + v.toW1pFunction.grad x i) :=
    PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p
      G.memLp v.toW1pFunction.memLp G.gradMemLp
      v.toW1pFunction.gradMemLp G.hasWeakGradient
      v.toW1pFunction.hasWeakGradient
  have huWeak : PParabolic.FunctionSpaces.HasWeakGradientOn D
      (fun x => G.toFun x + v.toW1pFunction.toFun x) u.grad :=
    PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
      hvalue (fun _ => Filter.EventuallyEq.rfl) u.hasWeakGradient
  have hgradCoord : ∀ᵐ x ∂volume.restrict D,
      ∀ i : Fin n, u.grad x i = G.grad x i + v.toW1pFunction.grad x i :=
    ae_all_iff.mpr (fun i =>
      PParabolic.FunctionSpaces.Internal.weakGradient_eq_ae_of_memLp p hD
        u.gradMemLp (fun i =>
          (G.gradMemLp i).add (v.toW1pFunction.gradMemLp i))
        huWeak hsumWeak i)
  filter_upwards [hgradCoord] with x hx
  apply congrArg PParabolic.HilbertVec.ofVec
  funext i
  exact hx i

end PParabolic.FunctionSpaces.Internal
