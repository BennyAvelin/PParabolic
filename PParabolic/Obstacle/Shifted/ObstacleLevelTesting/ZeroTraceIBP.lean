/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceDensity
public import PParabolic.Analysis.LpDuality.Representation
public import PParabolic.FunctionSpaces.Sobolev.Energy.Space
import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Wiener.Resolutivity.Obstacle
/-- Extend scalar integration by parts from supported smooth functions to the zero-trace graph. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c9_zeroTrace_ibp {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (i : Fin n) (B dB : PParabolic.Space n → ℝ)
    (hB : MemLp B p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D)) (hdB : MemLp dB p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hsmooth : ∀ (φ : PParabolic.Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D →
      (∫ x, B x * (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) i ∂PParabolic.FunctionSpaces.spatialMeasure D) +
        ∫ x, dB x * φ x ∂PParabolic.FunctionSpaces.spatialMeasure D = 0)
    (v : PParabolic.FunctionSpaces.ZeroTraceClass p hD) :
    (∫ x, B x * v.val.snd x i ∂PParabolic.FunctionSpaces.spatialMeasure D) +
      ∫ x, dB x * v.val.fst x ∂PParabolic.FunctionSpaces.spatialMeasure D = 0 := by
  let μ := PParabolic.FunctionSpaces.spatialMeasure D
  let b : Lp ℝ p.dual.q μ := hB.toLp B
  let db : Lp ℝ p.dual.q μ := hdB.toLp dB
  let grad : PParabolic.FunctionSpaces.SobolevLpPair p D →L[ℝ] Lp ℝ p.q μ :=
    ((PParabolic.FunctionSpaces.Internal.sobolevCoordinate i).compLpL p.q μ).comp (WithLp.sndL p.q ℝ _ _)
  let value : PParabolic.FunctionSpaces.SobolevLpPair p D →L[ℝ] Lp ℝ p.q μ := WithLp.fstL p.q ℝ _ _
  let L : PParabolic.FunctionSpaces.SobolevLpPair p D →L[ℝ] ℝ :=
    (PParabolic.Analysis.Internal.LpDuality.integralPairing p b).comp grad +
      (PParabolic.Analysis.Internal.LpDuality.integralPairing p db).comp value
  have heval (z : PParabolic.FunctionSpaces.SobolevLpPair p D) : L z =
      (∫ x, B x * z.snd x i ∂μ) + ∫ x, dB x * z.fst x ∂μ := by
    change PParabolic.Analysis.Internal.LpDuality.integralPairing p b (grad z) +
      PParabolic.Analysis.Internal.LpDuality.integralPairing p db (value z) = _
    rw [PParabolic.Analysis.Internal.LpDuality.integralPairing_apply, PParabolic.Analysis.Internal.LpDuality.integralPairing_apply]
    have hgrad := (PParabolic.FunctionSpaces.Internal.sobolevCoordinate i).coeFn_compLpL z.snd
    have hfirst : (∫ x, b x * grad z x ∂μ) = ∫ x, B x * z.snd x i ∂μ := by
      apply integral_congr_ae
      filter_upwards [hB.coeFn_toLp,hgrad] with x hb hg
      change b x * grad z x = B x * z.snd x i
      rw [hb]
      change grad z x = z.snd x i at hg
      rw [hg]
    have hsecond : (∫ x, db x * value z x ∂μ) = ∫ x, dB x * z.fst x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hdB.coeFn_toLp] with x hd
      change db x * z.fst x = dB x * z.fst x
      rw [hd]
    rw [hfirst,hsecond]
  have hclosed : IsClosed {z : PParabolic.FunctionSpaces.SobolevLpPair p D | L z = 0} :=
    isClosed_eq L.continuous continuous_const
  have hsm : PParabolic.FunctionSpaces.Internal.supportedSmoothPairs p D ⊆ {z : PParabolic.FunctionSpaces.SobolevLpPair p D | L z = 0} := by
    rintro z ⟨φ,hφ,hc,hs,rfl⟩
    have hv : MemLp φ p.q μ := (hφ.continuous.memLp_of_hasCompactSupport hc).restrict D
    have hg : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ) p.q μ := PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hφ hc
    change L (PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc) = 0
    rw [heval]
    have h1 : (∫ x, B x * (PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc).snd x i ∂μ) =
        ∫ x, B x * PParabolic.FunctionSpaces.smoothSpatialGradient φ x i ∂μ := by
      apply integral_congr_ae
      filter_upwards [hg.coeFn_toLp] with x hx
      change B x * (hg.toLp (PParabolic.FunctionSpaces.smoothSpatialGradient φ)) x i = _
      rw [hx]
    have h2 : (∫ x, dB x * (PParabolic.FunctionSpaces.Internal.supportedSmoothPair p D φ hφ hc).fst x ∂μ) =
        ∫ x, dB x * φ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hv.coeFn_toLp] with x hx
      change dB x * (hv.toLp φ) x = _
      rw [hx]
    rw [h1,h2]
    exact hsmooth φ hφ hc hs
  have hv := (PParabolic.FunctionSpaces.Internal.isZeroTracePair_mem_closure_supportedSmoothPairs p v.property)
  have hz : L v.val = 0 := closure_minimal hsm hclosed hv
  exact (heval v.val).symm.trans hz
end Wiener.Resolutivity.Obstacle
end
