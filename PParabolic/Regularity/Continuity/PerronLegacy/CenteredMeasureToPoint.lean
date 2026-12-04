/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.Exponent
public import PParabolic.Regularity.Degenerate.MeasureToPoint.CylinderGeometry
public import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Regularity.Continuity.PerronLegacy.BackwardMeasureToPoint
import PParabolic.Regularity.Continuity.PerronLegacy.CenteredAdapter
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron


/-! The centered measure-to-point conclusion follows from the backward estimate
and the exact centered/backward cylinder volume ratio. -/
public section
noncomputable section

open MeasureTheory Set Wiener LocalEnergy.Weak LocalEnergy.Degenerate
open scoped ENNReal Topology

namespace Wiener.Resolutivity.Perron

/-- The source's centered measure-to-point estimate, for every dimension
`n ≥ 1` and every exponent `p > 1`. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Perron.exists_measureToPoint_centered_threshold (n : ℕ) (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (a M : ℝ) (ha : 0 < a) (ha1 : a < 1) (hM : 0 < M) :
    ∃ ν : ℝ, 0 < ν ∧ ν < 1 ∧
      ∀ (r : ℝ), 0 < r →
      ∀ (x₀ : PParabolic.Space n) (t₀ μ : ℝ) (U : Set (PParabolic.Space n × ℝ)), IsOpen U →
      closure (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) ⊆ U →
      ∀ (u : PParabolic.Space n × ℝ → ℝ), PParabolic.IsWeakSupersolution p U u →
      (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p), μ ≤ u y) →
      volume {y | y ∈ PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p ∧ u y ≤ μ+M} ≤
        ENNReal.ofReal ν * volume (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p) →
      ∀ᵐ y ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r) p),
        μ+a*M ≤ u y := by
  obtain ⟨νb,hνb,hνb1,hback⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Perron.exists_measureToPoint_backward_all_dimensions n hn p a M ha ha1 hM
  let θ : ℝ := (2:ℝ)^(-((n:ℝ)+p.val)-1)
  let ν : ℝ := θ*νb
  have hθpos : 0 < θ := by
    dsimp only [θ]
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hexp : -((n:ℝ)+p.val)-1 < 0 := by
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hp0 : 0 < p.val := p.pos
    linarith
  have hθlt : θ < 1 := by
    dsimp only [θ]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hexp
  have hνpos : 0 < ν := mul_pos hθpos hνb
  have hν1 : ν < 1 := by
    dsimp only [ν]
    calc
      θ*νb < 1*νb := mul_lt_mul_of_pos_right hθlt hνb
      _ < 1 := by simpa only [one_mul] using hνb1
  refine ⟨ν,hνpos,hν1,?_⟩
  intro r hr x₀ t₀ μ U hU hQ u hu hfloor hsmall
  let τ : ℝ := t₀ + Real.rpow (3*r/8) p.val / 2
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ r p
  let B : Set (PParabolic.Space n × ℝ) := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ τ (r/2) p
  have hgeom :
      closure B ⊆ Q ∧
      ((∀ᵐ y ∂volume.restrict Q, μ ≤ u y) →
        ∀ᵐ y ∂volume.restrict B, μ ≤ u y) ∧
      volume B = ENNReal.ofReal θ * volume Q ∧
      PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r) p ⊆
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ τ (3*r/8) p := by
    simpa only [τ,Q,B,θ] using
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.centered_backward_geometry_and_floor p x₀ t₀ r μ hr u
  rcases hgeom with ⟨hBcl,hfloorTransfer,hBvol,hinner⟩
  have hBsub : B ⊆ Q := subset_closure.trans hBcl
  have hBfloor : ∀ᵐ y ∂volume.restrict B, μ ≤ u y := hfloorTransfer hfloor
  have hMass : ENNReal.ofReal ν * volume Q = ENNReal.ofReal νb * volume B := by
    dsimp only [ν]
    rw [ENNReal.ofReal_mul hθpos.le, hBvol]
    ac_rfl
  have hBsmall :
      volume {y | y ∈ B ∧ u y ≤ μ+M} ≤ ENNReal.ofReal νb * volume B := by
    calc
      volume {y | y ∈ B ∧ u y ≤ μ+M} ≤
          volume {y | y ∈ Q ∧ u y ≤ μ+M} := by
        apply measure_mono
        intro y hy
        exact ⟨hBsub hy.1,hy.2⟩
      _ ≤ ENNReal.ofReal ν * volume Q := hsmall
      _ = ENNReal.ofReal νb * volume B := hMass
  have hBclosed : closure B ⊆ U := hBcl.trans (subset_closure.trans hQ)
  have hbackResult := hback (r/2) (by positivity) x₀ τ μ U hU hBclosed u hu hBfloor hBsmall
  have hinner' :
      PParabolic.Regularity.LocalEnergy.Degenerate.measureToPointCylinder x₀ t₀ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointCenteredFactor p*r) p ⊆
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardCylinder x₀ τ (3*(r/2)/4) p := by
    simpa only [show 3*(r/2)/4 = 3*r/8 by ring] using hinner
  exact (Measure.absolutelyContinuous_of_le
    (Measure.restrict_mono_set volume hinner')).ae_le hbackResult

end Wiener.Resolutivity.Perron
