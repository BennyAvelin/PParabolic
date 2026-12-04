/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.TimeLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.FluxTestLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceTimePairing
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.PairingLimits
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.PhysicalTestPairing
import PParabolic.Obstacle.Shifted.ShiftedObstacleLimitPassage.SourceFluxConvergence
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle


@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Obstacle
open MeasureTheory Filter Set Wiener Evolution
open scoped ENNReal Topology

private theorem c29_transport_limit (f g : ℕ → ℝ) (x y : ℝ)
    (hf : f = g) (hx : x = y) (h : Tendsto g atTop (𝓝 y)) :
    Tendsto f atTop (𝓝 x) :=
  Eq.mpr (congrArg₂ (fun (f : ℕ → ℝ) (x : ℝ) => Tendsto f atTop (𝓝 x)) hf hx) h

/-- Pass a fixed original source test through the same physical path and flux
limits, assuming the corresponding analytic convergence hypotheses. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_residual_tendsto {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hident : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a)
    (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hδ : Tendsto (fun k => (δs k).val) atTop (𝓝 0))
    (hU : Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k)
      (R.solution g data (aseq.fields k) (δs k))) atTop (𝓝 (F.limit g data a).U))
    (hG : Tendsto (fun k => (R.solution g data (aseq.fields k) (δs k)).maps.G
      (R.solution g data (aseq.fields k) (δs k)).lim.u) atTop
      (𝓝 ((F.limit g data a).G (F.limit g data a).u)))
    (φ : PParabolic.Analysis.smoothTestSubmodule g.Q) :
    let z := fun k => R.solution g data (aseq.fields k) (δs k)
    Integrable (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a (F.limit g data a) φ.val) g.μ ∧
    Tendsto (fun k => ∫ y,
      -(z k).maps.P (z k).lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y
        ((z k).maps.G (z k).lim.u y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) -
      data.q y * φ.val y ∂g.μ) atTop
      (𝓝 (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a
        (F.limit g data a) φ.val y ∂g.μ)) := by
  have hTimeRaw := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_time_test_tendsto F R g data a aseq δs hU
    ((hident.2 g data a).2.1) φ
  have hFluxRaw := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_flux_test_tendsto F R g data a aseq δs hδ hG φ
  have hBoth := (hTimeRaw.neg.add hFluxRaw).sub_const (∫ y, data.q y * φ.val y ∂g.μ)
  have hTarget := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_distribution_formula p F g data a φ
  refine ⟨hTarget.1,?_⟩
  apply Wiener.Resolutivity.Obstacle.c29_transport_limit _ _ _ _ _ hTarget.2 hBoth
  apply funext
  intro k
  exact (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_physical_distribution_formula g data (aseq.fields k) (δs k) (R.solution g data (aseq.fields k) (δs k)) φ).2

private theorem c29RL_off_support {n : ℕ}
    (u q φ : PParabolic.Space n × ℝ → ℝ) (F : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    {y : PParabolic.Space n × ℝ} (hy : y ∉ tsupport φ) :
    -u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
      inner ℝ (F y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) - q y * φ y = 0 := by
  have hd := fderiv_of_notMem_tsupport ℝ hy
  have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y = 0 := by
    apply PiLp.ext
    intro i
    change fderiv ℝ φ y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
    rw [hd,zero_apply]
  have hφ := image_eq_zero_of_notMem_tsupport hy
  simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,hd,zero_apply,hg,hφ,
    inner_zero_right,mul_zero,zero_add,sub_zero]

/-- Restriction to the GIVEN test region preserves the literal residual
limit, since that SAME test and its derivatives vanish off its support. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_restricted_residual_tendsto {n : ℕ} {p : PParabolic.Exponent}
    (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (hident : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C26LimitIdentification p n F R)
    (g : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceGeometry n) (data : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceDatum g)
    (a : Lp (PParabolic.HilbertVec n) p.q g.μ) (aseq : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.SourceApprox p g a)
    (δs : ℕ → PParabolic.Obstacle.Internal.Resolutivity.Obstacle.AdmissibleDelta p)
    (hδ : Tendsto (fun k => (δs k).val) atTop (𝓝 0))
    (hU : Tendsto (fun k => PParabolic.Obstacle.Internal.Resolutivity.Obstacle.physicalRegPath g data (aseq.fields k) (δs k)
      (R.solution g data (aseq.fields k) (δs k))) atTop (𝓝 (F.limit g data a).U))
    (hG : Tendsto (fun k => (R.solution g data (aseq.fields k) (δs k)).maps.G
      (R.solution g data (aseq.fields k) (δs k)).lim.u) atTop
      (𝓝 ((F.limit g data a).G (F.limit g data a).u)))
    (O : Set (PParabolic.Space n × ℝ)) (hO : O ⊆ g.Q) (φ : PParabolic.Analysis.smoothTestSubmodule O) :
    let z := fun k => R.solution g data (aseq.fields k) (δs k)
    Integrable (PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a (F.limit g data a) φ.val)
      (g.μ.restrict O) ∧
    Tendsto (fun k => ∫ y,
      -(z k).maps.P (z k).lim.u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y +
      inner ℝ (PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y
        ((z k).maps.G (z k).lim.u y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y) -
      data.q y * φ.val y ∂g.μ.restrict O) atTop
      (𝓝 (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a
        (F.limit g data a) φ.val y ∂g.μ.restrict O)) := by
  let z := fun k => R.solution g data (aseq.fields k) (δs k)
  let φQ : PParabolic.Analysis.smoothTestSubmodule g.Q :=
    ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hO⟩
  have h := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.c29_source_residual_tendsto F R hident g data a aseq δs hδ hU hG φQ
  have hi : (∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a
      (F.limit g data a) φ.val y ∂g.μ.restrict O) =
      ∫ y, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.sourceDistribution p g (F.valueMap g) data a (F.limit g data a) φ.val y ∂g.μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact Wiener.Resolutivity.Obstacle.c29RL_off_support (F.valueMap g (F.limit g data a).u) data.q φ.val
      (PParabolic.Obstacle.Internal.shiftedFluxLp p a ((F.limit g data a).G (F.limit g data a).u))
      (fun hs => hy (φ.property.2.2 hs))
  refine ⟨h.1.mono_measure Measure.restrict_le_self,?_⟩
  apply Wiener.Resolutivity.Obstacle.c29_transport_limit _ _ _ _ _ hi h.2
  apply funext
  intro k
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  exact Wiener.Resolutivity.Obstacle.c29RL_off_support ((z k).maps.P (z k).lim.u) data.q φ.val
    (fun y => PParabolic.Existence.Internal.shiftedFlux p (δs k).val (aseq.fields k).field y ((z k).maps.G (z k).lim.u y))
    (fun hs => hy (φ.property.2.2 hs))

end Wiener.Resolutivity.Obstacle
end
