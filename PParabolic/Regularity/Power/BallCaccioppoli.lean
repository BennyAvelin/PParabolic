/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Power.RealCaccioppoli
public import PParabolic.Analysis.Geometry.EuclideanBall
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Power
end Wiener.LocalEnergy.Power


/-! Power Caccioppoli estimates on physical Euclidean balls. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff

namespace Wiener.LocalEnergy.Power

/-- Openness of a translated physical Euclidean ball on the coordinate carrier. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.isOpen_spatialLength_ball {n : ℕ} (x0 : PParabolic.Space n) (r : ℝ) :
    IsOpen {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} :=
  (PParabolic.Analysis.isOpen_euclideanBall (n := n) r).preimage (continuous_id.sub continuous_const)

/-- The closure of a physical Euclidean ball is compact. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Power.isCompact_closure_spatialLength_ball {n : ℕ} (x0 : PParabolic.Space n) (r : ℝ) :
    IsCompact (closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}) := by
  let K : Set (PParabolic.Space n) :=
    (fun z : PParabolic.HilbertVec n => PParabolic.HilbertVec.toVec z + x0) '' Metric.closedBall 0 r
  have hK : IsCompact K := (isCompact_closedBall (0 : PParabolic.HilbertVec n) r).image
    ((PParabolic.HilbertVec.continuousLinearEquivVec n).continuous.add continuous_const)
  have hUK : {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ⊆ K := by
    intro x hx
    refine ⟨PParabolic.HilbertVec.ofVec (x-x0), ?_, ?_⟩
    · change ‖PParabolic.HilbertVec.ofVec (x-x0) - 0‖ ≤ r
      rw [sub_zero, ← PParabolic.Analysis.spatialLength_eq_norm]
      exact le_of_lt hx
    · simp only [PParabolic.HilbertVec.toVec_ofVec, sub_add_cancel]
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal hUK hK.isClosed)

/-- The power Caccioppoli estimate on a physical Euclidean ball, for an original
local weak subsolution. The ball geometry is included in the result. -/
private theorem exists_power_caccioppoli_ball_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (b T : ℝ)
      (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen D → PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g →
      ∀ (x0 : PParabolic.Space n) (r : ℝ), 0 < r →
      closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ⊆ D →
      ∀ a c : ℝ, b < a → a < c → c < T → ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M) →
      ∀ eps : ℝ, 0 < eps → ∀ phi : PParabolic.Space n × ℝ → ℝ,
      ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c) →
      (∀ y ∈ PParabolic.spaceTimeCylinder ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}) a c, 0 ≤ phi y ∧ phi y ≤ 1) →
      (∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r})) →
      (∃ d : ℝ, a < d ∧ ∀ x ∈ ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}), ∀ t ∈ Ioo a (min c d), phi (x,t) = 0) →
      essSup (fun t => ∫⁻ x in ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}), ENNReal.ofReal
        (v (x,t) ^ (1+eps) * phi (x,t) ^ p.val)) (volume.restrict (Ioo a c)) +
        (∫⁻ y, ENNReal.ofReal (v y ^ (eps-1) * ‖g y‖ ^ p.val * phi y ^ p.val)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}) a c) ≤
        ENNReal.ofReal (C * (1+eps) ^ p.val / (min 1 eps) ^ p.val) *
          ∫⁻ y, ENNReal.ofReal (v y ^ (p.val-1+eps) *
            (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖ ^ p.val + |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}) a c := by
  obtain ⟨C, hC, hfull⟩ := PParabolic.Regularity.Internal.Legacy.LocalEnergy.Power.exists_power_caccioppoli_constant n p hp
  refine ⟨C, hC, ?_⟩
  intro D b T v g hD H x0 r _hr hUD a c hba hac hcT M hrange eps heps phi
    hphi hphi01 hsphi hbottom
  exact hfull D b T v g hD H {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}
    (PParabolic.Regularity.Internal.LocalEnergy.Power.isOpen_spatialLength_ball x0 r) (PParabolic.Regularity.Internal.LocalEnergy.Power.isCompact_closure_spatialLength_ball x0 r)
    hUD a c hba hac hcT M hrange eps heps phi hphi hphi01 hsphi hbottom

/-- For a local weak subsolution on a physical Euclidean ball, finite right-hand
side implies slice, principal-term, and right-hand-side integrability and the
corresponding real-valued estimate. -/
private theorem exists_power_caccioppoli_ball_real_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)) (b T : ℝ)
      (v : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      IsOpen D → PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D b T v g →
      ∀ (x0 : PParabolic.Space n) (r : ℝ), 0 < r →
      closure {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r} ⊆ D →
      ∀ a c : ℝ, b < a → a < c → c < T → ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, 1 ≤ v y ∧ v y ≤ M) →
      ∀ eps : ℝ, 0 < eps → ∀ phi : PParabolic.Space n × ℝ → ℝ,
      ContDiffOn ℝ ∞ phi (univ ×ˢ Ioo a c) →
      (∀ y ∈ PParabolic.spaceTimeCylinder ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}) a c, 0 ≤ phi y ∧ phi y ≤ 1) →
      (∀ t ∈ Ioo a c, tsupport (fun x => phi (x,t)) ⊆ ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r})) →
      (∃ d : ℝ, a < d ∧ ∀ x ∈ ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}), ∀ t ∈ Ioo a (min c d), phi (x,t) = 0) →
      (∫⁻ y, ENNReal.ofReal (v y^(p.val-1+eps)*
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}) a c) ≠ ⊤ →
      (∀ᵐ t ∂volume.restrict (Ioo a c),
        Integrable (fun x => v (x,t)^(1+eps)*phi (x,t)^p.val) (volume.restrict ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}))) ∧
      Integrable (fun y => v y^(eps-1)*‖g y‖^p.val*phi y^p.val)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}) a c) ∧
      Integrable (fun y => v y^(p.val-1+eps)*
        (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|))
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}) a c) ∧
      essSup (fun t => ∫ x in ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}), v (x,t)^(1+eps)*phi (x,t)^p.val)
          (volume.restrict (Ioo a c)) +
        (∫ y, v y^(eps-1)*‖g y‖^p.val*phi y^p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}) a c) ≤
        (C*(1+eps)^p.val/(min 1 eps)^p.val)*
          ∫ y, v y^(p.val-1+eps)*
            (‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi y‖^p.val+|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi y|)
            ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ({x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}) a c := by
  obtain ⟨C, hC, hfull⟩ := PParabolic.Regularity.Internal.LocalEnergy.Power.exists_power_caccioppoli_real_constant n hn p hp
  refine ⟨C, hC, ?_⟩
  intro D b T v g hD H x0 r _hr hUD a c hba hac hcT M hrange eps heps phi
    hphi hphi01 hsphi hbottom hR
  exact hfull D b T v g hD H {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < r}
    (PParabolic.Regularity.Internal.LocalEnergy.Power.isOpen_spatialLength_ball x0 r) (PParabolic.Regularity.Internal.LocalEnergy.Power.isCompact_closure_spatialLength_ball x0 r)
    hUD a c hba hac hcT M hrange eps heps phi hphi hphi01 hsphi hbottom hR

end Wiener.LocalEnergy.Power
