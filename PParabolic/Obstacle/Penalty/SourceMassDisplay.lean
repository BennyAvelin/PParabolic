/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.ObstacleContact
public import PParabolic.Obstacle.Penalty.ObstacleContactQuantitative
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section

open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty
open scoped Topology ENNReal NNReal

namespace Wiener.Evolution.Penalty

/-- The source-mass identity on the original smooth-obstacle penalty data.
The real integrals are embedded in `ENNReal` by `ENNReal.ofReal`, and the measures
are the regular Riesz representatives of the same original penalty solutions.
-/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_obstacle_source_mass_display_original
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R a r b T : ℝ)
    (hR : 0 < R) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) :
    ∃ u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T,
    ∃ U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ,
    ∃ C_S : ℝ,
    ∃ z : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.Time b T →
      PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
    ∃ G : {N : ℕ // 1 ≤ N} → PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n,
    ∃ μ : {N : ℕ // 1 ≤ N} → Measure (PParabolic.euclideanBall R ×ˢ Ioo b T),
      PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult hn p R a r b T hbt hp ψ u U ∧
      0 ≤ C_S ∧
      (∀ i,
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) (u i) (z i)
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) (G i) ∧
        (∀ᵐ (t : PParabolic.FunctionSpaces.Evolution.Time b T) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z i t) = PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t) ∧
        IsLocallyFiniteMeasure (μ i) ∧ Measure.Regular (μ i) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo b T),
          (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i)
              (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension (G i)) φ.val y ∂volume) =
            ∫ y : PParabolic.euclideanBall R ×ˢ Ioo b T, φ.val y.val ∂(μ i)) ∧
        ENNReal.ofReal
          (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
            ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) =
          (μ i) (Subtype.val ⁻¹' tsupport ψ)) ∧
      (∀ i, (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) =
        ((μ i) (Subtype.val ⁻¹' tsupport ψ)).toReal) ∧
      (∀ i, (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤ C_S) ∧
      (⨆ i : {N : ℕ // 1 ≤ N}, ENNReal.ofReal
        (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
          ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T))) =
        ⨆ i : {N : ℕ // 1 ≤ N}, (μ i) (Subtype.val ⁻¹' tsupport ψ) ∧
      (⨆ i : {N : ℕ // 1 ≤ N}, ENNReal.ofReal
        (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
          ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T))) ≤ ENNReal.ofReal C_S := by
  classical
  obtain ⟨u,U,hOriginal,hQuant⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_obstacle_penalty_sequence_contacts_obstacle_quantitative
      hn p R a r b T hR ha hr hrR hbt hp ψ hψ hcψ hsψ hψbounds
  rcases PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactOriginalResult_unpack hn p R a r b T hbt hp ψ u U hOriginal with
    ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,⟨C_S,hCS,hSourceBounds⟩,_⟩⟩
  rcases PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactQuantitativeClaims_unpack
      hn p R a r b T hbt hp ψ u U hQuant with
    ⟨_,_,_,_,_,_,_,_,hSourceClaims⟩
  have hSourceWitness : ∀ i,
      ∃ (zi : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p
          (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
        (Gi : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
        (μi : Measure (PParabolic.euclideanBall R ×ˢ Ioo b T)),
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) (u i) zi
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) Gi ∧
        (∀ᵐ (t : PParabolic.FunctionSpaces.Evolution.Time b T) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (zi t) = PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t) ∧
        IsLocallyFiniteMeasure μi ∧ Measure.Regular μi ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo b T),
          (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i)
              (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension Gi) φ.val y ∂volume) =
            ∫ y : PParabolic.euclideanBall R ×ˢ Ioo b T, φ.val y.val ∂μi) ∧
        ENNReal.ofReal
          (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
            ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) =
          μi (Subtype.val ⁻¹' tsupport ψ) := by
    intro i
    exact (hSourceClaims i).2
  choose z G μ hSourceData using hSourceWitness
  have hmass : ∀ i : {N : ℕ // 1 ≤ N},
      ENNReal.ofReal
        (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
          ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) =
      (μ i) (Subtype.val ⁻¹' tsupport ψ) := by
    intro i
    exact (hSourceData i).2.2.2.2.2
  have hIntegralNonneg : ∀ i : {N : ℕ // 1 ≤ N},
      0 ≤ ∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T) := by
    intro i
    apply integral_nonneg
    intro y
    exact mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)
  have hRealMass : ∀ i : {N : ℕ // 1 ≤ N},
      (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) =
      ((μ i) (Subtype.val ⁻¹' tsupport ψ)).toReal := by
    intro i
    calc
      _ = (ENNReal.ofReal
          (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
            ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T))).toReal :=
        (ENNReal.toReal_ofReal (hIntegralNonneg i)).symm
      _ = _ := congrArg ENNReal.toReal (hmass i)
  have hrealBound : ∀ i : {N : ℕ // 1 ≤ N},
      (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤ C_S := by
    intro i
    exact (hSourceBounds i).1
  have hmassBound : ∀ i : {N : ℕ // 1 ≤ N},
      (μ i) (Subtype.val ⁻¹' tsupport ψ) ≤ ENNReal.ofReal C_S := by
    intro i
    rw [← hmass i]
    exact ENNReal.ofReal_le_ofReal (hSourceBounds i).1
  have hsupEq :
      (⨆ i : {N : ℕ // 1 ≤ N}, ENNReal.ofReal
        (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
          ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T))) =
      ⨆ i : {N : ℕ // 1 ≤ N}, (μ i) (Subtype.val ⁻¹' tsupport ψ) := by
    apply iSup_congr
    intro i
    exact hmass i
  have hsupBound :
      (⨆ i : {N : ℕ // 1 ≤ N}, (μ i) (Subtype.val ⁻¹' tsupport ψ)) ≤
        ENNReal.ofReal C_S :=
    iSup_le hmassBound
  exact ⟨u,U,C_S,z,G,μ,hOriginal,hCS,hSourceData,hRealMass,hrealBound,
    hsupEq,hsupEq.trans_le hsupBound⟩

end Wiener.Evolution.Penalty
