/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.PenalizationContinuityForWienerCriteria
public import PParabolic.Obstacle.Penalty.Sufficiency.JointRepresentative
public import PParabolic.Obstacle.Penalty.Necessity.SmoothPenaltySourceSupportEquation
public import PParabolic.Obstacle.Penalty.Necessity.ContinuousPenaltySupremum
public import PParabolic.Obstacle.Penalty.Necessity.CompactPotentialPenaltyIdentification
public import PParabolic.Obstacle.Penalty.NecessityPositivePartContinuation
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy.Weak
namespace Wiener.Necessity

private theorem srwf_ae_cylinder_le_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t.val) ≤ w (x,t.val)) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), v z ≤ w z := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hv
  have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hw
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => v (y.1,y.2.val)) (fun y => w (y.1,y.2.val)) hvm hwm hs
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hprod

/-- The original nonnegative positive-part obstacle penalties solve the clipped
problem used to construct the global continuation family. -/
private theorem smooth_obstacle_original_penalty_is_clipped {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R a r b T : ℝ) (hbt : b < T)
    (hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
    (hOriginal : PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult hn p R a r b T hbt hpE ψ u U) :
    ∀ i, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty i.val ψ) (u i) := by
  obtain ⟨hsol,_huniq,hbounds,_hcap,_hprops,_horder,_hcontact,_hrest⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactOriginalResult_unpack hn p R a r b T hbt hpE ψ u U hOriginal
  intro i
  have hneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t x :=
    Eventually.of_forall fun t => (hbounds i (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).mono fun _ h => h.1
  obtain ⟨hinit,z,d,hw⟩ := hsol i
  have hEq : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ q : PParabolic.FunctionSpaces.DirichletSpace hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
      d t q + (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((z t).gradientLp x)) (q.gradientLp x)
        ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) =
      ∫ x, PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty i.val ψ x t (PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t x) *
        (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hpE q) x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) := by
    filter_upwards [hw.2.2.2.2,hneg] with t ht hnonneg
    intro q
    rw [ht q]
    apply integral_congr_ae
    filter_upwards [hnonneg] with x hx
    simp [PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty,max_eq_left hx]
  exact ⟨hinit,z,d,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,hEq⟩
/-- Every finite original penalty path is the corresponding clipped
continuation path, by uniqueness on that horizon. -/
theorem _root_.PParabolic.Obstacle.Internal.Necessity.smooth_obstacle_penalty_path_eq_clipped {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (R a r b T : ℝ)
    (hR : 0 < R) (ha : 0 ≤ a) (hrR : r < R) (hbt : b < T)
    (hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
    (hOriginal : PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult hn p R a r b T hbt hpE ψ u U)
    (i : {N : ℕ // 1 ≤ N}) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty i.val ψ) w) :
    u i = w := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    have ht : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 :=
      (div_lt_iff₀ (by positivity : 0 < (n:ℝ) + 1)).2 (by nlinarith)
    exact ht.trans hp
  have hsψR : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T := by
    intro y hy
    exact ⟨(hsψ hy).1.trans hrR,(hsψ hy).2⟩
  obtain ⟨_hpE,_hg,v,_hv,huniq⟩ := PParabolic.Obstacle.Internal.Evolution.Penalty.exists_unique_penalty_on_horizon n hn p hpc
    R hR b T hbt a ha ψ hψ hcψ hsψR hψbounds i.val i.property T hbt
  have hclip := Wiener.Necessity.smooth_obstacle_original_penalty_is_clipped hn p R a r b T hbt hpE ψ u U hOriginal i
  exact (huniq (u i) hclip).trans (huniq w hw).symm
/-- Continuous space-time representatives sharing almost every spatial
section coincide on the open cylinder. -/
private theorem continuous_cylinder_representatives_eq {n : ℕ} (R b T : ℝ)
    (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : ContinuousOn v (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T))
    (hw : ContinuousOn w (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => w (x,t.val)) :
    EqOn v w (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) := by
  have hQ : IsOpen (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hmeasv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)) := hv.aestronglyMeasurable hQ.measurableSet
  have hmeasw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)) := hw.aestronglyMeasurable hQ.measurableSet
  have hle := srwf_ae_cylinder_le_of_sections (PParabolic.euclideanBall R) b T v w hmeasv hmeasw
    (hs.mono fun _ ht => ht.mono fun _ h => le_of_eq h)
  have hge := srwf_ae_cylinder_le_of_sections (PParabolic.euclideanBall R) b T w v hmeasw hmeasv
    (hs.mono fun _ ht => ht.mono fun _ h => le_of_eq h.symm)
  have hae : v =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)] w := by
    filter_upwards [hle,hge] with z hz hz'
    exact le_antisymm hz hz'
  exact Measure.eqOn_open_of_ae_eq hae hQ hv hw

/-- The finite original continuous penalty representative is the restriction
of the continuous representative of the same clipped path. -/
theorem _root_.PParabolic.Obstacle.Internal.Necessity.smooth_obstacle_penalty_representative_eq {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (R a r b T : ℝ)
    (hR : 0 < R) (ha : 0 ≤ a) (hrR : r < R) (hbt : b < T)
    (hpE : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
    (hOriginal : PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult hn p R a r b T hbt hpE ψ u U)
    (i : {N : ℕ // 1 ≤ N}) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hw : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hpE hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty i.val ψ) w)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hv : ContinuousOn v (closure (PParabolic.euclideanBall R) ×ˢ Icc b T))
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior w t : PParabolic.Space n → ℝ)) :
    EqOn (U i) v (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) := by
  have heq := PParabolic.Obstacle.Internal.Necessity.smooth_obstacle_penalty_path_eq_clipped hn p hp R a r b T hR ha hrR hbt hpE
    ψ hψ hcψ hsψ hψbounds u U hOriginal i w hw
  obtain ⟨_hsol,_huniq,_hbounds,_hcap,hprops,_horder,_hcontact,_hrest⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactOriginalResult_unpack hn p R a r b T hbt hpE ψ u U hOriginal
  have hsub : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T :=
    fun _ hz => ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  have hsubU : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ⊆ {x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T :=
    fun _ hz => ⟨by change PParabolic.spatialLength _ ≤ R; exact le_of_lt hz.1,hz.2.1.le,hz.2.2.le⟩
  have hUcont : ContinuousOn (U i) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) := (hprops i).1.mono hsubU
  have hvcont : ContinuousOn v (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) := hv.mono hsub
  have hsecs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U i (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => v (x,t.val) := by
    filter_upwards [hrep] with t ht
    have hU := (hprops i).2.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    filter_upwards [hU,ht] with x hx hy
    have hx' : U i (x,t.val) = PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t x := by simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior,PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hx
    have hy' : v (x,t.val) = PParabolic.FunctionSpaces.Evolution.HPath.interior w t x := hy
    rw [heq] at hx'
    exact hx'.trans hy'.symm
  exact Wiener.Necessity.continuous_cylinder_representatives_eq R b T (U i) v hUcont hvcont hsecs

end Wiener.Necessity
