/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.ObstacleContact
public import PParabolic.Supersolutions.RieszMeasure.SourceSupport
public import PParabolic.Analysis.TestFunctions.PositiveSmoothFunctionalMeasureProvider
public import PParabolic.Regularity.Evolution.PenaltyEquation
public import PParabolic.Equation.Evolution.Equation
public import PParabolic.Existence.Reaction.SupplementRepresentatives.Compatibility
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Analysis.SmoothCompactCutoff
import Mathlib.Tactic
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

@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp (b T t : ℝ) : ℝ := max b (min t T)

@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension {n : ℕ} (b T : ℝ)
    (ψ U : PParabolic.Space n × ℝ → ℝ) (z : PParabolic.Space n × ℝ) : ℝ :=
  max (ψ z - U (z.1, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T z.2)) 0

@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualSupremum {n : ℕ}
    (b T : ℝ) (ψ U : PParabolic.Space n × ℝ → ℝ) : ℝ :=
  sSup (Set.range (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ U))

@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualL1 {n : ℕ}
    (b T : ℝ) (ψ U : PParabolic.Space n × ℝ → ℝ) : ℝ :=
  ∫ z, |PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ U z| ∂volume

@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactLowerConstant (_n : ℕ) : ℝ := 1/2

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactLowerConstant_pos (n : ℕ) :
    0 < PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactLowerConstant n := by
  norm_num [PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactLowerConstant]

private theorem smoothObstacleTimeClamp_lipschitz (b T : ℝ) :
    LipschitzWith 1 (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T) := by
  have hmin : LipschitzWith 1 (fun t : ℝ => min t T) := by
    simpa using (LipschitzWith.id.min (LipschitzWith.const T))
  have hmax : LipschitzWith 1 (fun t : ℝ => max b (min t T)) := by
    simpa using (LipschitzWith.const b).max hmin
  change LipschitzWith 1 (fun t => max b (min t T))
  exact hmax

private theorem smoothObstacleTimeClamp_mem_Icc {b T t : ℝ} (hbt : b < T) :
    PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T t ∈ Icc b T := by
  constructor
  · exact le_max_left _ _
  · apply max_le
    · linarith
    · exact min_le_right _ _

private theorem smoothObstacleTimeClamp_eq_of_mem_Icc {b T t : ℝ} (ht : t ∈ Icc b T) :
    PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T t = t := by
  simp [PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp, min_eq_left ht.2, max_eq_right ht.1]

private def SmoothObstaclePenaltyContactCore {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R a r b T : ℝ) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T)
    (U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ) : Prop :=
  (∀ i, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
    (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) (u i)) ∧
  (∀ i v, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R)
    hp hbt 0 (fun x t s => (i.val:ℝ)*max (ψ (x,t.val)-s) 0) v → v = u i) ∧
  (∀ i, ContinuousOn (U i) ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      U i (x,t.val) = u i t x) ∧
    (∀ t ∈ Icc b T, ∀ x, R ≤ PParabolic.spatialLength x → U i (x,t) = 0) ∧
    (∀ t ∈ Icc b T, ∀ x, 0 ≤ U i (x,t) ∧ U i (x,t) ≤ a) ∧
    (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x y : PParabolic.Space n,
      |U i (x,t)-U i (y,s)| ≤
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
          PParabolic.spatialLength (x-y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t-s|)) ∧
  ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
    (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
      ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤ C ∧
    (∫ y, max (ψ y-U i y) 0
      ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤ C/(i.val:ℝ)

@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension {n : ℕ} {b T : ℝ} {E : Type*} [Zero E]
    (F : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → E) : PParabolic.Space n × ℝ → E := fun y =>
  if ht : y.2 ∈ Ioo b T then F (y.1, ⟨y.2,ht⟩) else 0

private theorem obstacleContactRepresentative_aesm {n : ℕ} {R b T : ℝ}
    (D : Set (PParabolic.Space n)) (U : PParabolic.Space n × ℝ → ℝ)
    (hU : ContinuousOn U ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T))
    (hD : D = PParabolic.euclideanBall R) :
    AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  let S : Set (PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T) := D ×ˢ Set.univ
  let coord : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Space n × ℝ := fun y => (y.1,y.2.val)
  have hcoord : Continuous coord :=
    Continuous.prodMk continuous_fst (continuous_subtype_val.comp continuous_snd)
  have hmap : Set.MapsTo coord S ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) := by
    intro y hy
    constructor
    · change PParabolic.spatialLength y.1 ≤ R
      have hx : y.1 ∈ D := hy.1
      rw [hD] at hx
      change PParabolic.spatialLength y.1 < R at hx
      exact le_of_lt hx
    · exact ⟨y.2.property.1.le,y.2.property.2.le⟩
  have hcont : ContinuousOn (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U (y.1,y.2.val)) S :=
    hU.comp hcoord.continuousOn hmap
  have hS : MeasurableSet S := by
    change MeasurableSet (D ×ˢ Set.univ)
    rw [hD]
    exact (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet.prod MeasurableSet.univ
  have hmeasure : PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T =
      (volume.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).restrict S := by
    change (volume.restrict D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
    rw [← Measure.prod_restrict (μ := volume) (ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
      (s := D) (t := Set.univ)]
    rw [Measure.restrict_univ]
  rw [hmeasure]
  exact hcont.aestronglyMeasurable hS

private theorem spatialLength_le_sqrt_nat_mul_dist {n : ℕ} (hn : 2 ≤ n)
    (x y : PParabolic.Space n) :
    PParabolic.spatialLength (x-y) ≤ Real.sqrt (n : ℝ) * dist x y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcoord (i : Fin n) : ‖(x-y) i‖ ≤ dist x y := by
    simpa only [dist_eq_norm] using norm_le_pi_norm (x-y) i
  have hsq (i : Fin n) : ((x-y) i)^2 ≤ (dist x y)^2 := by
    have hd : 0 ≤ dist x y := dist_nonneg
    have hs := (sq_le_sq₀ (norm_nonneg ((x-y) i)) hd).2 (hcoord i)
    simpa only [Real.norm_eq_abs, sq_abs] using hs
  have hsum : (∑ i : Fin n, ((x-y) i)^2) ≤ (n : ℝ) * (dist x y)^2 := by
    calc
      _ ≤ ∑ _i : Fin n, (dist x y)^2 := Finset.sum_le_sum fun i _ => hsq i
      _ = (n : ℝ) * (dist x y)^2 := by simp
  rw [PParabolic.spatialLength]
  calc
    Real.sqrt (∑ i : Fin n, ((x-y) i)^2) ≤ Real.sqrt ((n : ℝ) * (dist x y)^2) :=
      Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (n : ℝ) * dist x y := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n),
        Real.sqrt_sq (show 0 ≤ dist x y from dist_nonneg)]

private theorem smoothObstacleResidualSequence_lipschitz {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (a r R b T : ℝ) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    {u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T}
    {U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ}
    (hcore : SmoothObstaclePenaltyContactCore hn p R a r b T hbt hp ψ u U) :
    ∃ L : ℝ≥0, ∀ i,
      LipschitzWith L (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i)) := by
  classical
  obtain ⟨_, _, hprops, _⟩ := hcore
  have hψC1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  obtain ⟨Lψ,hLψ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (n := 1)
    hcψ hψC1 one_ne_zero
  let Lx : ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R
  let Lt : ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ
  let KU : ℝ := |Lx| * Real.sqrt (n:ℝ) + |Lt|
  let KUnn : ℝ≥0 := KU.toNNReal
  have hKUnonneg : 0 ≤ KU := by dsimp [KU]; positivity
  have hKUcast : (KUnn:ℝ) = KU := Real.coe_toNNReal KU hKUnonneg
  refine ⟨Lψ + KUnn, ?_⟩
  intro i
  let Uc : PParabolic.Space n × ℝ → ℝ := fun z => U i (z.1, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T z.2)
  have hUclamp : LipschitzWith KUnn Uc := by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    rcases z with ⟨x,t⟩
    rcases w with ⟨y,s⟩
    have ht := smoothObstacleTimeClamp_mem_Icc (b:=b) (T:=T) (t:=t) hbt
    have hs := smoothObstacleTimeClamp_mem_Icc (b:=b) (T:=T) (t:=s) hbt
    have hbase := (hprops i).2.2.2.2
      (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T s) hs
      (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T t) ht x y
    have hspace := spatialLength_le_sqrt_nat_mul_dist hn x y
    have hspace' : PParabolic.spatialLength (x-y) ≤ Real.sqrt (n:ℝ) * dist (x,t) (y,s) := by
      calc
        _ ≤ Real.sqrt (n:ℝ) * dist x y := hspace
        _ ≤ Real.sqrt (n:ℝ) * dist (x,t) (y,s) := by
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          simp [Prod.dist_eq]
    have htime' : |PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T t-PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T s| ≤
        dist (x,t) (y,s) := by
      have hclamp := (smoothObstacleTimeClamp_lipschitz b T).dist_le_mul t s
      have htime : dist (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T t)
          (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T s) ≤ dist t s := by
        simpa using hclamp
      calc
        _ = dist (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T t)
            (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T s) := by rw [Real.dist_eq]
        _ ≤ dist t s := htime
        _ ≤ dist (x,t) (y,s) := by simp [Prod.dist_eq]
    have hspaceTerm : Lx * PParabolic.spatialLength (x-y) ≤
        |Lx| * Real.sqrt (n:ℝ) * dist (x,t) (y,s) := by
      calc
        _ ≤ |Lx| * PParabolic.spatialLength (x-y) :=
          mul_le_mul_of_nonneg_right (le_abs_self Lx) (by
            rw [PParabolic.Analysis.spatialLength_eq_norm]
            exact norm_nonneg _)
        _ ≤ |Lx| * (Real.sqrt (n:ℝ) * dist (x,t) (y,s)) :=
          mul_le_mul_of_nonneg_left hspace' (abs_nonneg Lx)
        _ = _ := by ring
    have htimeTerm : Lt * |PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T t-PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T s| ≤
        |Lt| * dist (x,t) (y,s) := by
      calc
        _ ≤ |Lt| * |PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T t-PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T s| :=
          mul_le_mul_of_nonneg_right (le_abs_self Lt) (abs_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left htime' (abs_nonneg Lt)
    have hbound : |Uc (x,t)-Uc (y,s)| ≤ KU * dist (x,t) (y,s) := by
      dsimp [Uc]
      calc
        _ ≤ Lx * PParabolic.spatialLength (x-y) + Lt *
            |PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T t-PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T s| := hbase
        _ ≤ KU * dist (x,t) (y,s) := by
          dsimp [KU]
          calc
            _ ≤ |Lx| * Real.sqrt (n:ℝ) * dist (x,t) (y,s) +
                |Lt| * dist (x,t) (y,s) := add_le_add hspaceTerm htimeTerm
            _ = _ := by ring
    simpa only [Real.dist_eq, hKUcast] using hbound
  have hψsub : LipschitzWith Lψ (fun z => ψ z) := hLψ
  have hres := hψsub.sub hUclamp
  have hmax := hres.max (LipschitzWith.const (0:ℝ))
  have hLnonneg : 0 ≤ (Lψ + KUnn : ℝ≥0) := by positivity
  have hmax' : LipschitzWith (Lψ + KUnn)
      (fun z => max (ψ z - U i (z.1, max b (min z.2 T))) 0) := by
    simpa [max_eq_left hLnonneg, Uc, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp] using hmax
  change LipschitzWith (Lψ + KUnn)
    (fun z => max (ψ z - U i (z.1, max b (min z.2 T))) 0)
  exact hmax'

private theorem smoothObstacleResidualZeroOutsideSupport {n : ℕ}
    (b T : ℝ) (hbt : b < T) (ψ U : PParabolic.Space n × ℝ → ℝ)
    (hU : ∀ t ∈ Icc b T, ∀ x, 0 ≤ U (x,t))
    (z : PParabolic.Space n × ℝ) (hz : z ∉ tsupport ψ) :
    PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ U z = 0 := by
  have hψz : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz
  have ht : PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T z.2 ∈ Icc b T := by
    exact smoothObstacleTimeClamp_mem_Icc hbt
  have hUz : 0 ≤ U (z.1, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeClamp b T z.2) := hU _ ht _
  rw [PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension, hψz]
  exact max_eq_right (by linarith)

private theorem smoothObstacleResidualSequence_compactSupport {n : ℕ}
    (b T : ℝ) (hbt : b < T) (ψ : PParabolic.Space n × ℝ → ℝ) (hcψ : HasCompactSupport ψ)
    {U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ}
    (hcore : ∀ i, ∀ t ∈ Icc b T, ∀ x, 0 ≤ U i (x,t)) :
    ∀ i, HasCompactSupport (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i)) := by
  intro i
  have hnonzero : ∀ z,
      PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i) z ≠ 0 → z ∈ tsupport ψ := by
    intro z hne
    by_contra hz
    have hzero := smoothObstacleResidualZeroOutsideSupport b T hbt ψ (U i) (hcore i) z hz
    exact hne hzero
  have hts : tsupport (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i)) ⊆ tsupport ψ := by
    change closure {z | PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i) z ≠ 0} ⊆ tsupport ψ
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    exact hnonzero z hz
  exact hcψ.isCompact.of_isClosed_subset (isClosed_tsupport _) hts

private theorem smoothObstacleResidualZero_of_L_eq_zero {n : ℕ}
    (b T : ℝ) (hbt : b < T) (ψ U : PParabolic.Space n × ℝ → ℝ)
    (hU : ∀ t ∈ Icc b T, ∀ x, 0 ≤ U (x,t))
    (hψsupport : tsupport ψ ⊆ (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo b T)
    (L : ℝ≥0) (hL : L = 0)
    (hLip : LipschitzWith L (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ U)) :
    ∀ z, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ U z = 0 := by
  let z₀ : PParabolic.Space n × ℝ := (0, T+1)
  have hz₀ : z₀ ∉ tsupport ψ := by
    intro hz
    have ht := (hψsupport hz).2
    norm_num [z₀] at ht
  have hzero₀ := smoothObstacleResidualZeroOutsideSupport b T hbt ψ U hU z₀ hz₀
  intro z
  have hdist := hLip.dist_le_mul z z₀
  have hLreal : (L:ℝ) = 0 := by exact_mod_cast hL
  rw [hLreal, zero_mul] at hdist
  have hdist₀ : dist
      (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ U z)
      (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ U z₀) = 0 :=
    le_antisymm hdist dist_nonneg
  have heq := dist_eq_zero.mp hdist₀
  simpa [hzero₀] using heq

private theorem smoothObstacleResidualFullIntegral_eq_cylinder {n : ℕ}
    (b T R r : ℝ) (hbt : b < T) (hrR : r < R)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    {U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ}
    (hU : ∀ i, ∀ t ∈ Icc b T, ∀ x, 0 ≤ U i (x,t)) :
    ∀ i, (∫ z, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i) z ∂volume) =
      ∫ y, max (ψ y-U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T) := by
  intro i
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo b T
  let f : PParabolic.Space n × ℝ → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i)
  have hψΩ : tsupport ψ ⊆ Ω := by
    intro z hz
    rcases hsψ hz with ⟨hx,ht⟩
    change PParabolic.spatialLength z.1 < r at hx
    exact ⟨(lt_trans hx hrR), ht⟩
  have hzeroOutside : ∀ z, z ∉ Ω → f z = 0 := by
    intro z hz
    have hzψ : z ∉ tsupport ψ := fun h => hz (hψΩ h)
    exact smoothObstacleResidualZeroOutsideSupport b T hbt ψ (U i) (hU i) z hzψ
  have hΩmeas : MeasurableSet Ω :=
    (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo |>.measurableSet
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzeroOutside]
  change (∫ z in Ω, f z ∂volume) =
    ∫ y in Ω, max (ψ y-U i y) 0 ∂volume
  apply setIntegral_congr_ae
  · exact hΩmeas
  · filter_upwards [] with y hy
    have htIcc : y.2 ∈ Icc b T := ⟨le_of_lt hy.2.1, le_of_lt hy.2.2⟩
    simp [f, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension,
      smoothObstacleTimeClamp_eq_of_mem_Icc htIcc]

private theorem smoothObstacleResidualSupremum_attained_of_pos {n : ℕ}
    (f : PParabolic.Space n × ℝ → ℝ) (hcomp : HasCompactSupport f)
    (hcont : Continuous f) (hnonneg : ∀ z, 0 ≤ f z)
    (hm : 0 < sSup (Set.range f)) :
    ∃ z, f z = sSup (Set.range f) := by
  classical
  have hImageCompact : IsCompact (f '' tsupport f) := hcomp.isCompact.image hcont
  obtain ⟨B,hB⟩ := hImageCompact.bddAbove
  have hRangeBounded : BddAbove (Set.range f) := by
    refine ⟨max B 0,?_⟩
    rintro y ⟨z,rfl⟩
    by_cases hz : z ∈ tsupport f
    · exact (hB ⟨z,hz,rfl⟩).trans (le_max_left B 0)
    · rw [image_eq_zero_of_notMem_tsupport hz]
      exact le_max_right _ _
  have hRangeNonempty : (Set.range f).Nonempty := ⟨f (0,0), ⟨(0,0),rfl⟩⟩
  have hKne : (tsupport f).Nonempty := by
    by_contra hK
    have hKempty : tsupport f = ∅ := Set.not_nonempty_iff_eq_empty.mp hK
    have hzero : ∀ z, f z = 0 := by
      intro z
      apply image_eq_zero_of_notMem_tsupport
      simp [hKempty]
    have hsup : sSup (Set.range f) ≤ 0 :=
      csSup_le hRangeNonempty (by
        rintro y ⟨z,rfl⟩
        rw [hzero z])
    exact not_lt_of_ge hsup hm
  obtain ⟨z₀,hz₀,hmax⟩ := hcomp.isCompact.exists_isMaxOn hKne hcont.continuousOn
  have hupper : ∀ z, f z ≤ f z₀ := by
    intro z
    by_cases hz : z ∈ tsupport f
    · exact hmax hz
    · rw [image_eq_zero_of_notMem_tsupport hz]
      exact hnonneg z₀
  have hsup_le : sSup (Set.range f) ≤ f z₀ :=
    csSup_le hRangeNonempty (by rintro y ⟨z,rfl⟩; exact hupper z)
  have hle_sup : f z₀ ≤ sSup (Set.range f) :=
    le_csSup hRangeBounded ⟨z₀,rfl⟩
  exact ⟨z₀, le_antisymm hle_sup hsup_le⟩

private theorem smoothObstacleResidualL1_eq_integral {n : ℕ}
    (b T : ℝ) (ψ U : PParabolic.Space n × ℝ → ℝ) :
    PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualL1 b T ψ U =
      ∫ z, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ U z ∂volume := by
  rw [PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualL1]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [abs_of_nonneg (le_max_right _ _)]

private theorem smoothObstacleProductBallVolume {n : ℕ}
    (x : PParabolic.Space n) (t ρ : ℝ) (hρ : 0 < ρ) :
    volume (Metric.ball (x,t) ρ : Set (PParabolic.Space n × ℝ)) =
      ENNReal.ofReal ((2*ρ)^(n+1)) := by
  have hset : Metric.ball (x,t) ρ = Metric.ball x ρ ×ˢ Metric.ball t ρ := by
    ext y
    simp [Metric.mem_ball, Prod.dist_eq, Set.mem_prod]
  rw [hset, Measure.volume_eq_prod (PParabolic.Space n) ℝ, Measure.prod_prod,
    Real.volume_pi_ball x hρ, Real.volume_ball t ρ]
  simp only [Fintype.card_fin]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2*ρ)^n), pow_succ]

private theorem smoothObstacleLipschitz_compact_lower_bound {n : ℕ}
    (f : PParabolic.Space n × ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (hLip : LipschitzWith L.toNNReal f) (hcompact : HasCompactSupport f)
    (hnonneg : ∀ z, 0 ≤ f z) (m : ℝ) (hm : 0 < m)
    (hmax : ∃ z, f z = m) :
    (1/2 : ℝ) * L⁻¹^(n+1) * m^(n+2) ≤ ∫ z, f z ∂volume := by
  classical
  obtain ⟨z₀,hz₀⟩ := hmax
  let ρ : ℝ := m/(2*L)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  let B : Set (PParabolic.Space n × ℝ) := Metric.ball z₀ ρ
  have hvol : volume B = ENNReal.ofReal ((2*ρ)^(n+1)) := by
    rcases z₀ with ⟨x₀,t₀⟩
    exact smoothObstacleProductBallVolume x₀ t₀ ρ hρ
  have hpoint : ∀ z ∈ B, m/2 ≤ f z := by
    intro z hz
    have hdist : dist z z₀ < ρ := Metric.mem_ball.mp hz
    have hLip' := hLip.dist_le_mul z z₀
    have habs : |f z-m| ≤ (L:ℝ)*dist z z₀ := by
      have hcoeff : (L.toNNReal:ℝ) = L := Real.coe_toNNReal L hL.le
      simpa [hz₀, Real.dist_eq, hcoeff] using hLip'
    have hstrict : (L:ℝ)*dist z z₀ < m/2 := by
      dsimp [ρ] at hdist
      calc
        (L:ℝ)*dist z z₀ < (L:ℝ)*(m/(2*L)) := mul_lt_mul_of_pos_left hdist hL
        _ = m/2 := by field_simp [ne_of_gt hL]
    have hlow : m - f z ≤ |f z-m| := by
      simpa only [abs_sub_comm] using le_abs_self (m-f z)
    linarith
  have hfint : Integrable f volume := hLip.continuous.integrable_of_hasCompactSupport hcompact
  have hballInt : IntegrableOn f B volume := hfint.integrableOn
  have hconstInt : IntegrableOn (fun _ : PParabolic.Space n × ℝ => m/2) B volume := by
    refine integrableOn_const ?_ ?_
    · rw [hvol]
      exact ENNReal.ofReal_ne_top
    · simp
  have hballLower : (∫ z in B, (m/2:ℝ) ∂volume) ≤ ∫ z in B, f z ∂volume := by
    apply setIntegral_mono_on hconstInt hballInt measurableSet_ball
    intro z hz
    exact hpoint z hz
  have hconstIntegral : (∫ z in B, (m/2:ℝ) ∂volume) = (m/2)*(2*ρ)^(n+1) := by
    rw [integral_const]
    simp only [measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
    rw [hvol, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hballTotal : (∫ z in B, f z ∂volume) ≤ ∫ z, f z ∂volume := by
    have hmono : (∫ z in B, f z ∂volume) ≤ ∫ z in Set.univ, f z ∂volume := by
      apply setIntegral_mono_set (s := B) (t := Set.univ) hfint.integrableOn
      · exact Eventually.of_forall hnonneg
      · exact Eventually.of_forall fun z _ => Set.mem_univ z
    simpa using hmono
  have hradius : 2*ρ = m/L := by
    dsimp [ρ]
    field_simp
  have hdivpow : (m/L)^(n+1) = m^(n+1)*L⁻¹^(n+1) := by
    rw [div_eq_mul_inv, mul_pow]
  calc
    (1/2:ℝ)*L⁻¹^(n+1)*m^(n+2) = (m/2)*(2*ρ)^(n+1) := by
      rw [hradius, hdivpow, show n+2=(n+1)+1 by omega, pow_succ]
      ring
    _ = ∫ z in B, (m/2:ℝ) ∂volume := hconstIntegral.symm
    _ ≤ ∫ z in B, f z ∂volume := hballLower
    _ ≤ ∫ z, f z ∂volume := hballTotal

private theorem smoothObstacleResidualQuantitative_of_core {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (R a r b T : ℝ) (hbt : b < T)
    (hrR : r < R) (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    {u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T}
    {U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ}
    (hcore : SmoothObstaclePenaltyContactCore hn p R a r b T hbt hp ψ u U) :
    ∃ L : ℝ≥0, ∃ C : ℝ,
      (∀ i, LipschitzWith L (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i))) ∧
      (∀ i, HasCompactSupport (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i))) ∧
      (∀ i, (∫ z, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i) z ∂volume) =
        ∫ y, max (ψ y-U i y) 0
          ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ∧
      (L = 0 → ∀ i z,
        PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i) z = 0) ∧
      0 ≤ C ∧ ∀ i,
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactLowerConstant n) * ((L:ℝ)⁻¹)^(n+1) *
            (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualSupremum b T ψ (U i))^(n+2) ≤
          PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualL1 b T ψ (U i) ∧
        PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualL1 b T ψ (U i) ≤ C/(i.val:ℝ) := by
  classical
  obtain ⟨L,hLip⟩ := smoothObstacleResidualSequence_lipschitz hn p a r R b T hbt hp ψ hψ hcψ hcore
  obtain ⟨C,hC,hAll⟩ := hcore.2.2.2
  have hprops := hcore.2.2.1
  have hU : ∀ i, ∀ t ∈ Icc b T, ∀ x, 0 ≤ U i (x,t) := by
    intro i t ht x
    exact ((hprops i).2.2.2.1 t ht x).1
  have hcompact := smoothObstacleResidualSequence_compactSupport b T hbt ψ hcψ hU
  have hfull := smoothObstacleResidualFullIntegral_eq_cylinder b T R r hbt hrR ψ hsψ hU
  have hψtime : tsupport ψ ⊆ (Set.univ : Set (PParabolic.Space n)) ×ˢ Ioo b T := by
    intro z hz
    exact ⟨Set.mem_univ _, (hsψ hz).2⟩
  have hzero (hL : L = 0) (i : {N : ℕ // 1 ≤ N}) (z : PParabolic.Space n × ℝ) :
      PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i) z = 0 :=
    smoothObstacleResidualZero_of_L_eq_zero b T hbt ψ (U i) (hU i) hψtime L hL (hLip i) z
  refine ⟨L, C, hLip, hcompact, hfull, ?_, hC, ?_⟩
  · intro hL i z
    exact hzero hL i z
  · intro i
    let f : PParabolic.Space n × ℝ → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i)
    let m : ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualSupremum b T ψ (U i)
    have hnonneg : ∀ z, 0 ≤ f z := fun z => le_max_right _ _
    have hL1 := smoothObstacleResidualL1_eq_integral b T ψ (U i)
    have hL1nonneg : 0 ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualL1 b T ψ (U i) := by
      unfold PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualL1
      apply integral_nonneg
      intro z
      exact abs_nonneg _
    have hupper : PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualL1 b T ψ (U i) ≤ C/(i.val:ℝ) := by
      calc
        PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualL1 b T ψ (U i) = ∫ z, f z ∂volume := hL1
        _ = ∫ y, max (ψ y-U i y) 0
            ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T) := hfull i
        _ ≤ C/(i.val:ℝ) := (hAll i).2
    have hlower : (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactLowerConstant n) * ((L:ℝ)⁻¹)^(n+1) * m^(n+2) ≤
        PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualL1 b T ψ (U i) := by
      by_cases hL : L = 0
      · have hm : m = 0 := by
          have hzeroFun : PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i) = fun _ => 0 :=
            funext (hzero hL i)
          simp [m, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualSupremum, hzeroFun]
        simpa [hm] using hL1nonneg
      · have hLpos : 0 < (L:ℝ) := by
          have hLrealNe : (L:ℝ) ≠ 0 := by exact_mod_cast hL
          exact lt_of_le_of_ne (by positivity) (Ne.symm hLrealNe)
        have hmnonneg : 0 ≤ m := by
          have hImageCompact : IsCompact (f '' tsupport f) :=
            (hcompact i).isCompact.image (hLip i).continuous
          obtain ⟨B,hB⟩ := hImageCompact.bddAbove
          have hRangeBounded : BddAbove (Set.range f) := by
            refine ⟨max B 0,?_⟩
            rintro y ⟨z,rfl⟩
            by_cases hz : z ∈ tsupport f
            · exact (hB ⟨z,hz,rfl⟩).trans (le_max_left _ _)
            · rw [image_eq_zero_of_notMem_tsupport hz]
              exact le_max_right _ _
          have hmem : f (0,0) ∈ Set.range f := ⟨(0,0),rfl⟩
          exact (hnonneg (0,0)).trans (le_csSup hRangeBounded hmem)
        by_cases hmzero : m = 0
        · simpa [hmzero] using hL1nonneg
        · have hmpos : 0 < m := lt_of_le_of_ne hmnonneg (Ne.symm hmzero)
          have hmposRange : 0 < sSup (Set.range f) := by
            simpa [m, f, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualSupremum] using hmpos
          have hmax := smoothObstacleResidualSupremum_attained_of_pos f
            (hcompact i) (hLip i).continuous hnonneg hmposRange
          obtain ⟨z₀,hz₀⟩ := hmax
          have hz₀m : f z₀ = m := by
            simpa [m, f, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualSupremum] using hz₀
          have hLipReal : LipschitzWith ((L:ℝ).toNNReal) f := by
            simpa using hLip i
          have hlow := smoothObstacleLipschitz_compact_lower_bound f (L:ℝ) hLpos
            hLipReal (hcompact i) hnonneg m hmpos ⟨z₀,hz₀m⟩
          rw [hL1]
          simpa [PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactLowerConstant, m, f] using hlow
    exact ⟨hlower, hupper⟩

private theorem smoothObstaclePenaltySourceMeasure_original {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (R a r b T : ℝ) (hR : 0 < R)
    (ha : 0 ≤ a) (_hr : 0 < r) (hrR : r < R) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    {u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T}
    {U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ}
    (hcore : SmoothObstaclePenaltyContactCore hn p R a r b T hbt hp ψ u U)
    {L : ℝ≥0}
    (hLip : ∀ i, LipschitzWith L (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i)))
    (hcompact : ∀ i, HasCompactSupport (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i)))
    (i : {N : ℕ // 1 ≤ N}) :
    ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R))
      (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n) (μ : Measure (PParabolic.euclideanBall R ×ˢ Ioo b T)),
      PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
        (u i) z (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t) = PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t) ∧
      IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo b T),
        (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T,
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i)
            (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G) φ.val y ∂volume) =
          ∫ y : PParabolic.euclideanBall R ×ˢ Ioo b T, φ.val y.val ∂μ) ∧
      ENNReal.ofReal
        (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
          ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) =
        μ (Subtype.val ⁻¹' tsupport ψ) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall R ×ˢ Ioo b T
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hΩmeas : MeasurableSet Ω := hΩ.measurableSet
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict Ω := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hSΩ : tsupport ψ ⊆ Ω := by
    intro y hy
    rcases hsψ hy with ⟨hx,ht⟩
    change PParabolic.spatialLength y.1 < r at hx
    exact ⟨lt_trans hx hrR,ht⟩
  obtain ⟨v,z,d,U0,G0,hinit,hw,hrep0,_henergy,_hpathbounds,hsource⟩ :=
    PParabolic.Regularity.Internal.Evolution.exists_penalty_energy_solution n hn p hp R hR b T hbt a ha
      i.val i.property ψ hψ hcψ (fun y hy => by
        have h := hSΩ hy
        exact ⟨h.1,h.2⟩) hψbounds
  have hsol0 : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
      (fun x t s => (i.val:ℝ) * max (ψ (x,t.val)-s) 0) v :=
    ⟨hinit,z,d,hw⟩
  have hv : v = u i := hcore.2.1 i v hsol0
  subst v
  have hprops := hcore.2.2.1
  have hUIaesm : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    obstacleContactRepresentative_aesm D (U i) (hprops i).1 rfl
  have hUIshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => U i (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t) := by
    filter_upwards with t
    have h := (hprops i).2.1 (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    filter_upwards [h] with x hx
    simpa only [PParabolic.FunctionSpaces.Evolution.HPath.interior, PParabolic.FunctionSpaces.Evolution.Time.toClosed] using hx
  have hrepUI : PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) (u i) z
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) G0 := by
    refine ⟨hUIaesm,hrep0.2.1,?_⟩
    filter_upwards [hrep0.2.2,hUIshare] with t ht hi
    exact ⟨hi,ht.2⟩
  have hsame := PParabolic.Existence.Internal.Evolution.SupplementRepresentatives.supplied_pairs_transfer
    (u i) z U0 (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) G0 G0 hrep0 hrepUI
  have hsameSub : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
      U0 y = U i (y.1,y.2.val) := by
    filter_upwards [hsame.1] with y hy
    exact hy
  let f : PParabolic.Space n × ℝ → ℝ := PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i)
  let q : PParabolic.Space n × ℝ → ℝ := fun y => (i.val:ℝ) * f y
  let Tfun : PParabolic.Analysis.smoothTestSubmodule Ω →ₗ[ℝ] ℝ := by
    let hqint : Integrable q volume := by
      have hfint : Integrable f volume :=
        (hLip i).continuous.integrable_of_hasCompactSupport (hcompact i)
      simpa only [q] using hfint.const_mul (i.val:ℝ)
    have htestint (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
        Integrable (fun y => q y * φ.val y) volume := by
      obtain ⟨M,hM⟩ := φ.property.2.1.exists_bound_of_continuous φ.property.1.continuous
      simpa only [mul_comm] using hqint.bdd_mul φ.property.1.continuous.aestronglyMeasurable
        (Eventually.of_forall fun y => (hM y).trans (le_max_left M 0))
    exact
      { toFun := fun φ => ∫ y, q y * φ.val y ∂volume
        map_add' := by
          intro φ θ
          change (∫ y, q y * (φ.val y + θ.val y) ∂volume) =
            (∫ y, q y * φ.val y ∂volume) + (∫ y, q y * θ.val y ∂volume)
          calc
            _ = ∫ y, q y * φ.val y + q y * θ.val y ∂volume := by
              apply integral_congr_ae
              filter_upwards [] with y
              ring
            _ = _ := integral_add (htestint φ) (htestint θ)
        map_smul' := by
          intro c φ
          change (∫ y, q y * (c * φ.val y) ∂volume) =
            c * (∫ y, q y * φ.val y ∂volume)
          calc
            _ = ∫ y, c * (q y * φ.val y) ∂volume := by
              apply integral_congr_ae
              filter_upwards [] with y
              ring
            _ = _ := integral_const_mul c _ }
  have hTpos : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      (∀ y : PParabolic.Space n × ℝ, 0 ≤ φ.val y) → 0 ≤ Tfun φ := by
    intro φ hφ
    change 0 ≤ ∫ y, q y * φ.val y ∂volume
    apply integral_nonneg
    intro y
    dsimp [q,f]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _)) (hφ y)
  obtain ⟨μ,hμ,_huniq⟩ :=
    PParabolic.Analysis.Internal.PotentialTheory.PositiveSmoothFunctionalMeasureProvider.existsUnique_regularMeasure_of_positive_smoothTest
      n hn Ω hΩ Tfun hTpos
  let Graw : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G0
  have hUrange : ∀ t ∈ Icc b T, ∀ x, 0 ≤ U i (x,t) := by
    intro t ht x
    exact ((hprops i).2.2.2.1 t ht x).1
  have hUtime : ∀ y ∉ Ω, q y = 0 := by
    intro y hy
    have hyS : y ∉ tsupport ψ := fun h => hy (hSΩ h)
    have hz := smoothObstacleResidualZeroOutsideSupport b T hbt ψ (U i) (hUrange) y hyS
    simp [q,f,hz]
  have hqOn : ∀ y ∈ Ω, q y =
      (i.val:ℝ) * max (ψ y-U i y) 0 := by
    intro y hy
    have htIcc : y.2 ∈ Icc b T := ⟨le_of_lt hy.2.1,le_of_lt hy.2.2⟩
    simp [q,f,PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension,
      smoothObstacleTimeClamp_eq_of_mem_Icc htIcc]
  have hsourceWeak (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i) Graw φ.val y ∂volume) =
      Tfun φ := by
    have hsrc := hsource φ.val φ.property.1 φ.property.2.1 φ.property.2.2
    have hsrcEq := hsrc.2.2
    have hsrcUi :
        (∫ y, -U i (y.1,y.2.val) * fderiv ℝ φ.val (y.1,y.2.val) (0,1) +
          inner ℝ (PParabolic.Equation.pFlux p (G0 y))
            (PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ φ.val (y.1,y.2.val) (Pi.single j 1,0)))
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) =
        ∫ y, (i.val:ℝ) * max (ψ (y.1,y.2.val)-U i (y.1,y.2.val)) 0 *
          φ.val (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
      calc
        _ = ∫ y, -U0 y * fderiv ℝ φ.val (y.1,y.2.val) (0,1) +
            inner ℝ (PParabolic.Equation.pFlux p (G0 y))
              (PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ φ.val (y.1,y.2.val) (Pi.single j 1,0)))
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
              apply integral_congr_ae
              filter_upwards [hsameSub] with y hy
              rw [hy]
        _ = ∫ y, (i.val:ℝ) * max (ψ (y.1,y.2.val)-U0 y) 0 *
            φ.val (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := hsrcEq
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [hsameSub] with y hy
          rw [hy]
    calc
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i) Graw φ.val y
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T := by rw [← hmeasure]
      _ = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i) Graw φ.val
          (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
            symm
            exact PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T
              (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i) Graw φ.val)
      _ = ∫ y, -U i (y.1,y.2.val) * fderiv ℝ φ.val (y.1,y.2.val) (0,1) +
          inner ℝ (PParabolic.Equation.pFlux p (G0 y))
            (PParabolic.HilbertVec.ofVec (fun j => fderiv ℝ φ.val (y.1,y.2.val) (Pi.single j 1,0)))
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
            apply integral_congr_ae
            filter_upwards [] with y
            simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,
              PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,
              PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension, Graw, PParabolic.FunctionSpaces.Internal.basisVec]
      _ = _ := hsrcUi
      _ = ∫ y, q (y.1,y.2.val) * φ.val (y.1,y.2.val)
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T := by
            apply integral_congr_ae
            filter_upwards [] with y
            simp [q,f,PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension,
              smoothObstacleTimeClamp_eq_of_mem_Icc
                ⟨y.2.property.1.le,y.2.property.2.le⟩]
      _ = ∫ y, q y * φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T :=
            PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D b T
              (fun y => q y * φ.val y)
      _ = ∫ y, q y * φ.val y ∂volume := by
            rw [hmeasure]
            exact setIntegral_eq_integral_of_forall_compl_eq_zero
              (f := fun y => q y * φ.val y) (s := Ω)
              (fun y hy => by simp [hUtime y hy])
      _ = Tfun φ := rfl
  have hrepresentation (φ : PParabolic.Analysis.smoothTestSubmodule Ω) :
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i) Graw φ.val y ∂volume) =
        ∫ y : Ω, φ.val y.val ∂μ := by
    calc
      _ = Tfun φ := hsourceWeak φ
      _ = _ := hμ.2.2 φ
  have hoff : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
      tsupport φ.val ⊆ Ω \ tsupport ψ →
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i) Graw φ.val y ∂volume) = 0 := by
    intro φ hφ
    rw [hrepresentation φ]
    have hTzero : Tfun φ = 0 := by
      change (∫ y, q y * φ.val y ∂volume) = 0
      apply integral_eq_zero_of_ae
      filter_upwards [] with y
      by_cases hyS : y ∈ tsupport ψ
      · have hyφ : φ.val y = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hyφ
          exact (hφ hyφ).2 hyS
        simp [hyφ]
      · have hyzero := smoothObstacleResidualZeroOutsideSupport b T hbt ψ (U i) hUrange y hyS
        simp [q,f,hyzero]
    calc
      (∫ y : Ω, φ.val y.val ∂μ) = Tfun φ := (hμ.2.2 φ).symm
      _ = 0 := hTzero
  have hμsupport := @PParabolic.Supersolutions.Internal.PotentialTheory.support_of_off_source_weak_equation
    n p hn Ω hΩ (U i) Graw μ hμ.1 hμ.2.1 hrepresentation
    (tsupport ψ) (isClosed_tsupport _) hoff
  let E : Set Ω := Subtype.val ⁻¹' tsupport ψ
  have hEmeas : MeasurableSet E := by
    change MeasurableSet (Subtype.val ⁻¹' tsupport ψ)
    exact (isClosed_tsupport ψ).measurableSet.preimage measurable_subtype_coe
  let fS : tsupport ψ → Ω := fun y => ⟨y.val,hSΩ y.property⟩
  have hfS : Continuous fS := continuous_subtype_val.subtype_mk _
  have hrangeS : Set.range fS = E := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact z.property
    · intro hy
      refine ⟨⟨y.val,hy⟩,?_⟩
      apply Subtype.ext
      rfl
  have hEcompact : IsCompact E := by
    rw [← hrangeS]
    exact @isCompact_range (tsupport ψ) Ω _ _
      (isCompact_iff_compactSpace.mp hcψ.isCompact) fS hfS
  have hEfinite : μ E ≠ ⊤ :=
    ne_of_lt (@PParabolic.Analysis.Internal.PotentialTheory.compact_measure_lt_top n Ω μ hμ.1 E hEcompact)
  obtain ⟨χ,hχcont,hχc,hχΩ,hχ01,hχK⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcψ.isCompact hΩ hSΩ
  let χtest : PParabolic.Analysis.smoothTestSubmodule Ω := ⟨χ,hχcont,hχc,hχΩ⟩
  have hχAE : (fun y : Ω => χtest.val y.val) =ᵐ[μ]
      E.indicator (fun _ : Ω => (1:ℝ)) := by
    have hsupportAE : ∀ᵐ y : Ω ∂μ, y ∈ μ.support :=
      @Measure.support_mem_ae_of_regular Ω inferInstance inferInstance μ hμ.2.1
    filter_upwards [hsupportAE] with y hy
    have hys := hμsupport hy
    have hEy : y ∈ E := hys
    rw [Set.indicator_of_mem hEy]
    exact hχK.self_of_nhdsSet y.val hys
  have hχMass : (∫ y : Ω, χtest.val y.val ∂μ) = (μ E).toReal := by
    calc
      _ = ∫ y : Ω, E.indicator (fun _ : Ω => (1:ℝ)) y ∂μ := integral_congr_ae hχAE
      _ = (μ E).toReal := by
        rw [integral_indicator hEmeas, integral_const]
        simp [Measure.real, Measure.restrict_apply]
  have hsourceCut :
      (∫ y in Ω, q y * χ y ∂volume) = ∫ y in Ω, q y ∂volume := by
    apply setIntegral_congr_ae
    · exact hΩmeas
    · filter_upwards [] with y hy
      by_cases hys : y ∈ tsupport ψ
      · rw [hχK.self_of_nhdsSet y hys]
        simp
      · have hz := smoothObstacleResidualZeroOutsideSupport b T hbt ψ (U i) hUrange y hys
        simp [q,f,hz]
  have hsourceFull : (∫ y in Ω, q y ∂volume) = ∫ y, q y ∂volume :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hUtime
  have hTchi : Tfun χtest = ∫ y : Ω, χtest.val y.val ∂μ := hμ.2.2 χtest
  have hsourceReal :
      (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0 ∂volume.restrict Ω) = (μ E).toReal := by
    calc
      _ = ∫ y in Ω, q y ∂volume := by
        apply setIntegral_congr_ae
        · exact hΩmeas
        · filter_upwards [] with y hy
          exact (hqOn y hy).symm
      _ = Tfun χtest := by
        dsimp [Tfun,χtest]
        calc
          _ = ∫ y in Ω, q y * χ y ∂volume := hsourceCut.symm
          _ = ∫ y, q y * χ y ∂volume :=
            setIntegral_eq_integral_of_forall_compl_eq_zero
              (f := fun y => q y * χ y) (s := Ω)
              (fun y hy => by simp [hUtime y hy])
          _ = _ := rfl
      _ = (μ E).toReal := hTchi.trans hχMass
  have hmass : ENNReal.ofReal
      (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0 ∂volume.restrict Ω) = μ E := by
    rw [hsourceReal, ENNReal.ofReal_toReal hEfinite]
  exact ⟨z,G0,μ,hrepUI,hw.2.2.1,hμ.1,hμ.2.1,hrepresentation,hmass⟩



/-- Original-data conclusions of the smooth-obstacle contact theorem. -/
@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (R a r b T : ℝ)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T)
    (U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ) : Prop :=
  (∀ i, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
    (fun x t s => (i.val:ℝ) * max (ψ (x,t.val)-s) 0) (u i)) ∧
  (∀ i v, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
    (fun x t s => (i.val:ℝ) * max (ψ (x,t.val)-s) 0) v → v = u i) ∧
  (∀ i, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
    0 ≤ u i t x ∧ u i t x ≤ a) ∧
  (∀ i, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
    u i t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x) ∧
  (∀ i, ContinuousOn (U i) ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      U i (x,t.val) = u i t x) ∧
    (∀ t ∈ Icc b T, ∀ x, R ≤ PParabolic.spatialLength x → U i (x,t) = 0) ∧
    (∀ x, U i (x,b) = 0) ∧
    (∀ t ∈ Icc b T, ∀ x, 0 ≤ U i (x,t) ∧ U i (x,t) ≤ a) ∧
    (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x y : PParabolic.Space n,
      |U i (x,t)-U i (y,s)| ≤
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
          PParabolic.spatialLength (x-y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t-s|)) ∧
  (∀ i, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, x ∈ PParabolic.euclideanBall R →
    U i (x,t.val) ≤ U ⟨i.val+1, by omega⟩ (x,t.val)) ∧
  (∀ i y, y ∈ PParabolic.euclideanBall R ×ˢ Ioo b T →
    (i.val:ℝ) * max (ψ y-U i y) 0 ≠ 0 → y ∈ tsupport ψ) ∧
  ∃ V : {z : PParabolic.Space n × ℝ // z ∈
      ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)} → ℝ,
    Continuous V ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun k z => U ⟨φ k + 1, by omega⟩ z.1) V atTop) ∧
    TendstoUniformly (fun k z => U ⟨k+1, by omega⟩ z.1) V atTop ∧
    (∀ z, 0 ≤ V z ∧ V z ≤ a) ∧
    (∀ (x y : PParabolic.Space n) (t s : ℝ) (hx : PParabolic.spatialLength x ≤ R) (ht : t ∈ Icc b T)
      (hy : PParabolic.spatialLength y ≤ R) (hs : s ∈ Icc b T),
      |V ⟨(x,t), ⟨hx,ht⟩⟩ - V ⟨(y,s), ⟨hy,hs⟩⟩| ≤
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
          PParabolic.spatialLength (x-y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t-s|) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤ C ∧
      (∫ y, max (ψ y-U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤ C/(i.val:ℝ) ∧
      (∀ z, ψ z.1 ≤ V z)) ∧
    TendstoUniformly
      (fun k z => max (ψ z.1-U ⟨k+1,by omega⟩ z.1) 0)
      (fun _ : {z : PParabolic.Space n × ℝ // z ∈
        ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)} => 0) atTop

/-- Public literal-body projection for imported consumers. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactOriginalResult_unpack {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (R a r b T : ℝ)
    (hbt : b < T) (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T)
    (U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
    (h : PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult hn p R a r b T hbt hp ψ u U) :
  (∀ i, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
    (fun x t s => (i.val:ℝ) * max (ψ (x,t.val)-s) 0) (u i)) ∧
  (∀ i v, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) hp hbt 0
    (fun x t s => (i.val:ℝ) * max (ψ (x,t.val)-s) 0) v → v = u i) ∧
  (∀ i, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
    0 ≤ u i t x ∧ u i t x ≤ a) ∧
  (∀ i, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
    u i t x ≤ PParabolic.Obstacle.Internal.Evolution.Penalty.boundaryCap p a r R x) ∧
  (∀ i, ContinuousOn (U i) ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
    (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      U i (x,t.val) = u i t x) ∧
    (∀ t ∈ Icc b T, ∀ x, R ≤ PParabolic.spatialLength x → U i (x,t) = 0) ∧
    (∀ x, U i (x,b) = 0) ∧
    (∀ t ∈ Icc b T, ∀ x, 0 ≤ U i (x,t) ∧ U i (x,t) ≤ a) ∧
    (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x y : PParabolic.Space n,
      |U i (x,t)-U i (y,s)| ≤
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
          PParabolic.spatialLength (x-y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t-s|)) ∧
  (∀ i, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ x, x ∈ PParabolic.euclideanBall R →
    U i (x,t.val) ≤ U ⟨i.val+1, by omega⟩ (x,t.val)) ∧
  (∀ i y, y ∈ PParabolic.euclideanBall R ×ˢ Ioo b T →
    (i.val:ℝ) * max (ψ y-U i y) 0 ≠ 0 → y ∈ tsupport ψ) ∧
  ∃ V : {z : PParabolic.Space n × ℝ // z ∈
      ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)} → ℝ,
    Continuous V ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun k z => U ⟨φ k + 1, by omega⟩ z.1) V atTop) ∧
    TendstoUniformly (fun k z => U ⟨k+1, by omega⟩ z.1) V atTop ∧
    (∀ z, 0 ≤ V z ∧ V z ≤ a) ∧
    (∀ (x y : PParabolic.Space n) (t s : ℝ) (hx : PParabolic.spatialLength x ≤ R) (ht : t ∈ Icc b T)
      (hy : PParabolic.spatialLength y ≤ R) (hs : s ∈ Icc b T),
      |V ⟨(x,t), ⟨hx,ht⟩⟩ - V ⟨(y,s), ⟨hy,hs⟩⟩| ≤
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
          PParabolic.spatialLength (x-y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t-s|) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤ C ∧
      (∫ y, max (ψ y-U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ≤ C/(i.val:ℝ) ∧
      (∀ z, ψ z.1 ≤ V z)) ∧
    TendstoUniformly
      (fun k z => max (ψ z.1-U ⟨k+1,by omega⟩ z.1) 0)
      (fun _ : {z : PParabolic.Space n × ℝ // z ∈
        ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T)} => 0) atTop := by
  exact h


/-- Quantitative contact estimates for the same original penalty sequence. -/
@[expose] def _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactQuantitativeClaims {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (R : ℝ) (_a _r b T : ℝ) (_hbt : b < T)
    (_hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T)
    (U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ) : Prop :=
  ∃ L : ℝ≥0, ∃ C : ℝ,
    (∀ i, LipschitzWith L (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i))) ∧
    (∀ i, HasCompactSupport (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i))) ∧
    (∀ i, (∫ z, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i) z ∂volume) =
      ∫ y, max (ψ y-U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ∧
    (L = 0 → ∀ i z,
      PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i) z = 0) ∧
    0 < PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactLowerConstant n ∧
    0 ≤ C ∧
    ∀ i, ((PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactLowerConstant n) * ((L:ℝ)⁻¹)^(n+1) *
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualSupremum b T ψ (U i))^(n+2) ≤
          PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualL1 b T ψ (U i) ∧
      PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualL1 b T ψ (U i) ≤ C/(i.val:ℝ)) ∧
      ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p
          (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
        (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
        (μ : Measure (PParabolic.euclideanBall R ×ˢ Ioo b T)),
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) (u i) z
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) G ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp _hp (z t) = PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo b T),
          (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i)
              (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G) φ.val y ∂volume) =
            ∫ y : PParabolic.euclideanBall R ×ˢ Ioo b T, φ.val y.val ∂μ) ∧
        ENNReal.ofReal
          (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
            ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) =
          μ (Subtype.val ⁻¹' tsupport ψ)

/-- Public literal-body projection for imported consumers. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactQuantitativeClaims_unpack {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (R : ℝ) (_a _r b T : ℝ) (_hbt : b < T)
    (_hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ)
    (u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (n := n) (PParabolic.euclideanBall R) b T)
    (U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ)
    (h : PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactQuantitativeClaims hn p R _a _r b T _hbt _hp ψ u U) :
  ∃ L : ℝ≥0, ∃ C : ℝ,
    (∀ i, LipschitzWith L (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i))) ∧
    (∀ i, HasCompactSupport (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i))) ∧
    (∀ i, (∫ z, PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i) z ∂volume) =
      ∫ y, max (ψ y-U i y) 0
        ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) ∧
    (L = 0 → ∀ i z,
      PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualZeroExtension b T ψ (U i) z = 0) ∧
    0 < PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactLowerConstant n ∧
    0 ≤ C ∧
    ∀ i, ((PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactLowerConstant n) * ((L:ℝ)⁻¹)^(n+1) *
        (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualSupremum b T ψ (U i))^(n+2) ≤
          PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualL1 b T ψ (U i) ∧
      PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleResidualL1 b T ψ (U i) ≤ C/(i.val:ℝ)) ∧
      ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p
          (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
        (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
        (μ : Measure (PParabolic.euclideanBall R ×ˢ Ioo b T)),
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) (u i) z
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) G ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp _hp (z t) = PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo b T),
          (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i)
              (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G) φ.val y ∂volume) =
            ∫ y : PParabolic.euclideanBall R ×ˢ Ioo b T, φ.val y.val ∂μ) ∧
        ENNReal.ofReal
          (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
            ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) =
          μ (Subtype.val ⁻¹' tsupport ψ) := by
  exact h


/-- The obstacle-contact theorem with its full-space quantitative residual and
representing-source identity for the penalty solutions from the original data. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_obstacle_penalty_sequence_contacts_obstacle_quantitative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (R a r b T : ℝ)
    (hR : 0 < R) (ha : 0 ≤ a) (hr : 0 < r) (hrR : r < R) (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞)
      ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall r ×ˢ Ioo b T)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) :
    ∃ u : {N : ℕ // 1 ≤ N} → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
    ∃ U : {N : ℕ // 1 ≤ N} → PParabolic.Space n × ℝ → ℝ,
      PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult hn p R a r b T hbt hp ψ u U ∧
      PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactQuantitativeClaims hn p R a r b T hbt hp ψ u U := by
  obtain ⟨u,U,hsol,huniq,hbounds,hcap,hprops,horder,hsourceSupport,
      V,hV,hsub,hwhole,hVrange,hVlip,hVbounds,hresidualTendsto⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_obstacle_penalty_sequence_contacts_obstacle hn p R a r b T
      hR ha hr hrR hbt hp ψ hψ hcψ hsψ hψbounds
  obtain ⟨C,hC,hVboundsAll⟩ := hVbounds
  have hOriginal : PParabolic.Obstacle.Internal.Evolution.Penalty.SmoothObstacleContactOriginalResult hn p R a r b T hbt hp ψ u U :=
    ⟨hsol,huniq,hbounds,hcap,hprops,horder,hsourceSupport,
      ⟨V,hV,hsub,hwhole,hVrange,hVlip,⟨C,hC,hVboundsAll⟩,hresidualTendsto⟩⟩
  have hpropsCore : ∀ i,
      ContinuousOn (U i) ({x | PParabolic.spatialLength x ≤ R} ×ˢ Icc b T) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        U i (x,t.val) = u i t x) ∧
      (∀ t ∈ Icc b T, ∀ x, R ≤ PParabolic.spatialLength x → U i (x,t) = 0) ∧
      (∀ t ∈ Icc b T, ∀ x, 0 ≤ U i (x,t) ∧ U i (x,t) ≤ a) ∧
      (∀ s ∈ Icc b T, ∀ t ∈ Icc b T, ∀ x y : PParabolic.Space n,
        |U i (x,t)-U i (y,s)| ≤
          (PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleSpatialSlope ψ + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleCapSlope n p a r R) *
            PParabolic.spatialLength (x-y) + PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleTimeSlope ψ * |t-s|) := by
    intro i
    exact ⟨(hprops i).1,(hprops i).2.1,(hprops i).2.2.1,
      (hprops i).2.2.2.2.1,(hprops i).2.2.2.2.2⟩
  have hcore : Wiener.Evolution.Penalty.SmoothObstaclePenaltyContactCore hn p R a r b T hbt hp ψ u U :=
    ⟨hsol,huniq,hpropsCore,⟨C,hC,fun i =>
      ⟨(hVboundsAll i).1,(hVboundsAll i).2.1⟩⟩⟩
  obtain ⟨L,Cq,hLip,hcompact,hfull,hzero,hCq,hquant⟩ :=
    Wiener.Evolution.Penalty.smoothObstacleResidualQuantitative_of_core hn p R a r b T hbt hrR hp
      ψ hψ hcψ hsψ hcore
  have hsourceMeasure : ∀ i,
      ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p
          (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
        (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.HilbertVec n)
        (μ : Measure (PParabolic.euclideanBall R ×ˢ Ioo b T)),
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) (u i) z
          (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => U i (y.1,y.2.val)) G ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (z t) = PParabolic.FunctionSpaces.Evolution.HPath.interior (u i) t) ∧
        IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.euclideanBall R ×ˢ Ioo b T),
          (∫ y in PParabolic.euclideanBall R ×ˢ Ioo b T,
            PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (U i)
              (PParabolic.Obstacle.Internal.Evolution.Penalty.obstacleContactRawExtension G) φ.val y ∂volume) =
            ∫ y : PParabolic.euclideanBall R ×ˢ Ioo b T, φ.val y.val ∂μ) ∧
        ENNReal.ofReal
          (∫ y, (i.val:ℝ) * max (ψ y-U i y) 0
            ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo b T)) =
          μ (Subtype.val ⁻¹' tsupport ψ) := by
    intro i
    exact Wiener.Evolution.Penalty.smoothObstaclePenaltySourceMeasure_original hn p R a r b T hR ha hr
      hrR hbt hp ψ hψ hcψ hsψ hψbounds hcore hLip hcompact i
  exact ⟨u,U,hOriginal,
    ⟨L,Cq,hLip,hcompact,hfull,hzero,PParabolic.Obstacle.Internal.Evolution.Penalty.smoothObstacleContactLowerConstant_pos n,
      hCq,fun i => ⟨hquant i,hsourceMeasure i⟩⟩⟩


end Wiener.Evolution.Penalty
