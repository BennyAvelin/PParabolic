/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Obstacle.Penalty.ContinuousObstacleConstruction
import PParabolic.Dirichlet.Comparison.OpenSetComparison
import PParabolic.Obstacle.Reduction.ContinuousBallObstacleMinimality
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.Obstacle.Reduction.ContinuousMinorants
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
public import PParabolic.Supersolutions.Capacity.CompactRieszMeasure
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Equation.Weak.CanonicalRepresentativePrelude
public import PParabolic.Supersolutions.LocalRestriction
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Supersolutions.Majorants
import PParabolic.Supersolutions.Properties
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Analysis.EssentialLowerLimit
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Analysis.Geometry.EuclideanBall
import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
import PParabolic.Analysis.LpSections
import PParabolic.Equation.Weak.WeakTruncation
public import PParabolic.Obstacle.Reduction.BoundedReduction
public import PParabolic.Analysis.Series.AdmissibleIncrementChoice

/-! # From superparabolic functions to weak supersolutions

This file proves the weak supersolution property for locally bounded superparabolic functions and glues local energy fields on open covers. -/

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff
namespace Wiener.Comparison

private theorem superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) : PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfin⟩
    exact ⟨hz, (he hz ▸ hfin)⟩
  · intro a b s t hab hst hcl h hc hp hb z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hc hp _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hb y hy

private theorem superparabolic_restrict_open {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hyNG⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hyNG.1.1, ⟨hyNG.1.2, hyNG.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hcont hpara hbd z hz


end Wiener.Comparison

namespace Wiener.Comparison

section StagedInputs
private def stwInfimalConvolution {n : ℕ} (K : Set (PParabolic.Space n × ℝ))
    (w : PParabolic.Space n × ℝ → ℝ) (j : ℕ) (x : PParabolic.Space n × ℝ) : ℝ :=
  sInf (Set.range fun y : K => w y.1 + (j : ℝ) * dist x y.1)

private theorem stwInfimalConvolution_cost_bddBelow {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (w : PParabolic.Space n × ℝ → ℝ)
    (ha : ∀ z ∈ K, 0 ≤ w z) (j : ℕ) (x : PParabolic.Space n × ℝ) :
    BddBelow (Set.range fun y : K => w y.1 + (j : ℝ) * dist x y.1) := by
  refine ⟨0, ?_⟩
  rintro y ⟨z, rfl⟩
  exact add_nonneg (ha z.1 z.2) (mul_nonneg (Nat.cast_nonneg _) (dist_nonneg))

private theorem stwInfimalConvolution_continuous_kernel {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (w : PParabolic.Space n × ℝ → ℝ)
    (hw : LowerSemicontinuousOn w K) (j : ℕ) (x : PParabolic.Space n × ℝ) :
    LowerSemicontinuousOn (fun y => w y + (j : ℝ) * dist x y) K := by
  apply hw.add
  exact (continuous_const.mul (LipschitzWith.dist_right x).continuous).continuousOn.lowerSemicontinuousOn

private theorem stwInfimalConvolution_exists_min {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKn : K.Nonempty)
    (w : PParabolic.Space n × ℝ → ℝ) (hw : LowerSemicontinuousOn w K)
    (ha : ∀ z ∈ K, 0 ≤ w z) (j : ℕ) (x : PParabolic.Space n × ℝ) :
    ∃ y ∈ K, stwInfimalConvolution K w j x = w y + (j : ℝ) * dist x y := by
  obtain ⟨y, hy, hymin⟩ := LowerSemicontinuousOn.exists_isMinOn hKn hK
    (stwInfimalConvolution_continuous_kernel K w hw j x)
  refine ⟨y, hy, ?_⟩
  have hmem : w y + (j : ℝ) * dist x y ∈
      Set.range fun z : K => w z.1 + (j : ℝ) * dist x z.1 := ⟨⟨y, hy⟩, rfl⟩
  have hne : (Set.range fun z : K => w z.1 + (j : ℝ) * dist x z.1).Nonempty := ⟨_, hmem⟩
  have hleft := csInf_le (stwInfimalConvolution_cost_bddBelow K w ha j x) hmem
  have hright := le_csInf hne (by
    rintro a ⟨z, rfl⟩
    exact hymin z.2)
  exact le_antisymm hleft hright

private theorem stwInfimalConvolution_nonneg {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (hKn : K.Nonempty)
    (w : PParabolic.Space n × ℝ → ℝ) (ha : ∀ z ∈ K, 0 ≤ w z)
    (j : ℕ) (x : PParabolic.Space n × ℝ) : 0 ≤ stwInfimalConvolution K w j x := by
  apply le_csInf
  · rcases hKn with ⟨z, hz⟩
    exact ⟨w z + (j : ℝ) * dist x z, ⟨⟨z, hz⟩, rfl⟩⟩
  · rintro a ⟨z, rfl⟩
    exact add_nonneg (ha z.1 z.2) (mul_nonneg (Nat.cast_nonneg _) (dist_nonneg))

/-- Infimal convolution gives increasing continuous minorants of a
lower-semicontinuous function on a compact set. -/
theorem exists_increasing_continuous_infimal_convolution_minorants_on_compact
    {n : ℕ} (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKnonempty : K.Nonempty) (w : PParabolic.Space n × ℝ → ℝ)
    (hw : LowerSemicontinuousOn w K) (a : ℝ)
    (ha : ∀ z ∈ K, 0 ≤ w z ∧ w z ≤ a) :
    ∃ h : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j, Continuous (h j) ∧ ∀ z ∈ K, 0 ≤ h j z ∧ h j z ≤ w z) ∧
      (∀ z ∈ K, Monotone (fun j => h j z) ∧
        Tendsto (fun j => h j z) atTop (𝓝 (w z))) ∧
      (∀ j x, h j x = sInf (Set.range fun y : K =>
        w y.1 + (j : ℝ) * dist x y.1)) := by
  classical
  by_cases hKn : K.Nonempty
  · let h : ℕ → PParabolic.Space n × ℝ → ℝ := fun j x => stwInfimalConvolution K w j x
    refine ⟨h, ?_, ?_, ?_⟩
    · intro j
      constructor
      · have hLip : LipschitzWith (Real.toNNReal (j : ℝ)) (h j) := by
          apply LipschitzWith.of_le_add_mul' (j : ℝ)
          intro x y
          obtain ⟨z, hz, hzval⟩ := stwInfimalConvolution_exists_min K hK hKn w hw
            (fun z hz => (ha z hz).1) j y
          have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
          calc
            h j x ≤ w z + (j : ℝ) * dist x z := by
              dsimp [h, stwInfimalConvolution]
              exact csInf_le (stwInfimalConvolution_cost_bddBelow K w
                (fun z hz => (ha z hz).1) j x) ⟨⟨z, hz⟩, rfl⟩
            _ ≤ (w z + (j : ℝ) * dist y z) + (j : ℝ) * dist x y := by
              calc
                w z + (j : ℝ) * dist x z ≤
                    w z + (j : ℝ) * (dist x y + dist y z) :=
                  add_le_add_right (mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg _)) _
                _ = _ := by ring
            _ = h j y + (j : ℝ) * dist x y := by
              rw [← hzval]
        exact hLip.continuous
      · intro z hz
        constructor
        · exact stwInfimalConvolution_nonneg K hKn w (fun z hz => (ha z hz).1) j z
        · have hmem : w z + (j : ℝ) * dist z z ∈
              Set.range fun y : K => w y.1 + (j : ℝ) * dist z y.1 :=
              ⟨⟨z, hz⟩, rfl⟩
          have hle := csInf_le (stwInfimalConvolution_cost_bddBelow K w
            (fun z hz => (ha z hz).1) j z) hmem
          simpa [h, stwInfimalConvolution] using hle
    · intro z hz
      constructor
      · apply monotone_nat_of_le_succ
        intro j
        dsimp [h]
        apply le_csInf
        · rcases hKn with ⟨y, hy⟩
          exact ⟨w y + ((j + 1 : ℕ) : ℝ) * dist z y, ⟨⟨y, hy⟩, rfl⟩⟩
        · rintro b ⟨y, rfl⟩
          have hj : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
          have hle := csInf_le (stwInfimalConvolution_cost_bddBelow K w
            (fun y hy => (ha y hy).1) j z) (show w y.1 + (j : ℝ) * dist z y.1 ∈
              Set.range fun y : K => w y.1 + (j : ℝ) * dist z y.1 from ⟨y, rfl⟩)
          calc
            stwInfimalConvolution K w j z ≤ w y.1 + (j : ℝ) * dist z y.1 := hle
            _ ≤ w y.1 + ((j + 1 : ℕ) : ℝ) * dist z y.1 :=
              add_le_add_right (mul_le_mul_of_nonneg_right hj (dist_nonneg)) _
      · have hupper (j : ℕ) : h j z ≤ w z := by
          dsimp [h, stwInfimalConvolution]
          have hmem : w z + (j : ℝ) * dist z z ∈
              Set.range fun y : K => w y.1 + (j : ℝ) * dist z y.1 := ⟨⟨z, hz⟩, rfl⟩
          have hle := csInf_le (stwInfimalConvolution_cost_bddBelow K w
            (fun y hy => (ha y hy).1) j z) hmem
          simpa [dist_self] using hle
        have happrox : ∀ b : ℝ, b < w z → ∃ j : ℕ, b ≤ h j z := by
          intro b hb
          by_cases hb0 : b < 0
          · exact ⟨0, (le_trans (le_of_lt hb0)
              (stwInfimalConvolution_nonneg K hKn w (fun y hy => (ha y hy).1) 0 z))⟩
          · have hbnonneg : 0 ≤ b := le_of_not_gt hb0
            have hnear : {y | b < w y} ∈ 𝓝[K] z := hw z hz b hb
            obtain ⟨δ, hδ, hδsub⟩ := (Metric.mem_nhdsWithin_iff).mp hnear
            obtain ⟨j, hj⟩ := exists_nat_gt (b / δ)
            have hbj : b < (j : ℝ) * δ := (div_lt_iff₀ hδ).mp hj
            have hcost : ∀ y ∈ K, b ≤ w y + (j : ℝ) * dist z y := by
              intro y hy
              by_cases hclose : dist z y < δ
              · have hclose' : dist y z < δ := by simpa [dist_comm] using hclose
                have hwy : b < w y := hδsub ⟨Metric.mem_ball.mpr hclose', hy⟩
                exact le_trans hwy.le (le_add_of_nonneg_right
                  (mul_nonneg (Nat.cast_nonneg _) (dist_nonneg)))
              · have hδdist : δ ≤ dist z y := le_of_not_gt hclose
                calc
                  b ≤ (j : ℝ) * δ := hbj.le
                  _ ≤ (j : ℝ) * dist z y := mul_le_mul_of_nonneg_left hδdist (Nat.cast_nonneg _)
                  _ ≤ w y + (j : ℝ) * dist z y := le_add_of_nonneg_left (ha y hy).1
            have hle : b ≤ stwInfimalConvolution K w j z := by
              apply le_csInf
              · rcases hKn with ⟨y, hy⟩
                exact ⟨w y + (j : ℝ) * dist z y, ⟨⟨y, hy⟩, rfl⟩⟩
              · rintro c ⟨y, rfl⟩
                exact hcost y.1 y.2
            exact ⟨j, hle⟩
        have hbd : BddAbove (Set.range fun j : ℕ => h j z) :=
          ⟨w z, by rintro b ⟨j, rfl⟩; exact hupper j⟩
        have hmono : Monotone (fun j : ℕ => h j z) :=
          monotone_nat_of_le_succ (by
            intro j
            dsimp [h]
            apply le_csInf
            · rcases hKn with ⟨y, hy⟩
              exact ⟨w y + ((j + 1 : ℕ) : ℝ) * dist z y, ⟨⟨y, hy⟩, rfl⟩⟩
            · rintro b ⟨y, rfl⟩
              have hj : (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ j
              have hle := csInf_le (stwInfimalConvolution_cost_bddBelow K w
                (fun y hy => (ha y hy).1) j z) ⟨y, rfl⟩
              calc
                stwInfimalConvolution K w j z ≤ w y.1 + (j : ℝ) * dist z y.1 := hle
                _ ≤ w y.1 + ((j + 1 : ℕ) : ℝ) * dist z y.1 :=
                  add_le_add_right (mul_le_mul_of_nonneg_right hj (dist_nonneg)) _)
        have hsup : (⨆ j : ℕ, h j z) = w z := by
          apply le_antisymm
          · exact ciSup_le hupper
          · by_contra hnot
            have hlt : (⨆ j : ℕ, h j z) < w z := lt_of_not_ge hnot
            obtain ⟨b, hsupb, hbw⟩ := exists_between hlt
            obtain ⟨j, hj⟩ := happrox b hbw
            have hle : b ≤ ⨆ j : ℕ, h j z := le_trans hj (le_ciSup hbd j)
            exact (not_lt_of_ge hle) hsupb
        have htend : Tendsto (fun j : ℕ => h j z) atTop (𝓝 (⨆ j : ℕ, h j z)) :=
          tendsto_atTop_ciSup hmono hbd
        simpa [hsup] using htend
    · intro j x
      rfl
  · exact False.elim (hKn hKnonempty)



/-- Compact continuous obstacle potentials squeeze a nonnegative
superparabolic value and give its raw weak supersolution on an inner open set. -/
private theorem local_weak_of_obstacle_minorants_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b T a : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψc : ∀ j, Continuous (ψ j)) (hψcompact : ∀ j, HasCompactSupport (ψ j))
    (hψsupport : ∀ j, tsupport (ψ j) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hψbound : ∀ j z, 0 ≤ ψ j z ∧ ψ j z ≤ a)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (fun z => (u z : EReal)))
    (hu0 : ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T, 0 ≤ u z)
    (hψu : ∀ j, ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T, ψ j z ≤ u z)
    (V : Set (PParabolic.Space n × ℝ)) (hV : IsOpen V)
    (hVQ : V ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    (hlim : ∀ z ∈ V, Tendsto (fun j => ψ j z) atTop (𝓝 (u z)))
    
     :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p V u H ∧
      ∃ v : ℕ → PParabolic.Space n × ℝ → ℝ,
        (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
          PParabolic.IsWeakSupersolution p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (v j)) ∧
        (∀ j, ∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T,
          0 ≤ v j z ∧ v j z ≤ a ∧ ψ j z ≤ v j z) ∧
        (∀ j, ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
          ψ j z ≤ v j z ∧ v j z ≤ u z) ∧
        (∀ z ∈ V, Tendsto (fun j => v j z) atTop (𝓝 (u z))) ∧
        (∀ j, ∀ x ∈ closure (PParabolic.euclideanBall R), v j (x,b) = 0) ∧
        (∀ j, ∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b T, v j (x,t) = 0) ∧
        (∀ j (w : PParabolic.Space n × ℝ → ℝ),
          PParabolic.IsWeakSupersolution p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) w →
          (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
            0 ≤ w z ∧ ψ j z ≤ w z) →
          (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T w G) →
          ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
            v j z ≤ w z) ∧
        (∀ j, PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
          (fun z => (v j z : EReal))) ∧
        (∀ j, ∀ w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (ψ j),
          ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
            (v j z : EReal) ≤ w z) ∧
        (∀ j,
          ContinuousOn (v j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
          PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (v j) ∧
          (∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T, 0 ≤ (v j) z ∧ (v j) z ≤ a ∧ (ψ j) z ≤ (v j) z) ∧
          (∀ x ∈ closure (PParabolic.euclideanBall R), (v j) (x,b) = 0) ∧
          (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b T, (v j) (x,t) = 0) ∧
          (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
            MemLp w p.q (volume.restrict (Ioo b T)) ∧
            ∀ᵐ t ∂volume.restrict (Ioo b T),
              ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
                fun x => (v j) (x,t)) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩ {z | (ψ j) z < (v j) z}) (v j) ∧
          PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T \ tsupport ((ψ j))) (v j) ∧
          (∀ w : PParabolic.Space n × ℝ → ℝ,
            PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) w →
            (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T), 0 ≤ w z ∧ (ψ j) z ≤ w z) →
            (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T w G) →
            ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T), (v j) z ≤ w z) ∧
          PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (fun z => ((v j) z : EReal)) ∧
          (∀ w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ((ψ j)),
            ∀ z ∈ (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T), ((v j) z : EReal) ≤ w z) ∧
          (∀ z ∈ (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
            PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ((ψ j)) z = ((v j) z : EReal) ∧
            PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ((ψ j))) z =
              ((v j) z : EReal))) := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
  have hQK : Q ⊆ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
    intro z hz
    exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hex (j : ℕ) := PParabolic.Obstacle.Internal.Comparison.continuous_ball_obstacle_superparabolic_minimality_source hn p hp R b T a hR hbT ha
    (ψ j) (hψc j) (hψcompact j) (hψsupport j) (hψbound j)
  choose v hv using hex
  have hweak (j : ℕ) : PParabolic.IsWeakSupersolution p V (v j) := by
    have hj := (hv j).2.1
    exact PParabolic.IsWeakSupersolution.restrict_open p Q V hQ hV hVQ (v j) hj
  have hraw (j : ℕ) : ∃ G, PParabolic.IsWeakSupersolutionWith p V (v j) G :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p V hV (v j)).mp (hweak j)
  choose G hG using hraw
  have hbounded (j : ℕ) : ∀ᵐ z ∂volume.restrict V, 0 ≤ v j z ∧ v j z ≤ a := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    have hh := (hv j).2.2.1 z (hQK (hVQ hz))
    exact ⟨hh.1, hh.2.1⟩
  have hmajorant (j : ℕ) : (fun z => (u z : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q (ψ j) := by
    refine ⟨hu, ?_⟩
    intro z hz
    exact ⟨EReal.coe_le_coe_iff.mpr (hu0 z hz), EReal.coe_le_coe_iff.mpr (hψu j z hz)⟩
  have horderQ (j : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) :
      ψ j z ≤ v j z ∧ v j z ≤ u z := by
    have hlow := (hv j).2.2.1 z (hQK hz)
    have hupper := (hv j).2.2.2.2.2.2.2.2.2.2.1
      (fun z => (u z : EReal)) (hmajorant j) z hz
    exact ⟨hlow.2.2, EReal.coe_le_coe_iff.mp hupper⟩
  have hlimvPoint (z : PParabolic.Space n × ℝ) (hz : z ∈ V) :
      Tendsto (fun j => v j z) atTop (𝓝 (u z)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim z hz) tendsto_const_nhds
      (fun j => (horderQ j z (hVQ hz)).1) (fun j => (horderQ j z (hVQ hz)).2)
  have hlimv : ∀ᵐ z ∂volume.restrict V, Tendsto (fun j => v j z) atTop (𝓝 (u z)) := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact hlimvPoint z hz
  obtain ⟨H, hH, _⟩ := PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source
    hn p V hV a v G u hG hbounded hlimv
  refine ⟨H, hH, v, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    exact ⟨(hv j).1, (hv j).2.1⟩
  · intro j z hz
    exact (hv j).2.2.1 z hz
  · intro j z hz
    exact horderQ j z hz
  · exact hlimvPoint
  · intro j x hx
    exact (hv j).2.2.2.1 x hx
  · intro j x hx t ht
    exact (hv j).2.2.2.2.1 x hx t ht
  · intro j w hw hmajorant henergy
    exact (hv j).2.2.2.2.2.2.2.2.1 w hw hmajorant henergy
  · intro j
    exact (hv j).2.2.2.2.2.2.2.2.2.1
  · intro j w hw z hz
    exact (hv j).2.2.2.2.2.2.2.2.2.2.1 w hw z hz
  · exact hv

/-- A bounded nonnegative lower-semicontinuous superparabolic function has
raw weak membership on each precompact inner open set of its ball cylinder. -/
theorem _root_.PParabolic.Obstacle.Internal.Comparison.local_nonnegative_bounded_superparabolic_weak_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b T a : ℝ) (hR : 0 < R) (hbT : b < T) (ha : 0 ≤ a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hQK : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ⊆ K)
    (u : PParabolic.Space n × ℝ → ℝ) (hlu : LowerSemicontinuousOn u K)
    (hbound : ∀ z ∈ K, 0 ≤ u z ∧ u z ≤ a)
    (hu : PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
      (fun z => (u z : EReal)))
    (V : Set (PParabolic.Space n × ℝ)) (hV : IsOpen V) (hVc : IsCompact (closure V))
    (hVQ : closure V ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
    
     :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p V u H ∧
      ∃ (h : ℕ → PParabolic.Space n × ℝ → ℝ) (χ : PParabolic.Space n × ℝ → ℝ)
        (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
        (∀ j, Continuous (h j) ∧ ∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T, 0 ≤ h j z ∧ h j z ≤ u z) ∧
        (∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T, Monotone (fun j => h j z) ∧
          Tendsto (fun j => h j z) atTop (𝓝 (u z))) ∧
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∧
        (∀ z, χ z ∈ Icc 0 1) ∧
        (∀ᶠ z in 𝓝ˢ (closure V), χ z = 1) ∧
        (∀ j z, ψ j z = χ z * h j z) ∧
        (∀ j, Continuous (ψ j) ∧ HasCompactSupport (ψ j) ∧
          tsupport (ψ j) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∧
          ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧
        (∀ j, ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T, ψ j z ≤ u z) ∧
        (∀ z ∈ V, Tendsto (fun j => ψ j z) atTop (𝓝 (u z))) ∧
        (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
          PParabolic.IsWeakSupersolution p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (v j)) ∧
        (∀ j, ∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T,
          0 ≤ v j z ∧ v j z ≤ a ∧ ψ j z ≤ v j z) ∧
        (∀ j, ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
          ψ j z ≤ v j z ∧ v j z ≤ u z) ∧
        (∀ z ∈ V, Tendsto (fun j => v j z) atTop (𝓝 (u z))) ∧
        (∀ j, ∀ x ∈ closure (PParabolic.euclideanBall R), v j (x,b) = 0) ∧
        (∀ j, ∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b T, v j (x,t) = 0) ∧
        (∀ j (w : PParabolic.Space n × ℝ → ℝ),
          PParabolic.IsWeakSupersolution p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) w →
          (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
            0 ≤ w z ∧ ψ j z ≤ w z) →
          (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T w G) →
          ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
            v j z ≤ w z) ∧
        (∀ j, PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T)
          (fun z => (v j z : EReal))) ∧
        (∀ j, ∀ w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
          (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (ψ j),
          ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
            (v j z : EReal) ≤ w z) ∧
        (∀ j,
          ContinuousOn (v j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
          PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (v j) ∧
          (∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T, 0 ≤ (v j) z ∧ (v j) z ≤ a ∧ (ψ j) z ≤ (v j) z) ∧
          (∀ x ∈ closure (PParabolic.euclideanBall R), (v j) (x,b) = 0) ∧
          (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b T, (v j) (x,t) = 0) ∧
          (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
            MemLp w p.q (volume.restrict (Ioo b T)) ∧
            ∀ᵐ t ∂volume.restrict (Ioo b T),
              ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
                fun x => (v j) (x,t)) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T ∩ {z | (ψ j) z < (v j) z}) (v j) ∧
          PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T \ tsupport ((ψ j))) (v j) ∧
          (∀ w : PParabolic.Space n × ℝ → ℝ,
            PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) w →
            (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T), 0 ≤ w z ∧ (ψ j) z ≤ w z) →
            (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T w G) →
            ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T), (v j) z ≤ w z) ∧
          PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (fun z => ((v j) z : EReal)) ∧
          (∀ w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ((ψ j)),
            ∀ z ∈ (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T), ((v j) z : EReal) ≤ w z) ∧
          (∀ z ∈ (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T),
            PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ((ψ j)) z = ((v j) z : EReal) ∧
            PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ((ψ j))) z =
              ((v j) z : EReal))) ∧
        (∀ j z, h j z = sInf (Set.range fun y : closure (PParabolic.euclideanBall R) ×ˢ Icc b T =>
          u y.1 + (j : ℝ) * dist z y.1)) := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T
  let outer : Set (PParabolic.Space n × ℝ) := closure (PParabolic.euclideanBall R) ×ˢ Icc b T
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
  have hQclosure : closure Q = outer := by
    dsimp [outer]
    change closure (PParabolic.euclideanBall R ×ˢ Ioo b T) = _
    rw [closure_prod_eq, closure_Ioo hbT.ne]
  have hOuterK : outer ⊆ K := by
    rw [← hQclosure]
    exact closure_minimal hQK hK.isClosed
  have hOuterClosed : IsClosed outer := by
    dsimp [outer]
    exact isClosed_closure.prod isClosed_Icc
  have hOuterCompact : IsCompact outer := hK.of_isClosed_subset hOuterClosed hOuterK
  have hQnonempty : Q.Nonempty := by
    refine ⟨(0, (b+T)/2), ?_⟩
    constructor
    · change PParabolic.spatialLength (0 : PParabolic.Space n) < R
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      simpa using hR
    · constructor <;> linarith
  have hOuterNonempty : outer.Nonempty := by
    rcases hQnonempty with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [← hQclosure]
    exact subset_closure hz
  obtain ⟨h, hh, hlim, hform⟩ :=
    Wiener.Comparison.exists_increasing_continuous_infimal_convolution_minorants_on_compact
      outer hOuterCompact hOuterNonempty u (hlu.mono hOuterK) a
      (fun z hz => hbound z (hOuterK hz))
  obtain ⟨χ, hχ, hcχ, hsχ, hχ01, hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hVc hQ hVQ
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun j z => χ z * h j z
  have hψc (j : ℕ) : Continuous (ψ j) := hχ.continuous.mul (hh j).1
  have hψcompact (j : ℕ) : HasCompactSupport (ψ j) := hcχ.mul_right
  have hψsupport (j : ℕ) : tsupport (ψ j) ⊆ Q := tsupport_mul_subset_left.trans hsχ
  have hψbound (j : ℕ) (z : PParabolic.Space n × ℝ) : 0 ≤ ψ j z ∧ ψ j z ≤ a := by
    by_cases hz : z ∈ Q
    · have hzOuter : z ∈ outer := by
        rw [← hQclosure]
        exact subset_closure hz
      have hm := (hh j).2 z hzOuter
      have hu := hbound z (hQK hz)
      have hc := hχ01 z
      have hprod := mul_nonneg (sub_nonneg.mpr hc.2) hm.1
      change 0 ≤ χ z * h j z ∧ χ z * h j z ≤ a
      exact ⟨mul_nonneg hc.1 hm.1, by nlinarith⟩
    · have hzero : χ z = 0 := image_eq_zero_of_notMem_tsupport (fun hh => hz (hsχ hh))
      simp only [ψ, hzero, zero_mul, le_refl, true_and]
      exact ha
  have hψu (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) : ψ j z ≤ u z := by
    have hzOuter : z ∈ outer := by
      rw [← hQclosure]
      exact subset_closure hz
    have hm := (hh j).2 z hzOuter
    have hc := hχ01 z
    have hprod := mul_nonneg (sub_nonneg.mpr hc.2) hm.1
    change χ z * h j z ≤ u z
    nlinarith
  have hlimψ (z : PParabolic.Space n × ℝ) (hz : z ∈ V) : Tendsto (fun j => ψ j z) atTop (𝓝 (u z)) := by
    have hone : χ z = 1 := subset_of_mem_nhdsSet hχone (subset_closure hz)
    have hzOuter : z ∈ outer := by
      rw [← hQclosure]
      exact subset_closure (hVQ (subset_closure hz))
    simpa only [ψ, hone, one_mul] using (hlim z hzOuter).2
  obtain ⟨H, hH, v, hvCW, hvBounds, hvOrder, hvLimit,
      hvBottom, hvLateral, hvMinimality, hvSuperparabolic, hvGeneralMinimality,
      hvFullPackage⟩ :=
    Wiener.Comparison.local_weak_of_obstacle_minorants_source hn p hp
      R b T a hR hbT ha ψ hψc hψcompact hψsupport hψbound u hu
      (fun z hz => (hbound z (hQK hz)).1) hψu V hV
      (subset_closure.trans hVQ) hlimψ
  refine ⟨H, hH, h, χ, ψ, v, ?_, ?_, hχ, hcχ, hsχ, hχ01, hχone, ?_, ?_, hψu, hlimψ,
    hvCW, hvBounds, hvOrder, hvLimit, hvBottom, hvLateral, hvMinimality,
    hvSuperparabolic, hvGeneralMinimality, ?_, ?_⟩
  · intro j
    exact ⟨(hh j).1, (hh j).2⟩
  · intro z hz
    exact hlim z hz
  · intro j z
    rfl
  · intro j
    exact ⟨hψc j, hψcompact j, hψsupport j, hψbound j⟩
  · exact hvFullPackage
  · intro j z
    exact hform j z


open LocalEnergy.Weak

/-- Constant shifts preserve a weak equation on its original cylinder. -/
theorem _root_.PParabolic.Obstacle.Internal.Comparison.weak_solution_add_constant_source {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) u) (c : ℝ) :
    PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) (fun z => u z + c) := by
  obtain ⟨G, hG, he⟩ := hu.2
  have hr := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hu.1.1 hG
  have hr' : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.spaceTimeCylinder D a b) (fun z => u z+c) G := by
    refine ⟨hr.1.add_const c, hr.2.1, ?_⟩
    intro E hE hc α β hαβ hs
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded (h := (hr.2.2 E hE hc α β hαβ hs))
      (hc.isBounded.subset subset_closure) c)
  refine ⟨hr'.localBochnerSobolev, G, hr'.coherent, ?_⟩
  intro φ
  have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_add_const (p := p) u G φ c
  simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] at hi
  change (∫ y in PParabolic.spaceTimeCylinder D a b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => u y+c) G φ y) =
    ∫ y in PParabolic.spaceTimeCylinder D a b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y at hi
  exact hi.trans (he φ)


/-- Constant shifts preserve the original raw supersolution on a cylinder. -/
private theorem raw_weak_add_constant_source {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.IsWeakSupersolutionWith p (PParabolic.spaceTimeCylinder D a b) u G) (c : ℝ) :
    PParabolic.IsWeakSupersolutionWith p (PParabolic.spaceTimeCylinder D a b) (fun z => u z+c) G := by
  refine ⟨⟨hu.1.1.add_const c, hu.1.2.1, ?_⟩, ?_⟩
  · intro E hE hc α β hαβ hs
    exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_const_bounded (h := (hu.1.2.2 E hE hc α β hαβ hs))
      (hc.isBounded.subset subset_closure) c)
  · intro φ hφ
    have hi := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_add_const (p := p) u G φ c
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] at hi
    change (∫ y in PParabolic.spaceTimeCylinder D a b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => u y+c) G φ y) =
      ∫ y in PParabolic.spaceTimeCylinder D a b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y at hi
    rw [hi]
    exact hu.2 φ hφ

/-- Adding a real constant preserves real-valued superparabolicity. -/
theorem _root_.PParabolic.Obstacle.Internal.Comparison.real_superparabolic_add_constant_source {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal))) (c : ℝ) :
    PParabolic.IsSuperparabolic p U (fun z => ((u z+c : ℝ) : EReal)) := by
  refine ⟨?_, fun z _ => EReal.coe_ne_bot (u z+c), ?_, ?_⟩
  · have hh : LowerSemicontinuousOn (fun z => (u z : EReal) + (c : EReal)) U :=
      hu.1.add' lowerSemicontinuousOn_const (fun _ _ => EReal.continuousAt_add
        (Or.inr (EReal.coe_ne_bot c)) (Or.inr (EReal.coe_ne_top c)))
    simpa only [EReal.coe_add] using hh
  · intro z hz
    apply subset_closure
    exact ⟨hz, EReal.coe_ne_top (u z+c)⟩
  · intro a b s t hab hst hbox h hc hp hbd z hz
    have hpsol : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox a b) s t) h := hp.2
    have hp' : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox a b s t) (fun y => h y + (-c)) := by
      refine ⟨(hc.add continuousOn_const).mono subset_closure, ?_⟩
      exact PParabolic.Obstacle.Internal.Comparison.weak_solution_add_constant_source hpsol (-c)
    have hc' : ContinuousOn (fun y => h y + (-c)) (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)) :=
      hc.add continuousOn_const
    have hb' : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t, ((h y + (-c) : ℝ) : EReal) ≤ (u y : EReal) := by
      intro y hy
      apply EReal.coe_le_coe_iff.mpr
      have hy' := EReal.coe_le_coe_iff.mp (hbd y hy)
      linarith
    have hz' := hu.2.2.2 a b s t hab hst hbox (fun y => h y + (-c)) hc' hp' hb' z hz
    apply EReal.coe_le_coe_iff.mpr
    have hz'' := EReal.coe_le_coe_iff.mp hz'
    linarith

/-- Local boundedness on a compact outer neighborhood yields the original
raw weak supersolution on a precompact inner ball cylinder. -/
private theorem locally_bounded_superparabolic_ball_weak_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (R b T : ℝ) (hR : 0 < R) (hbT : b < T)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hQK : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ⊆ K) (hKU : K ⊆ U)
    (m M : ℝ) (hbound : ∀ z ∈ K, m ≤ u z ∧ u z ≤ M)
    (r c d : ℝ) (hVc : IsCompact (closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d)))
    (hVQ : closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T)
    
     :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d) u H ∧
      ∃ H₀ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.IsWeakSupersolutionWith p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d)
          (fun z => u z + (-m)) H₀ ∧
      closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) ⊆ K ∧
      ∃ (h : ℕ → PParabolic.Space n × ℝ → ℝ) (χ : PParabolic.Space n × ℝ → ℝ)
        (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (v : ℕ → PParabolic.Space n × ℝ → ℝ),
        (∀ j, Continuous (h j) ∧ ∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T, 0 ≤ h j z ∧ h j z ≤ u z + (-m)) ∧
        (∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T, Monotone (fun j => h j z) ∧
          Tendsto (fun j => h j z) atTop (𝓝 (u z + (-m)))) ∧
        (∀ j, ∀ z ∈ closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T),
          0 ≤ h j z ∧ h j z ≤ u z + (-m)) ∧
        (∀ z ∈ closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T),
          Monotone (fun j => h j z) ∧
            Tendsto (fun j => h j z) atTop (𝓝 (u z + (-m)))) ∧
        ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        tsupport χ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ∧
        (∀ z, χ z ∈ Icc 0 1) ∧
        (∀ᶠ z in 𝓝ˢ (closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d)), χ z = 1) ∧
        (∀ j z, ψ j z = χ z * h j z) ∧
        (∀ j, Continuous (ψ j) ∧ HasCompactSupport (ψ j) ∧
          tsupport (ψ j) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ∧
          ∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ M-m) ∧
        (∀ j, ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T, ψ j z ≤ u z + (-m)) ∧
        (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d,
          Tendsto (fun j => ψ j z) atTop (𝓝 (u z + (-m)))) ∧
        (∀ j, ContinuousOn (v j) (closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b T) ∧
          PParabolic.IsWeakSupersolution p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) (v j)) ∧
        (∀ j, ∀ z ∈ closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b T,
          0 ≤ v j z ∧ v j z ≤ M-m ∧ ψ j z ≤ v j z) ∧
        (∀ j, ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T,
          ψ j z ≤ v j z ∧ v j z ≤ u z + (-m)) ∧
        (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d,
          Tendsto (fun j => v j z) atTop (𝓝 (u z + (-m)))) ∧
        (∀ j, ∀ x ∈ closure (PParabolic.euclideanBall (n := n) R), v j (x,b) = 0) ∧
        (∀ j, ∀ x ∈ frontier (PParabolic.euclideanBall (n := n) R),
          ∀ t ∈ Icc b T, v j (x,t) = 0) ∧
        (∀ j (w : PParabolic.Space n × ℝ → ℝ),
          PParabolic.IsWeakSupersolution p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) w →
          (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T),
            0 ≤ w z ∧ ψ j z ≤ w z) →
          (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (n := n) R) b T w G) →
          ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T),
            v j z ≤ w z) ∧
        (∀ j, PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T)
          (fun z => (v j z : EReal))) ∧
        (∀ j, ∀ w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) (ψ j),
          ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T,
            (v j z : EReal) ≤ w z) ∧
        (∀ j,
          ContinuousOn (v j) (closure (PParabolic.euclideanBall R) ×ˢ Icc b T) ∧
          PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) (v j) ∧
          (∀ z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T, 0 ≤ (v j) z ∧ (v j) z ≤ (M-m) ∧ (ψ j) z ≤ (v j) z) ∧
          (∀ x ∈ closure (PParabolic.euclideanBall R), (v j) (x,b) = 0) ∧
          (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Icc b T, (v j) (x,t) = 0) ∧
          (∃ w : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (n := n) R),
            MemLp w p.q (volume.restrict (Ioo b T)) ∧
            ∀ᵐ t ∂volume.restrict (Ioo b T),
              ((w t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall R)]
                fun x => (v j) (x,t)) ∧
          PParabolic.IsWeakSolution p
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ∩ {z | (ψ j) z < (v j) z}) (v j) ∧
          PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T \ tsupport ((ψ j))) (v j) ∧
          (∀ w : PParabolic.Space n × ℝ → ℝ,
            PParabolic.IsWeakSupersolution p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) w →
            (∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T), 0 ≤ w z ∧ (ψ j) z ≤ w z) →
            (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall R) b T w G) →
            ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T), (v j) z ≤ w z) ∧
          PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) (fun z => ((v j) z : EReal)) ∧
          (∀ w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) ((ψ j)),
            ∀ z ∈ (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T), ((v j) z : EReal) ≤ w z) ∧
          (∀ z ∈ (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T),
            PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) ((ψ j)) z = ((v j) z : EReal) ∧
            PParabolic.Analysis.Comparison.lowerRegularization (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) (PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T) ((ψ j))) z =
              ((v j) z : EReal))) ∧
        (∀ j z, h j z = sInf (Set.range fun y : closure (PParabolic.euclideanBall R) ×ˢ Icc b T =>
          (u y.1 + (-m)) + (j : ℝ) * dist z y.1)) := by
  classical
  let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T
  let V := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d
  let w : PParabolic.Space n × ℝ → ℝ := fun z => u z + (-m)
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioo
  have hQnonempty : Q.Nonempty := by
    refine ⟨(0, (b+T)/2), ?_⟩
    change (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall R ∧ (b+T)/2 ∈ Ioo b T
    constructor
    · change PParabolic.spatialLength (0 : PParabolic.Space n) < R
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      simpa using hR
    · constructor <;> linarith
  have hQclosureEq : closure Q = closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
    change closure (PParabolic.euclideanBall R ×ˢ Ioo b T) = _
    rw [closure_prod_eq, closure_Ioo hbT.ne]
  have hQclosure : closure Q ⊆ K := closure_minimal hQK hK.isClosed
  have hKnonempty : K.Nonempty := hQnonempty.mono hQK
  obtain ⟨zK, hzK⟩ := hKnonempty
  have hMm : 0 ≤ M-m := by
    have hb := hbound zK hzK
    linarith
  let a := M-m
  have ha : 0 ≤ a := hMm
  have hV : IsOpen V := (PParabolic.Analysis.isOpen_euclideanBall (n := n) r).prod isOpen_Ioo
  have hreal : LowerSemicontinuousOn u K := by
    intro z hz t ht
    have hh := (hu.1.mono hKU) z hz (t : EReal) (EReal.coe_lt_coe_iff.mpr ht)
    filter_upwards [hh] with y hy
    exact EReal.coe_lt_coe_iff.mp hy
  have hwls : LowerSemicontinuousOn w K := hreal.add lowerSemicontinuousOn_const
  have hwbound (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : 0 ≤ w z ∧ w z ≤ a := by
    have hb := hbound z hz
    dsimp [w, a]
    constructor <;> linarith
  have hws : PParabolic.IsSuperparabolic p Q (fun z => (w z : EReal)) := by
    exact superparabolic_restrict_open
      (PParabolic.Obstacle.Internal.Comparison.real_superparabolic_add_constant_source p U u hu (-m)) hQ (hQK.trans hKU)
  obtain ⟨H₀, hH₀, h, χ, ψ, v, hh, hlim, hχ, hcχ, hsχ, hχ01, hχone,
      hψeq, hψprops, hψu, hψlim, hvCW, hvBounds, hvOrder, hvLimit,
      hvBottom, hvLateral, hvMinimality, hvSuperparabolic, hvGeneralMinimality,
      hvFullPackage, hform⟩ :=
    PParabolic.Obstacle.Internal.Comparison.local_nonnegative_bounded_superparabolic_weak_source 
      hn p hp R b T a hR hbT ha K hK hQK w hwls hwbound hws V hV hVc hVQ
  have hshift := raw_weak_add_constant_source hH₀ m
  have hw_eq : (fun z => w z + m) = u := by
    funext z
    dsimp [w]
    ring
  rw [hw_eq] at hshift
  refine ⟨H₀, hshift, H₀, hH₀, hQclosure, h, χ, ψ, v, ?_, ?_, ?_, ?_, hχ, hcχ,
    hsχ, hχ01, hχone, hψeq, ?_, hψu, hψlim, hvCW, hvBounds, hvOrder, hvLimit,
    hvBottom, hvLateral, hvMinimality, hvSuperparabolic, hvGeneralMinimality, ?_, ?_⟩
  · intro j
    exact ⟨(hh j).1, fun z hz => by simpa [w] using (hh j).2 z hz⟩
  · intro z hz
    simpa [w] using hlim z hz
  · intro j z hz
    have hzOuter : z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
      rw [← hQclosureEq]
      exact hz
    exact (hh j).2 z hzOuter
  · intro z hz
    have hzOuter : z ∈ closure (PParabolic.euclideanBall R) ×ˢ Icc b T := by
      rw [← hQclosureEq]
      exact hz
    exact hlim z hzOuter
  · intro j
    exact hψprops j
  · exact hvFullPackage
  · intro j z
    simpa [w] using hform j z


/-- A locally bounded original value is uniformly bounded on any compact
subset of the domain. -/
theorem _root_.PParabolic.Obstacle.Internal.Comparison.locally_bounded_on_compact_source {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, |u y| ≤ M := by
  classical
  choose V hV M hM using fun z : K => hloc z.val (hKU z.property)
  choose O hOV hO hzO using fun z : K => mem_nhds_iff.mp (hV z)
  have hcover : K ⊆ ⋃ z : K, O z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzO ⟨z, hz⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover O hO hcover
  refine ⟨∑ z ∈ s, |M z|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro y hy
  obtain ⟨z, hzs, hyz⟩ := mem_iUnion₂.mp (hs hy)
  have hyb := hM z y ⟨hOV z hyz, hKU hy⟩
  have hsum : |M z| ≤ ∑ x ∈ s, |M x| :=
    Finset.single_le_sum (fun x _ => abs_nonneg (M x)) hzs
  exact hyb.trans ((le_abs_self (M z)).trans hsum)

/-- Original local boundedness supplies the compact bounds for the inner
ball-cylinder raw supersolution construction. -/
private theorem superparabolic_ball_weak_of_local_bounds_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M)
    (R b T : ℝ) (hR : 0 < R) (hbT : b < T)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hQK : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ⊆ K) (hKU : K ⊆ U)
    (r c d : ℝ) (hVc : IsCompact (closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d)))
    (hVQ : closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d) ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T)
    
     :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d) u H := by
  obtain ⟨M, _, hM⟩ := PParabolic.Obstacle.Internal.Comparison.locally_bounded_on_compact_source U u hloc K hK hKU
  have hbound (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : -M ≤ u z ∧ u z ≤ M := by
    exact abs_le.mp (hM z hz)
  obtain ⟨H, hH, _⟩ :=
    locally_bounded_superparabolic_ball_weak_source 
      hn p hp U u hu R b T hR hbT K hK hQK hKU (-M) M hbound r c d hVc hVQ
  exact ⟨H, hH⟩

end StagedInputs

end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

private theorem translation_restrict_volume_source {n : ℕ} (z0 : PParabolic.Space n × ℝ)
    (U : Set (PParabolic.Space n × ℝ)) :
    Measure.map (fun z => z0+z) (volume.restrict ((fun z => z0+z) ⁻¹' U)) =
      volume.restrict U := by
  have hglobal0 := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict z0.1 z0.2
    zero_lt_one zero_lt_one univ univ
  simp only [preimage_univ, Measure.restrict_univ] at hglobal0
  have hfun : (fun z => z0+z) = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime z0.1 z0.2 1 1 := by
    funext z
    cases z with
    | mk x t =>
      apply Prod.ext <;> simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime]
  have hglobal : Measure.map (fun z => z0+z) volume = volume := by
    rw [hfun]
    simpa only [one_pow, one_mul, inv_one, ENNReal.ofReal_one, one_smul,
      ← Measure.volume_eq_prod] using hglobal0
  have h := (Homeomorph.addLeft z0).toMeasurableEquiv.restrict_map volume U
  change (Measure.map (fun z => z0+z) volume).restrict U =
    Measure.map (fun z => z0+z) (volume.restrict ((fun z => z0+z) ⁻¹' U)) at h
  rw [← h, hglobal]


/-- Translate the original weak solution and its actual physical gradient. -/
theorem _root_.PParabolic.Obstacle.Internal.LocalEnergy.Weak.weak_solution_translate_source {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSolution p U u) (z0 : PParabolic.Space n × ℝ) :
    PParabolic.IsWeakSolution p ((fun z => z0+z) ⁻¹' U) (fun z => u (z0+z)) := by
  obtain ⟨G, hG, heq⟩ := hu.2
  have hraw := PParabolic.Equation.Internal.Comparison.coherentGradient_hasRawEnergy hu.1.1 hG
  have htranslated : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p ((fun z => z0+z) ⁻¹' U)
      (fun z => u (z0+z)) (fun z => G (z0+z)) := hraw.translate z0
  refine ⟨htranslated.hasLocalBochnerSobolev, (fun z => G (z0+z)),
    htranslated.hasCoherentSpatialGradient, ?_⟩
  intro φ
  let e := Homeomorph.addLeft z0
  let ψf := PParabolic.Equation.LocalEnergy.Scaling.pushedTest z0.1 z0.2 1 1 φ
  have he : ψf = φ.val ∘ e.symm := by
    funext z
    simp only [ψf, PParabolic.Equation.LocalEnergy.Scaling.pushedTest, inv_one, one_smul, div_one, Function.comp_apply]
    change φ.val (z.1-z0.1,z.2-z0.2) = φ.val (-z0+z)
    have hp : (z.1-z0.1,z.2-z0.2) = -z0+z := by
      apply Prod.ext
      · change z.1-z0.1 = -z0.1+z.1
        rw [sub_eq_add_neg, add_comm]
      · change z.2-z0.2 = -z0.2+z.2
        rw [sub_eq_add_neg, add_comm]
    exact congrArg φ.val hp
  have hψ : ψf ∈ PParabolic.Analysis.smoothTestSubmodule U := by
    refine ⟨φ.property.1.comp (by fun_prop), ?_, ?_⟩
    · rw [he]
      exact φ.property.2.1.comp_homeomorph e.symm
    · rw [he, tsupport_comp_eq_preimage]
      intro z hz
      have ht := φ.property.2.2 hz
      change e (e.symm z) ∈ U at ht
      simpa only [e.apply_symm_apply] using ht
  let ψ : PParabolic.Analysis.smoothTestSubmodule U := ⟨ψf,hψ⟩
  have hint : (∫ z in ((fun z => z0+z) ⁻¹' U),
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z0+z)) (fun z => G (z0+z)) φ z) =
      ∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ z := by
    have hi := e.measurableEmbedding.integral_map
      (μ := volume.restrict (e ⁻¹' U)) (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ)
    change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ y ∂Measure.map (fun z => z0+z)
      (volume.restrict ((fun z => z0+z) ⁻¹' U))) = _ at hi
    rw [Wiener.LocalEnergy.Weak.translation_restrict_volume_source z0 U] at hi
    rw [hi]
    apply integral_congr_ae
    filter_upwards with z
    have hs := PParabolic.Equation.Internal.LocalEnergy.Scaling.weakIntegrand_scaled p z0.1 z0.2
      (R := 1) (T := 1) (K := 1) zero_lt_one zero_lt_one zero_lt_one
      (by simp) u G φ.property.1 z
    have hval : PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue z0.1 z0.2 1 1 1 u = (fun z => u (z0+z)) := by
      funext z
      simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue, inv_one, one_smul, one_mul]
      rfl
    have hgrad : PParabolic.Equation.LocalEnergy.Scaling.scaledGradient z0.1 z0.2 1 1 1 G = (fun z => G (z0+z)) := by
      funext z
      simp only [PParabolic.Equation.LocalEnergy.Scaling.scaledGradient, div_one, one_smul, one_mul]
      rfl
    rw [hval,hgrad] at hs
    have hfun : (fun y => z0+y) = PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime z0.1 z0.2 1 1 := by
      funext y
      cases y with
      | mk x t =>
        apply Prod.ext <;> simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
          PParabolic.Equation.LocalEnergy.Scaling.affineTime]
    have hpoint : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime z0.1 z0.2 1 1 z = e z := by
      change PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime z0.1 z0.2 1 1 z = z0+z
      exact (congrFun hfun z).symm
    have htest : ψf = PParabolic.Equation.LocalEnergy.Scaling.pushedTest z0.1 z0.2 1 1 φ := rfl
    have hs' : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z0+z)) (fun z => G (z0+z)) φ z =
        1 / 1 * PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G (PParabolic.Equation.LocalEnergy.Scaling.pushedTest z0.1 z0.2 1 1 φ)
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime z0.1 z0.2 1 1 z) := by
      simpa only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime,
        div_one, one_mul, one_smul] using hs
    change PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (z0+z)) (fun z => G (z0+z)) φ z =
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψf (e z)
    rw [htest]
    rw [hpoint] at hs'
    simpa only [div_one, inv_one, one_mul] using hs' 
  rw [hint]
  exact heq ψ

end Wiener.LocalEnergy.Weak

namespace Wiener.Comparison

/-- Spatial translation carries comparison boxes and their full parabolic
boundaries to the translated boxes and boundaries. -/
theorem _root_.PParabolic.Obstacle.Internal.Comparison.spatial_translation_comparison_images_source {n : ℕ}
    (x0 a b : PParabolic.Space n) (s t : ℝ) :
    let e := Homeomorph.addLeft ((x0, 0) : PParabolic.Space n × ℝ)
    e '' PParabolic.Analysis.Comparison.comparisonBox a b s t = PParabolic.Analysis.Comparison.comparisonBox (x0+a) (x0+b) s t ∧
    e '' PParabolic.Analysis.Comparison.comparisonBoundary a b s t = PParabolic.Analysis.Comparison.comparisonBoundary (x0+a) (x0+b) s t := by
  let e := Homeomorph.addLeft ((x0, 0) : PParabolic.Space n × ℝ)
  let f := Homeomorph.addLeft x0
  have hspace : f '' PParabolic.Analysis.Comparison.spatialBox a b = PParabolic.Analysis.Comparison.spatialBox (x0+a) (x0+b) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      intro i
      have hh := hy i
      change x0 i + a i < x0 i + y i ∧ x0 i + y i < x0 i + b i
      constructor <;> linarith only [hh.1, hh.2]
    · intro hx
      refine ⟨-x0+x, ?_, ?_⟩
      · intro i
        have hh := hx i
        change x0 i + a i < x i ∧ x i < x0 i + b i at hh
        change a i < -x0 i + x i ∧ -x0 i + x i < b i
        constructor <;> linarith only [hh.1, hh.2]
      · exact add_neg_cancel_left x0 x
  have hprod (A : Set (PParabolic.Space n)) (B : Set ℝ) :
      e '' (A ×ˢ B) = (f '' A) ×ˢ B := by
    ext z
    rcases z with ⟨x, τ⟩
    constructor
    · rintro ⟨⟨y, σ⟩, hy, he⟩
      have he' : (x0+y, σ) = (x, τ) := by simpa [e] using he
      rcases Prod.mk.inj he' with ⟨hxy, hστ⟩
      subst x
      subst τ
      exact ⟨⟨y, hy.1, rfl⟩, hy.2⟩
    · rintro ⟨⟨y, hy, hxy⟩, hτ⟩
      have hxy' : x0+y = x := hxy
      subst x
      exact ⟨(y, τ), ⟨hy, hτ⟩, by simp [e]⟩
  have hcl : f '' closure (PParabolic.Analysis.Comparison.spatialBox a b) = closure (PParabolic.Analysis.Comparison.spatialBox (x0+a) (x0+b)) := by
    simpa only [hspace] using f.image_closure (PParabolic.Analysis.Comparison.spatialBox a b)
  have hfr : f '' frontier (PParabolic.Analysis.Comparison.spatialBox a b) = frontier (PParabolic.Analysis.Comparison.spatialBox (x0+a) (x0+b)) := by
    simpa only [hspace] using f.image_frontier (PParabolic.Analysis.Comparison.spatialBox a b)
  constructor
  · change e '' (PParabolic.Analysis.Comparison.spatialBox a b ×ˢ Ioo s t) = _
    rw [hprod, hspace]
    rfl
  · change e '' PParabolic.Analysis.Comparison.comparisonBoundary a b s t = _
    unfold PParabolic.Analysis.Comparison.comparisonBoundary
    rw [image_union, hprod, hprod, hcl, hfr]


/-- Spatial translation preserves the literal real-valued superparabolic
comparison class on the translated open set. -/
private theorem real_superparabolic_translate_space_source {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal))) (x0 : PParabolic.Space n) :
    PParabolic.IsSuperparabolic p ((fun z => ((x0, 0) : PParabolic.Space n × ℝ)+z) ⁻¹' U)
      (fun z => (u (((x0, 0) : PParabolic.Space n × ℝ)+z) : EReal)) := by
  let z0 : PParabolic.Space n × ℝ := (x0, 0)
  have hcancel (w : PParabolic.Space n × ℝ) : -z0 + (z0+w) = w := by abel
  let e := Homeomorph.addLeft z0
  let V := (fun z => z0+z) ⁻¹' U
  change PParabolic.IsSuperparabolic p V (fun z => (u (z0+z) : EReal))
  refine ⟨?_, fun z _ => EReal.coe_ne_bot (u (z0+z)), ?_, ?_⟩
  · exact hu.1.comp e.continuous.continuousOn (fun _ hz => hz)
  · intro z hz
    exact subset_closure ⟨hz, EReal.coe_ne_top (u (z0+z))⟩
  · intro a b s t hab hst hbox h hc hp hbd z hz
    have himages := PParabolic.Obstacle.Internal.Comparison.spatial_translation_comparison_images_source x0 a b s t
    change e '' PParabolic.Analysis.Comparison.comparisonBox a b s t = PParabolic.Analysis.Comparison.comparisonBox (x0+a) (x0+b) s t ∧
      e '' PParabolic.Analysis.Comparison.comparisonBoundary a b s t = PParabolic.Analysis.Comparison.comparisonBoundary (x0+a) (x0+b) s t at himages
    have hcl : closure (PParabolic.Analysis.Comparison.comparisonBox (x0+a) (x0+b) s t) =
        e '' closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) := by
      rw [e.image_closure, himages.1]
    have hboxU : closure (PParabolic.Analysis.Comparison.comparisonBox (x0+a) (x0+b) s t) ⊆ U := by
      rw [hcl]
      rintro y ⟨w, hw, rfl⟩
      exact hbox hw
    have hpre : (fun y => (-z0)+y) ⁻¹' PParabolic.Analysis.Comparison.comparisonBox a b s t =
        PParabolic.Analysis.Comparison.comparisonBox (x0+a) (x0+b) s t := by
      rw [← himages.1]
      ext y
      constructor
      · intro hy
        refine ⟨-z0+y, hy, ?_⟩
        change z0+(-z0+y) = y
        exact add_neg_cancel_left z0 y
      · rintro ⟨w, hw, rfl⟩
        change -z0+(z0+w) ∈ PParabolic.Analysis.Comparison.comparisonBox a b s t
        simpa only [hcancel] using hw
    have hcont : ContinuousOn (fun y => h ((-z0)+y))
        (closure (PParabolic.Analysis.Comparison.comparisonBox (x0+a) (x0+b) s t)) := by
      apply hc.comp (by fun_prop)
      intro y hy
      rw [hcl] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      change -z0+(z0+w) ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)
      simpa only [hcancel] using hw
    have hpara : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox (x0+a) (x0+b) s t)
        (fun y => h ((-z0)+y)) := by
      refine ⟨hcont.mono subset_closure, ?_⟩
      have hs := PParabolic.Obstacle.Internal.LocalEnergy.Weak.weak_solution_translate_source hp.2 (-z0)
      rw [hpre] at hs
      exact hs
    have hboundary : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary (x0+a) (x0+b) s t,
        (h ((-z0)+y) : EReal) ≤ (u y : EReal) := by
      intro y hy
      rw [← himages.2] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      change (h (-z0+(z0+w)) : EReal) ≤ (u (z0+w) : EReal)
      simpa only [hcancel] using hbd w hw
    have hab' : ∀ i, (x0+a) i < (x0+b) i := by
      intro i
      change x0 i + a i < x0 i + b i
      linarith only [hab i]
    have hez : e z ∈ PParabolic.Analysis.Comparison.comparisonBox (x0+a) (x0+b) s t := by
      rw [← himages.1]
      exact ⟨z, hz, rfl⟩
    have hresult := hu.2.2.2 (x0+a) (x0+b) s t hab' hst hboxU
      (fun y => h ((-z0)+y)) hcont hpara hboundary (e z) hez
    change (h (-z0+(z0+z)) : EReal) ≤ (u (z0+z) : EReal) at hresult
    simpa only [hcancel] using hresult

/-- If a real-valued function is superparabolic on `U` after coercion to `EReal`, then its spatial translate is superparabolic on the preimage of `U`. -/
theorem real_superparabolic_translate_space {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal))) (x0 : PParabolic.Space n) :
    PParabolic.IsSuperparabolic p ((fun z => ((x0, 0) : PParabolic.Space n × ℝ)+z) ⁻¹' U)
      (fun z => (u (((x0, 0) : PParabolic.Space n × ℝ)+z) : EReal)) :=
  real_superparabolic_translate_space_source p U u hu x0

end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison
open LocalEnergy.Weak

/-- Nested centered Euclidean ball cylinders with compact closures around a
point on the time axis of an arbitrary open domain. -/
private theorem centered_compact_ball_cylinders_source {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (t0 : ℝ)
    (h0 : ((0 : PParabolic.Space n), t0) ∈ U) :
    ∃ (R b T : ℝ) (K : Set (PParabolic.Space n × ℝ)) (r c d : ℝ),
      0 < R ∧ b < T ∧ IsCompact K ∧
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ⊆ K ∧ K ⊆ U ∧
      IsCompact (closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d)) ∧
      closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ∧
      ((0 : PParabolic.Space n), t0) ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let R := δ / 4
  let r := δ / 8
  let b := t0-R
  let T := t0+R
  let c := t0-r
  let d := t0+r
  let K : Set (PParabolic.Space n × ℝ) := closure (PParabolic.euclideanBall (n := n) R) ×ˢ Icc b T
  have hR : 0 < R := by dsimp [R]; linarith
  have hr : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := by dsimp [r, R]; linarith
  have hRδ : R < δ := by dsimp [R]; linarith
  have hbT : b < T := by dsimp [b, T]; linarith
  have hcd : c < d := by dsimp [c, d]; linarith
  have hlen : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hcl (q : ℝ) : closure (PParabolic.euclideanBall (n := n) q) ⊆ {x | PParabolic.spatialLength x ≤ q} := by
    apply closure_minimal _ (isClosed_le hlen continuous_const)
    intro x hx
    change PParabolic.spatialLength x < q at hx
    exact hx.le
  have hnorm (x : PParabolic.Space n) : ‖x‖ ≤ PParabolic.spatialLength x := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    exact PiLp.norm_apply_le (PParabolic.HilbertVec.ofVec x) i
  have hK : IsCompact K := (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).isCompact_closure.prod isCompact_Icc
  have hQK : PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T ⊆ K := by
    intro z hz
    exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hKU : K ⊆ U := by
    intro z hz
    change z.1 ∈ closure (PParabolic.euclideanBall (n := n) R) ∧ b ≤ z.2 ∧ z.2 ≤ T at hz
    apply hδU
    rw [Metric.mem_ball, Prod.dist_eq]
    apply max_lt
    · rw [dist_zero_right]
      exact (hnorm z.1).trans_lt ((hcl R hz.1).trans_lt hRδ)
    · rw [Real.dist_eq, abs_lt]
      dsimp [b, T] at hz
      constructor <;> linarith only [hz.2.1, hz.2.2, hRδ]
  have hclinner : closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d) =
      closure (PParabolic.euclideanBall (n := n) r) ×ˢ Icc c d := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hcd.ne]
  have hVc : IsCompact (closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d)) := by
    rw [hclinner]
    exact (PParabolic.Analysis.isBounded_euclideanBall (n := n) r).isCompact_closure.prod isCompact_Icc
  have hVQ : closure (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T := by
    rw [hclinner]
    intro z hz
    refine ⟨(hcl r hz.1).trans_lt hrR, ?_, ?_⟩
    · dsimp [b, c] at hz ⊢
      linarith only [hz.2.1, hrR]
    · dsimp [T, d] at hz ⊢
      linarith only [hz.2.2, hrR]
  have hcenter : ((0 : PParabolic.Space n), t0) ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d := by
    refine ⟨?_, ?_, ?_⟩
    · change PParabolic.spatialLength (0 : PParabolic.Space n) < r
      rw [PParabolic.Analysis.spatialLength_eq_norm]
      have hz : PParabolic.HilbertVec.ofVec (0 : PParabolic.Space n) = 0 := by
        apply PiLp.ext
        intro i
        rfl
      rw [hz, norm_zero]
      exact hr
    · dsimp [c]; linarith
    · dsimp [d]; linarith
  exact ⟨R, b, T, K, r, c, d, hR, hbT, hK, hQK, hKU, hVc, hVQ, hcenter⟩

end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal ContDiff
namespace Wiener.LocalEnergy.Weak



/-- A locally bounded original value is uniformly bounded on any compact
subset of the domain. -/
theorem _root_.PParabolic.Obstacle.Internal.LocalEnergy.Weak.locally_bounded_on_compact_source {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ K, |u y| ≤ M := by
  classical
  choose V hV M hM using fun z : K => hloc z.val (hKU z.property)
  choose O hOV hO hzO using fun z : K => mem_nhds_iff.mp (hV z)
  have hcover : K ⊆ ⋃ z : K, O z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzO ⟨z, hz⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover O hO hcover
  refine ⟨∑ z ∈ s, |M z|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro y hy
  obtain ⟨z, hzs, hyz⟩ := mem_iUnion₂.mp (hs hy)
  have hyb := hM z y ⟨hOV z hyz, hKU hy⟩
  have hsum : |M z| ≤ ∑ x ∈ s, |M x| :=
    Finset.single_le_sum (fun x _ => abs_nonneg (M x)) hzs
  exact hyb.trans ((le_abs_self (M z)).trans hsum)


/-- The original locally bounded measurable value is Lp on compact subsets. -/
private theorem locally_bounded_value_memLp_compact_source {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict U))
    (hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    MemLp u p.q (volume.restrict K) := by
  obtain ⟨M, hM, hbound⟩ := PParabolic.Obstacle.Internal.LocalEnergy.Weak.locally_bounded_on_compact_source U u hloc K hK hKU
  let : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hconst : MemLp (fun _ : PParabolic.Space n × ℝ => M) p.q (volume.restrict K) := memLp_const M
  apply hconst.mono' (hu.mono_measure (Measure.restrict_mono hKU le_rfl))
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  simpa only [Real.norm_eq_abs, abs_of_nonneg hM] using hbound y hy

/-- The compact-obstacle squeeze and bounded supersolution limit yield the
raw weak inequality for the limiting original function on the local open set. -/
private theorem raw_weak_of_squeezed_obstacles_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (M : ℝ)
    (ψ v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ j, PParabolic.IsWeakSupersolutionWith p U (v j) (G j))
    (hb : ∀ j, ∀ᵐ z ∂volume.restrict U, 0 ≤ v j z ∧ v j z ≤ M)
    (horder : ∀ j, ∀ᵐ z ∂volume.restrict U, ψ j z ≤ v j z ∧ v j z ≤ u z)
    (hψ : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => ψ j z) atTop (𝓝 (u z))) :
    ∃ H, PParabolic.IsWeakSupersolutionWith p U u H := by
  have hall : ∀ᵐ z ∂volume.restrict U, ∀ j, ψ j z ≤ v j z ∧ v j z ≤ u z :=
    ae_all_iff.mpr horder
  have hlim : ∀ᵐ z ∂volume.restrict U, Tendsto (fun j => v j z) atTop (𝓝 (u z)) := by
    filter_upwards [hall, hψ] with z hz ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun j => (hz j).1) (fun j => (hz j).2)
  obtain ⟨H, hH, _⟩ := PParabolic.Regularity.Internal.Legacy.LocalEnergy.Weak.bounded_supersolution_limit_source hn p U hU M v G u hv hb hlim
  exact ⟨H, hH⟩

/-- Restrict raw local energy to a smaller set, retaining the physical gradient. -/
private theorem raw_energy_restrict_source {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hVU : V ⊆ U)
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u G := by
  refine ⟨h.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    h.2.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
  intro D hD hc a b hab hs
  exact h.2.2 D hD hc a b hab (hs.trans hVU)

/-- Restrict raw local energy to a smaller set, retaining the physical gradient. -/
theorem raw_energy_restrict {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hVU : V ⊆ U)
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u G :=
  raw_energy_restrict_source hVU h

/-- Physical gradients of the same local energy function coincide on the overlap. -/
private theorem raw_energy_overlap_unique_source {n : ℕ} (p : PParabolic.Exponent)
    {U V : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (hV : IsOpen V)
    (u : PParabolic.Space n × ℝ → ℝ) (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (hH : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u H) :
    G =ᵐ[volume.restrict (U ∩ V)] H := by
  have hG' := raw_energy_restrict_source (U := U) (V := U ∩ V) inter_subset_left hG
  have hH' := raw_energy_restrict_source (U := V) (V := U ∩ V) inter_subset_right hH
  obtain ⟨K, _, _, _, huniq⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p (hU.inter hV) u hG'.localBochnerSobolev
  exact (huniq G hG'.coherent.1 hG'.coherent.2).1.symm.trans
    (huniq H hH'.coherent.1 hH'.coherent.2).1

/-- Countable local raw-energy gradients glue to one measurable physical gradient. -/
private theorem raw_energy_countable_gradient_glue_source {n : ℕ} (p : PParabolic.Exponent)
    {ι : Type*} [Countable ι] (C : ι → Set (PParabolic.Space n × ℝ))
    (hC : ∀ i, IsOpen (C i)) (u : PParabolic.Space n × ℝ → ℝ)
    (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : ∀ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (C i) u (G i)) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      AEStronglyMeasurable H (volume.restrict (⋃ i, C i)) ∧
      ∀ i, H =ᵐ[volume.restrict (C i)] G i := by
  classical
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun y =>
    if h : ∃ i, y ∈ C i then G h.choose y else 0
  have hH (j : ι) : H =ᵐ[volume.restrict (C j)] G j := by
    have hall : ∀ᵐ y ∂volume, ∀ i, y ∈ C j ∩ C i → G j y = G i y :=
      ae_all_iff.mpr (fun i => (ae_restrict_iff' ((hC j).inter (hC i)).measurableSet).mp
        (raw_energy_overlap_unique_source p (hC j) (hC i) u (G j) (G i) (hG j) (hG i)))
    apply (ae_restrict_iff' (hC j).measurableSet).mpr
    filter_upwards [hall] with y hy hyj
    have hx : ∃ i, y ∈ C i := ⟨j, hyj⟩
    simp only [H, dif_pos hx]
    exact (hy hx.choose ⟨hyj, hx.choose_spec⟩).symm
  refine ⟨H, aestronglyMeasurable_iUnion_iff.mpr (fun i => ?_), hH⟩
  exact (hG i).2.1.congr (hH i).symm




/-- On each interior cylinder lying in one cover member, the glued field
retains the actual weak-gradient identity and local energy. -/
private theorem glued_gradient_energy_on_contained_cylinder_source {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (u : PParabolic.Space n × ℝ → ℝ)
    (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (hG : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
    (hHG : H =ᵐ[volume.restrict U] G)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hDU : closure D ×ˢ Icc a b ⊆ U) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u H := by
  have hsub : PParabolic.spaceTimeCylinder D a b ⊆ U := by
    intro z hz
    exact hDU ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact Measure.restrict_mono hsub le_rfl
  have hEq : H =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] G := hHG.filter_mono (ae_mono hμ)
  exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hG.2.2 D hD hc a b hab hDU)) EventuallyEq.rfl hEq.symm)

/-- The glued physical gradient is Lp on every compact subset of the domain. -/
private theorem glued_gradient_memLp_compact_source {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {ι : Type*} (C : ι → Set (PParabolic.Space n × ℝ))
    (hC : ∀ i, IsOpen (C i)) (hcover : U ⊆ ⋃ i, C i)
    (u : PParabolic.Space n × ℝ → ℝ) (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : ∀ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (C i) u (G i))
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hHm : AEStronglyMeasurable H (volume.restrict U))
    (hHeq : ∀ i, H =ᵐ[volume.restrict (C i)] G i)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
    MemLp H p.q (volume.restrict K) := by
  have hl : LocallyIntegrableOn (fun y => ‖H y‖ ^ p.val) U volume := by
    intro y hy
    obtain ⟨i, hyi⟩ := mem_iUnion.mp (hcover hy)
    obtain ⟨D, a, b, hD, hc, hab, hs, hym⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder (hC i) ⟨y, hyi⟩
    have hsub : PParabolic.spaceTimeCylinder D a b ⊆ C i := by
      intro z hz
      exact hs ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      rfl
    have heq := (hHeq i).filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    rw [← hμ] at heq
    have hmemG : MemLp (G i) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
      ((hG i).2.2 D hD hc a b hab hs).gradient_memLp
    have hmem : MemLp H p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := (memLp_congr_ae heq).2 hmemG
    have hpow := hmem.norm_rpow p.q_ne_zero ENNReal.ofReal_ne_top
    have hi : Integrable (fun y => ‖H y‖ ^ p.val) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
      memLp_one_iff_integrable.mp (by simpa only [p.q_toReal] using hpow)
    refine ⟨PParabolic.spaceTimeCylinder D a b, nhdsWithin_le_nhds ((hD.prod isOpen_Ioo).mem_nhds hym), ?_⟩
    rw [IntegrableOn, ← hμ]
    exact hi
  have hi := hl.integrableOn_compact_subset hKU hK
  have hm := hHm.mono_measure (Measure.restrict_mono hKU le_rfl)
  apply (memLp_norm_rpow_iff hm p.q_ne_zero ENNReal.ofReal_ne_top).mp
  simpa only [p.q_toReal, ENNReal.div_self p.q_ne_zero ENNReal.ofReal_ne_top] using
    memLp_one_iff_integrable.mpr hi

/-- From an open cover of the original domain, select a countable subcover and
assemble the original value and its local physical gradients measurably. -/
private theorem raw_energy_countable_subcover_source {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {ι : Type*} (C : ι → Set (PParabolic.Space n × ℝ))
    (hC : ∀ i, IsOpen (C i)) (hCU : ∀ i, C i ⊆ U)
    (hcover : U ⊆ ⋃ i, C i) (u : PParabolic.Space n × ℝ → ℝ)
    (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : ∀ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (C i) u (G i)) :
    ∃ s : Set ι, s.Countable ∧ U = ⋃ i : s, C i.val ∧
      AEStronglyMeasurable u (volume.restrict U) ∧
      ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        AEStronglyMeasurable H (volume.restrict U) ∧
        ∀ i : s, H =ᵐ[volume.restrict (C i.val)] G i.val := by
  classical
  obtain ⟨s, hs, hsub⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover
    C hC hcover
  let I := s
  let : Countable I := hs.to_subtype
  have hwhole : U = ⋃ i : I, C i.val := by
    apply subset_antisymm
    · intro y hy
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hy)
      obtain ⟨his, hyi⟩ := mem_iUnion.mp hi
      exact mem_iUnion.mpr ⟨⟨i, his⟩, hyi⟩
    · exact iUnion_subset (fun i => hCU i.val)
  have hum : AEStronglyMeasurable u (volume.restrict U) := by
    rw [hwhole]
    exact aestronglyMeasurable_iUnion_iff.mpr (fun i : I => (hG i.val).1)
  obtain ⟨H, hHm, hHi⟩ := raw_energy_countable_gradient_glue_source p
    (fun i : I => C i.val) (fun i => hC i.val) u (fun i => G i.val) (fun i => hG i.val)
  refine ⟨s, hs, hwhole, hum, H, ?_, hHi⟩
  rwa [hwhole]

/-- Local weak inequalities imply the global inequality once the original local
Sobolev profiles have been assembled on the open domain. -/
private theorem weak_supersolution_of_local_cover_source {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u)
    {ι : Type*} (C : ι → Set (PParabolic.Space n × ℝ))
    (hC : ∀ i, IsOpen (C i)) (hCU : ∀ i, C i ⊆ U)
    (hcover : U ⊆ ⋃ i, C i) (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : ∀ i, PParabolic.IsWeakSupersolutionWith p (C i) u (G i)) :
    PParabolic.IsWeakSupersolution p U u := by
  classical
  obtain ⟨J, hJm, hJE, _, _⟩ :=
    PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hu
  have hJ : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u J :=
    ⟨hJm, fun D hD a b hab hc hs => (hJE D hD a b hab hc hs).1⟩
  refine ⟨hu, J, hJ, ?_⟩
  intro φ hφ
  have hcvr : tsupport φ.val ⊆ ⋃ i, C i := φ.property.2.2.trans hcover
  obtain ⟨s, hs⟩ := φ.property.2.1.elim_finite_subcover C hC hcvr
  let I := {i : ι // i ∈ s}
  let : Fintype I := inferInstanceAs (Fintype {i : ι // i ∈ s})
  obtain ⟨R, _, hR⟩ := φ.property.2.1.isBounded.exists_pos_norm_lt
  let W : I → Set (PParabolic.Space n × ℝ) := fun i => C i.val ∩ Metric.ball 0 R
  have hWcover : tsupport φ.val ⊆ ⋃ i : I, W i := by
    intro y hy
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hyi, by
      rw [Metric.mem_ball, dist_zero_right]
      exact hR y hy⟩
  obtain ⟨χ, hχ, hcχ, hsχ, hχ0, hχ1⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_joint_finite_smooth_partition φ.property.2.1 W
      (fun i => (hC i.val).inter Metric.isOpen_ball)
      (fun _ => Metric.isBounded_ball.subset inter_subset_right) hWcover
  let ψ : I → PParabolic.Space n × ℝ → ℝ := fun i y => χ i y * φ.val y
  have hψ (i : I) : ContDiff ℝ (⊤ : ℕ∞) (ψ i) := (hχ i).mul φ.property.1
  have hcψ (i : I) : HasCompactSupport (ψ i) := (hcχ i).mul_right
  have hsψ (i : I) : tsupport (ψ i) ⊆ C i.val :=
    tsupport_mul_subset_left.trans ((hsχ i).trans inter_subset_left)
  have hψ0 (i : I) (y : PParabolic.Space n × ℝ) : 0 ≤ ψ i y := mul_nonneg (hχ0 i y) (hφ y)
  have hsum : (∑ i, ψ i) = φ.val := by
    funext y
    simp only [Finset.sum_apply, ψ]
    rw [← Finset.sum_mul]
    by_cases hy : y ∈ tsupport φ.val
    · rw [hχ1 y hy, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  have hJlocal (i : I) : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (C i.val) u J := by
    refine ⟨hJ.1.mono_measure (Measure.restrict_mono (hCU i.val) le_rfl), ?_⟩
    intro D hD a b hab hc hsD
    exact hJ.2 D hD a b hab hc (hsD.trans (hCU i.val))
  have hEq (i : I) : J =ᵐ[volume.restrict (C i.val)] G i.val := by
    obtain ⟨K, _, _, _, huniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient
      p (hC i.val) u (hlocal i.val).1.localBochnerSobolev
    exact (huniq J (hJlocal i).1 (hJlocal i).2).1.symm.trans
      (huniq (G i.val) (hlocal i.val).1.coherent.1 (hlocal i.val).1.coherent.2).1
  have hpart (i : I) : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i)) volume ∧
      0 ≤ ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) y ∂volume := by
    let Ψ : PParabolic.Analysis.smoothTestSubmodule (C i.val) := ⟨ψ i, hψ i, hcψ i, hsψ i⟩
    have heq : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) =ᵐ[volume.restrict (C i.val)]
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u (G i.val) (ψ i) := by
      filter_upwards [hEq i] with y hy
      simp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, hy]
    have hi := (hlocal i.val).1.integrable_weakIntegrand (hC i.val) Ψ
    have hiJ : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i)) (volume.restrict (C i.val)) :=
      hi.congr heq.symm
    have hsupp : Function.support (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i)) ⊆ C i.val := by
      intro y hy
      by_contra hn
      exact hy (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u J (ψ i)
        (fun hh => hn (hsψ i hh)))
    refine ⟨(integrableOn_iff_integrable_of_support_subset hsupp).mp hiJ, ?_⟩
    have hsign := (hlocal i.val).2 Ψ (hψ0 i)
    have hlocalEq : (∫ y in C i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) y) =
        ∫ y in C i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u (G i.val) (ψ i) y := integral_congr_ae heq
    have hglobalEq : (∫ y in C i.val, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) y) =
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J (ψ i) y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u J (ψ i)
        (fun hh => hy (hsψ i hh))
    rw [← hglobalEq, hlocalEq]
    exact hsign
  have hglobal : (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J φ.val y) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u J φ.val y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u J φ.val
      (fun hh => hy (φ.property.2.2 hh))
  rw [hglobal, ← hsum, PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_sum_test p u J ψ (fun i => (hψ i).of_le (by simp)),
    integral_finsetSum _ (fun i _ => (hpart i).1)]
  exact Finset.sum_nonneg (fun i _ => (hpart i).2)

end Wiener.LocalEnergy.Weak

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff
namespace Wiener

/-- Finite spatial compact-support partition for a compact set. -/
private theorem spatial_finite_smooth_partition_source {n : ℕ} {ι : Type*} [Fintype ι]
    {K : Set (PParabolic.Space n)} (hK : IsCompact K) (V : ι → Set (PParabolic.Space n))
    (ho : ∀ i, IsOpen (V i)) (hb : ∀ i, Bornology.IsBounded (V i))
    (hcover : K ⊆ ⋃ i, V i) :
    ∃ χ : ι → PParabolic.Space n → ℝ,
      (∀ i, ContDiff ℝ ∞ (χ i)) ∧ (∀ i, HasCompactSupport (χ i)) ∧
      (∀ i, tsupport (χ i) ⊆ V i) ∧ (∀ i y, 0 ≤ χ i y) ∧
      (∀ y ∈ K, ∑ i, χ i y = 1) := by
  open scoped Manifold in
    obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
      (I := 𝓘(ℝ, PParabolic.Space n)) hK.isClosed V ho hcover
    refine ⟨fun i => f i, fun i => (f i).contMDiff.contDiff, ?_, hf,
      fun i y => f.nonneg i y, ?_⟩
    · intro i
      exact Metric.isCompact_iff_isClosed_bounded.mpr
        ⟨isClosed_tsupport _, (hb i).subset (hf i)⟩
    · intro y hy
      simpa only [finsum_eq_sum_of_fintype] using f.sum_eq_one hy

/-- Spatial distributional weak gradients glue across an arbitrary open cover
when the original value and gradient have the necessary global Lp bounds. -/
private theorem weak_gradient_of_open_cover_source {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) {ι : Type*}
    (C : ι → Set (PParabolic.Space n)) (hC : ∀ i, IsOpen (C i))
    (hCD : ∀ i, C i ⊆ D) (hcover : D ⊆ ⋃ i, C i)
    (u : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.Space n)
    (hu : PParabolic.FunctionSpaces.Internal.MemLpOn D p.q u) (hg : PParabolic.FunctionSpaces.Internal.GradMemLpOn D p.q g)
    (hw : ∀ i, PParabolic.FunctionSpaces.HasWeakGradientOn (C i) u g) : PParabolic.FunctionSpaces.HasWeakGradientOn D u g := by
  classical
  intro k φ hφ hc hs
  have hcvr : tsupport φ ⊆ ⋃ i, C i := hs.trans hcover
  obtain ⟨s, hsub⟩ := hc.isCompact.elim_finite_subcover C hC hcvr
  let I := {i : ι // i ∈ s}
  let : Fintype I := inferInstanceAs (Fintype {i : ι // i ∈ s})
  obtain ⟨R, _, hR⟩ := hc.isCompact.isBounded.exists_pos_norm_lt
  let V : I → Set (PParabolic.Space n) := fun j => C j.val ∩ Metric.ball 0 R
  have hvc : tsupport φ ⊆ ⋃ j : I, V j := by
    intro x hx
    obtain ⟨j, hjs, hxj⟩ := mem_iUnion₂.mp (hsub hx)
    exact mem_iUnion.mpr ⟨⟨j, hjs⟩, hxj, by
      rw [Metric.mem_ball, dist_zero_right]
      exact hR x hx⟩
  obtain ⟨χ, hχ, hcχ, hsχ, _, hχ1⟩ := spatial_finite_smooth_partition_source
    hc.isCompact V (fun j => (hC j.val).inter Metric.isOpen_ball)
    (fun _ => Metric.isBounded_ball.subset inter_subset_right) hvc
  let ψ : I → PParabolic.Space n → ℝ := fun j x => χ j x * φ x
  have hψ (j : I) : ContDiff ℝ (⊤ : ℕ∞) (ψ j) := (hχ j).mul hφ
  have hcψ (j : I) : HasCompactSupport (ψ j) := (hcχ j).mul_right
  have hsψ (j : I) : tsupport (ψ j) ⊆ C j.val :=
    tsupport_mul_subset_left.trans ((hsχ j).trans inter_subset_left)
  have hsum : (∑ j, ψ j) = φ := by
    funext x
    simp only [Finset.sum_apply, ψ]
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport φ
    · rw [hχ1 x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hpatch (j : I) :
      (∫ x in D, u x * fderiv ℝ (ψ j) x (PParabolic.FunctionSpaces.Internal.basisVec k)) =
        -(∫ x in D, g x k * ψ j x) := by
    have hsD : tsupport (fun x => fderiv ℝ (ψ j) x (PParabolic.FunctionSpaces.Internal.basisVec k)) ⊆ C j.val :=
      (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec k)).trans (hsψ j)
    have hl (S : Set (PParabolic.Space n)) (hS : C j.val ⊆ S) :
        (∫ x in S, u x * fderiv ℝ (ψ j) x (PParabolic.FunctionSpaces.Internal.basisVec k)) =
          ∫ x, u x * fderiv ℝ (ψ j) x (PParabolic.FunctionSpaces.Internal.basisVec k) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hS (hsD hh))), mul_zero]
    have hr (S : Set (PParabolic.Space n)) (hS : C j.val ⊆ S) :
        (∫ x in S, g x k * ψ j x) = ∫ x, g x k * ψ j x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport (fun hh => hx (hS (hsψ j hh))), mul_zero]
    rw [hl D (hCD j.val), hr D (hCD j.val),
      ← hl (C j.val) Subset.rfl, ← hr (C j.val) Subset.rfl]
    exact hw j.val k (ψ j) (hψ j) (hcψ j) (hsψ j)
  have hleft (j : I) : Integrable (fun x => u x * fderiv ℝ (ψ j) x (PParabolic.FunctionSpaces.Internal.basisVec k))
      (volume.restrict D) := by
    apply PParabolic.FunctionSpaces.Internal.integrable_mul_test_of_memLp hD p hu
    · exact ((hψ j).continuous_fderiv (by simp)).clm_apply continuous_const
    · exact (hcψ j).fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec k)
    · exact (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec k)).trans ((hsψ j).trans (hCD j.val))
  have hright (j : I) : Integrable (fun x => g x k * ψ j x) (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.integrable_mul_test_of_memLp hD p (hg k) (hψ j).continuous (hcψ j)
      ((hsψ j).trans (hCD j.val))
  have hd (x : PParabolic.Space n) : fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec k) = ∑ j, fderiv ℝ (ψ j) x (PParabolic.FunctionSpaces.Internal.basisVec k) := by
    rw [← hsum, fderiv_sum (fun j _ => ((hψ j).differentiable (by simp) x))]
    simp only [sum_apply]
  have hleftsum : (fun x => u x * fderiv ℝ φ x (PParabolic.FunctionSpaces.Internal.basisVec k)) =
      fun x => ∑ j, u x * fderiv ℝ (ψ j) x (PParabolic.FunctionSpaces.Internal.basisVec k) := by
    funext x
    rw [hd x, Finset.mul_sum]
  have hrightsum : (fun x => g x k * φ x) = fun x => ∑ j, g x k * ψ j x := by
    funext x
    rw [← hsum]
    simp only [Finset.sum_apply, Finset.mul_sum]
  rw [hleftsum, hrightsum, integral_finsetSum _ (fun j _ => hleft j),
    integral_finsetSum _ (fun j _ => hright j), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => hpatch j)

end Wiener

namespace Wiener.LocalEnergy.Weak
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal ContDiff

/-- The original locally bounded value and its local raw-energy gradients
glue to one raw energy field on the whole original open set. -/
private theorem raw_energy_of_locally_bounded_open_cover_source {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (_hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M)
    {ι : Type*} (C : ι → Set (PParabolic.Space n × ℝ))
    (hC : ∀ i, IsOpen (C i)) (hCU : ∀ i, C i ⊆ U)
    (hcover : U ⊆ ⋃ i, C i) (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : ∀ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (C i) u (G i)) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u H := by
  classical
  obtain ⟨s, hs, hwhole, hum, H, hHm, hHi⟩ :=
    raw_energy_countable_subcover_source p C hC hCU hcover u G hG
  let I := s
  let : Countable I := hs.to_subtype
  have hcvrI : U ⊆ ⋃ i : I, C i.val := hwhole.subset
  have hgradK (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :
      MemLp H p.q (volume.restrict K) :=
    glued_gradient_memLp_compact_source p (fun i : I => C i.val) (fun i => hC i.val)
      hcvrI u (fun i => G i.val) (fun i => hG i.val) H hHm hHi K hK hKU
  refine ⟨H, hum, hHm, ?_⟩
  intro D hD hc a b hab hDU
  let K : Set (PParabolic.Space n × ℝ) := closure D ×ˢ Icc a b
  have hK : IsCompact K := hc.prod isCompact_Icc
  have hKU : K ⊆ U := hDU
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict K := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    apply Measure.restrict_mono _ le_rfl
    intro z hz
    exact ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  have hval : MemLp u p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    (locally_bounded_value_memLp_compact_source p U u hum hloc K hK hKU).mono_measure hμ
  have hgrad : MemLp H p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := (hgradK K hK hKU).mono_measure hμ
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder D a b
  have hQopen : IsOpen Q := hD.prod isOpen_Ioo
  have hQU : Q ⊆ U := by
    intro z hz
    exact hDU ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩
  choose idx hidx using fun y : Q => mem_iUnion.mp (hcvrI (hQU y.property))
  have hy (y : Q) : y.val ∈ C (idx y).val ∩ Q := ⟨hidx y, y.property⟩
  choose E α β hE hcE hαβ hsub hyE using fun y : Q =>
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_point_interior_cylinder ((hC (idx y).val).inter hQopen) ⟨y.val, hy y⟩
  let W : Q → Set (PParabolic.Space n × ℝ) := fun y => PParabolic.spaceTimeCylinder (E y) (α y) (β y)
  have hWopen (y : Q) : IsOpen (W y) := (hE y).prod isOpen_Ioo
  have hWQ (y : Q) : W y ⊆ Q := by
    intro z hz
    exact (hsub y ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.le⟩).2
  have hWcvr : Q ⊆ ⋃ y : Q, W y := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hyE ⟨y, hy⟩⟩
  obtain ⟨t, ht, htcover⟩ := (HereditarilyLindelofSpace.isLindelof Q).elim_countable_subcover
    W hWopen hWcvr
  let J := t
  let : Countable J := ht.to_subtype
  have hJcvr : Q ⊆ ⋃ j : J, W j.val := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (htcover hy)
    obtain ⟨hjt, hyj⟩ := mem_iUnion.mp hj
    exact mem_iUnion.mpr ⟨⟨j, hjt⟩, hyj⟩
  have hEsub (j : J) : E j.val ⊆ D := by
    intro x hx
    have hmid : (α j.val + β j.val) / 2 ∈ Ioo (α j.val) (β j.val) := by
      constructor <;> linarith only [hαβ j.val]
    have hz : (x, (α j.val + β j.val) / 2) ∈ W j.val := ⟨hx, hmid⟩
    exact (hWQ j.val hz).1
  have hlocal (j : J) : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (E j.val) (α j.val) (β j.val) u H :=
    glued_gradient_energy_on_contained_cylinder_source p u (G (idx j.val).val) H
      (hG (idx j.val).val) (hHi (idx j.val)) (E j.val) (hE j.val) (hcE j.val)
      (α j.val) (β j.val) (hαβ j.val) (fun z hz => (hsub j.val hz).1)
  have htime (j : J) : ∀ᵐ τ ∂volume.restrict (Ioo a b),
      τ ∈ Ioo (α j.val) (β j.val) →
        PParabolic.FunctionSpaces.HasWeakGradientOn (E j.val) (fun x => u (x, τ)) (fun x i => H (x, τ) i) := by
    have hh := (ae_restrict_iff' measurableSet_Ioo).mp (hlocal j).weakGradient
    exact ae_mono Measure.restrict_le_self hh
  have hall : ∀ᵐ τ ∂volume.restrict (Ioo a b), ∀ j : J,
      τ ∈ Ioo (α j.val) (β j.val) →
        PParabolic.FunctionSpaces.HasWeakGradientOn (E j.val) (fun x => u (x, τ)) (fun x i => H (x, τ) i) :=
    ae_all_iff.mpr htime
  let : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr (hc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hvaltime := PParabolic.Analysis.Internal.ae_memLp_sections p hval
  have hgradtime := PParabolic.Analysis.Internal.ae_memLp_sections p hgrad
  refine ⟨hval, hgrad, ?_⟩
  filter_upwards [hall, hvaltime, hgradtime, ae_restrict_mem measurableSet_Ioo] with τ hτ hvτ hgτ hτab
  let Jτ := {j : J // τ ∈ Ioo (α j.val) (β j.val)}
  have hDcvr : D ⊆ ⋃ j : Jτ, E j.val.val := by
    intro x hx
    have hz : (x, τ) ∈ Q := ⟨hx, hτab⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hJcvr hz)
    exact mem_iUnion.mpr ⟨⟨j, hj.2⟩, hj.1⟩
  exact weak_gradient_of_open_cover_source p hD (fun j : Jτ => E j.val.val)
    (fun j => hE j.val.val) (fun j => hEsub j.val) hDcvr
    (fun x => u (x, τ)) (fun x i => H (x, τ) i)
    hvτ (fun k => hgτ.eval_piLp k) (fun j => hτ j.val j.property)



/-- The glued energy field agrees with every local physical gradient and
supplies the original local Bochner Sobolev membership. -/
theorem _root_.PParabolic.Obstacle.Internal.LocalEnergy.Weak.locally_bounded_energy_and_profiles_of_cover_source {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M)
    {ι : Type*} (C : ι → Set (PParabolic.Space n × ℝ))
    (hC : ∀ i, IsOpen (C i)) (hCU : ∀ i, C i ⊆ U)
    (hcover : U ⊆ ⋃ i, C i) (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hG : ∀ i, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (C i) u (G i)) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u H ∧
      (∀ i, H =ᵐ[volume.restrict (C i)] G i) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U u := by
  obtain ⟨H, hH⟩ := Wiener.LocalEnergy.Weak.raw_energy_of_locally_bounded_open_cover_source p hU u hloc
    C hC hCU hcover G hG
  refine ⟨H, hH, ?_, hH.localBochnerSobolev⟩
  intro i
  have he := Wiener.LocalEnergy.Weak.raw_energy_overlap_unique_source p hU (hC i) u H (G i) hH (hG i)
  simpa only [inter_eq_right.mpr (hCU i)] using he

/-- Local raw weak supersolutions on an open cover assemble to the complete
weak supersolution for the original locally bounded value on the open set. -/
private theorem locally_bounded_weak_of_open_cover_source {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M)
    {ι : Type*} (C : ι → Set (PParabolic.Space n × ℝ))
    (hC : ∀ i, IsOpen (C i)) (hCU : ∀ i, C i ⊆ U)
    (hcover : U ⊆ ⋃ i, C i) (G : ι → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hlocal : ∀ i, PParabolic.IsWeakSupersolutionWith p (C i) u (G i)) :
    PParabolic.IsWeakSupersolution p U u := by
  obtain ⟨H, hH⟩ := raw_energy_of_locally_bounded_open_cover_source p hU u hloc
    C hC hCU hcover G (fun i => (hlocal i).1)
  exact weak_supersolution_of_local_cover_source p hU u hH.localBochnerSobolev
    C hC hCU hcover G hlocal


/-- It suffices to construct the raw weak supersolution on one open
neighborhood of each point of the original open domain. -/
private theorem locally_bounded_weak_of_pointwise_local_source {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hloc : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M)
    (hlocal : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ z ∈ V ∧ V ⊆ U ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.IsWeakSupersolutionWith p V u G) :
    PParabolic.IsWeakSupersolution p U u := by
  classical
  choose V hV hzV hVU G hG using fun z : U => hlocal z.val z.property
  have hcover : U ⊆ ⋃ z : U, V z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩
  exact locally_bounded_weak_of_open_cover_source p hU u hloc V hV hVU hcover G hG

end Wiener.LocalEnergy.Weak

namespace Wiener.Comparison
open LocalEnergy.Weak

section FinalStagedInputs

/-- Assuming `hu` is superparabolic and `hb` gives local bounds on `U`, the
function `u` is a weak supersolution on `U`. -/
theorem _root_.PParabolic.IsSuperparabolic.isWeakSupersolution {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsSuperparabolic p U (fun z => (u z : EReal)))
    (hb : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ V ∩ U, |u y| ≤ M) :
    PParabolic.IsWeakSupersolution p U u := by
  classical
  apply Wiener.LocalEnergy.Weak.locally_bounded_weak_of_pointwise_local_source p hU u hb
  intro z hz
  let z0 : PParabolic.Space n × ℝ := (z.1, 0)
  let e := Homeomorph.addLeft z0
  let V : Set (PParabolic.Space n × ℝ) := e ⁻¹' U
  let v : PParabolic.Space n × ℝ → ℝ := fun y => u (e y)
  have hV : IsOpen V := hU.preimage e.continuous
  have hy : ((0 : PParabolic.Space n), z.2) ∈ V := by
    change z0 + (0, z.2) ∈ U
    have he : z0 + (0, z.2) = z := by
      apply Prod.ext <;> simp [z0]
    rw [he]
    exact hz
  have hv : PParabolic.IsSuperparabolic p V (fun y => (v y : EReal)) := by
    exact Wiener.Comparison.real_superparabolic_translate_space_source p U u hu z.1
  have hbV : ∀ y ∈ V, ∃ S : Set (PParabolic.Space n × ℝ), S ∈ 𝓝 y ∧
      ∃ M : ℝ, ∀ w ∈ S ∩ V, |v w| ≤ M := by
    intro y hyV
    obtain ⟨S, hS, M, hM⟩ := hb (e y) hyV
    refine ⟨e ⁻¹' S, e.continuous.continuousAt.preimage_mem_nhds hS, M, ?_⟩
    intro w hw
    exact hM (e w) ⟨hw.1, hw.2⟩
  obtain ⟨R, b, T, K, r, c, d, hR, hbT, hK, hQK, hKV, hWc, hWQ, hyW⟩ :=
    Wiener.Comparison.centered_compact_ball_cylinders_source V hV z.2 hy
  let W : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) r) c d
  have hWopen : IsOpen W := (PParabolic.Analysis.isOpen_euclideanBall (n := n) r).prod isOpen_Ioo
  obtain ⟨H, hH⟩ := Wiener.Comparison.superparabolic_ball_weak_of_local_bounds_source hn p hp V v hv hbV
    R b T hR hbT K hK hQK hKV r c d hWc hWQ
  let A : Set (PParabolic.Space n × ℝ) := (fun y => -z0+y) ⁻¹' W
  have hAopen : IsOpen A := hWopen.preimage (continuous_const.add continuous_id)
  have hzA : z ∈ A := by
    change -z0+z ∈ W
    have he : -z0+z = ((0 : PParabolic.Space n), z.2) := by
      apply Prod.ext <;> simp [z0]
    rw [he]
    exact hyW
  have hAU : A ⊆ U := by
    intro y hyA
    have hyW : -z0+y ∈ W := hyA
    have hyQ := hWQ (subset_closure hyW)
    have hyV := hKV (hQK hyQ)
    change z0+(-z0+y) ∈ U at hyV
    simpa only [add_neg_cancel_left] using hyV
  have htranslated := (PParabolic.IsWeakSupersolutionWith.Internal.translate (hu := hH) (-z0))
  have heq : (fun y => v (-z0+y)) = u := by
    funext y
    change u (z0+(-z0+y)) = u y
    rw [add_neg_cancel_left]
  change PParabolic.IsWeakSupersolutionWith p A (fun y => v (-z0+y)) (fun y => H (-z0+y)) at htranslated
  rw [heq] at htranslated
  exact ⟨A, hAopen, hzA, hAU, (fun y => H (-z0+y)), htranslated⟩

end FinalStagedInputs

end Wiener.Comparison
