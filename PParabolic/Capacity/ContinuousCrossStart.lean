/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Penalty.PenaltyCrossStart
public import PParabolic.Capacity.ReductionAndPenaltyConvergence
import PParabolic.Capacity.Infrastructure.Necessity.StepOneFixedTail
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open Wiener.Evolution.Penalty Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Capacity

private theorem ae_cylinder_le_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t.val) ≤ w (x,t.val)) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), v z ≤ w z := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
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

/-- Starting the penalty evolution earlier does not change the continuous
finite-cylinder obstacle reduction on the later cylinder. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.continuous_obstacle_finite_cross_start {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b₀ b c T a : ℝ) (hR : 0 < R) (hbb : b₀ < b) (hbc : b < c)
    (hcT : c < T) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψa : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b₀ T) ψ z =
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ψ z := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q₀ := PParabolic.spaceTimeCylinder D b₀ T
  let Q := PParabolic.spaceTimeCylinder D b T
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hQQ₀ : Q ⊆ Q₀ := by
    intro z hz
    exact ⟨hz.1,hbb.trans hz.2.1,hz.2.2⟩
  have hb₀c : b₀ < c := hbb.trans hbc
  have hbT : b < T := hbc.trans hcT
  have hb₀T : b₀ < T := hbb.trans hbT
  have hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    rcases hp with h | h
    · exact h.1
    · have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hd : 0 < (n : ℝ) + 1 := by positivity
      have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
        apply (div_lt_iff₀ hd).2
        nlinarith
      exact hfrac.trans h
  have hsψ₀ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder D b₀ c := by
    intro z hz
    have h := hsψ hz
    exact ⟨h.1,hbb.trans h.2.1,h.2.2⟩
  obtain ⟨U₀,hU₀cont,_he0,_hae0,hred₀,hp₀,P₀,v₀,G₀,_H₀,_ν₀,_μ₀,
    hpaths₀,hraw₀,hshare₀,_hsource₀,_hrawlimit₀,hsup₀,_hrest₀⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_source_identification hn p hp R b₀ c a T
      hR hb₀c ha hb₀T hcT ψ hψ hcψ hsψ₀ hψa
  obtain ⟨U,hUcont,_he,_hae,hred,hp₁,P,v,G,_H,_ν,_μ,
    hpaths,hraw,hshare,_hsource,_hrawlimit,hsup,_hrest⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_source_identification hn p hp R b c a T
      hR hbc ha hbT hcT ψ hψ hcψ hsψ hψa
  have hpath (j : ℕ) : PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath (P₀ j) hbb.le le_rfl = P j := by
    obtain ⟨hpE,u₀,u,hu₀,hu,_hzero,hagree⟩ :=
      PParabolic.Obstacle.Internal.Evolution.Penalty.penalty_cross_start_source hn p hpc R b₀ b c T a hR hbb hbc hcT ha ψ hψ hcψ hsψ hψa
        (j+1) (by omega)
    have h0 : P₀ j = u₀ := by
      apply PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hpE hb₀T
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b₀) (T := T) (j+1) a ha ψ hψ hψa)
      · exact hpaths₀ j
      · exact hu₀
    have h1 : P j = u := by
      apply PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.eq hpE hbT
        (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty_bounded_reaction (D := D) (b := b) (T := T) (j+1) a ha ψ hψ hψa)
      · exact hpaths j
      · exact hu
    rw [← h0, ← h1] at hagree
    exact hagree
  have hsections (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      v₀ j (x,t.val) = v j (x,t.val) := by
    have hshift := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hbb.le (le_rfl : T ≤ T)
    filter_upwards [hshift.ae (hshare₀ j),hshare j] with t ht₀ ht
    have hslice := congrArg (fun u : PParabolic.FunctionSpaces.Evolution.HPath D b T => u.interior t) (hpath j)
    have hslice' : (P₀ j).interior (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbb.le le_rfl t) =
        (P j).interior t := hslice
    rw [hslice'] at ht₀
    filter_upwards [ht₀,ht] with x hx hy
    exact hx.trans hy.symm
  have hvEq (j : ℕ) : v₀ j =ᵐ[volume.restrict Q] v j := by
    have hm₀ : AEStronglyMeasurable (v₀ j) (volume.restrict Q) :=
      (hraw₀ j).1.1.mono_measure (Measure.restrict_mono hQQ₀ le_rfl)
    have hm : AEStronglyMeasurable (v j) (volume.restrict Q) := (hraw j).1.1
    have hlo := Wiener.Capacity.ae_cylinder_le_of_sections D b T (v₀ j) (v j) hm₀ hm
      ((hsections j).mono fun _ h => h.mono fun _ he => he.le)
    have hhi := Wiener.Capacity.ae_cylinder_le_of_sections D b T (v j) (v₀ j) hm hm₀
      ((hsections j).mono fun _ h => h.mono fun _ he => he.ge)
    filter_upwards [hlo,hhi] with z h₁ h₂
    exact le_antisymm h₁ h₂
  have hUeq : U₀ =ᵐ[volume.restrict Q] U := by
    have hsup₀' := hsup₀.filter_mono (ae_mono (Measure.restrict_mono hQQ₀ le_rfl))
    filter_upwards [hsup₀',hsup,ae_all_iff.mpr hvEq] with z h₀ h hseq
    have heq : (fun j => v₀ j z) = (fun j => v j z) := funext hseq
    rw [heq] at h₀
    exact h₀.symm.trans h
  have hcont₀ : ContinuousOn U₀ Q := hU₀cont.mono (by
    intro z hz
    exact ⟨subset_closure hz.1,(hbb.le.trans hz.2.1.le),hz.2.2.le⟩)
  have hcont : ContinuousOn U Q := hUcont.mono (by
    intro z hz
    exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩)
  have hpoint := Measure.eqOn_open_of_ae_eq hUeq hQ hcont₀ hcont
  intro z hz
  calc
    PParabolic.Supersolutions.Comparison.pointwiseReduction p Q₀ ψ z = (U₀ z : EReal) := (hred₀ z (hQQ₀ hz)).1
    _ = (U z : EReal) := congrArg (fun r : ℝ => (r : EReal)) (hpoint hz)
    _ = PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z := (hred z hz).1.symm

end Wiener.Capacity
