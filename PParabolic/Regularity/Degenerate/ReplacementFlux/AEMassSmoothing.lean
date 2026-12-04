/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.OptimizedLocal
public import PParabolic.Regularity.Degenerate.ReplacementFlux.AEOpenCover
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity

/-- Actual bounded raw homogeneous data have a common AE interior mass bound
on the WHOLE original slab. A countable open subcover is constructed; no
continuous representative, terminal value or supplied global bound is used. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_ae_interior_mass_smoothing_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (R b T S : ℝ), 0 < R → b < T → 0 < S →
      ∀ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (4*R)) b T V G →
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall (4*R)) b T V G → ∀ M : ℝ,
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) b T, 0 ≤ V y ∧ V y ≤ M) →
      (∀ᵐ t ∂volume.restrict (Ioo b T), ∫ x in PParabolic.euclideanBall (4*R), V (x,t) ≤ S) →
      (T-b)*S^(p.val-2) ≤ c*R^((n:ℝ)*(p.val-2)+p.val) →
      ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (3*R)) b T,
        V y ≤ C*(y.2-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))*S^(p.val/((n:ℝ)*(p.val-2)+p.val)) := by
  obtain ⟨C,hC,H⟩ := PParabolic.Regularity.Internal.Necessity.exists_optimized_local_mass_constant n hn p hp
  refine ⟨(16:ℝ)^(-((n:ℝ)*(p.val-2)+p.val)),C,Real.rpow_pos_of_pos (by norm_num) _,hC,?_⟩
  intro R b T S hR hbt hS V G hraw hweak M hr hm hsmall
  let lambda := (n:ℝ)*(p.val-2)+p.val
  have hL : 0 < lambda := add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hp.le)) p.pos
  let I := (PParabolic.euclideanBall (n := n) (3*R)) × (Ioo 0 (T-b))
  let r : I → ℝ := fun i => (i.2.val*S^(p.val-2))^(1/lambda)
  have hrpos (i : I) : 0 < r i := Real.rpow_pos_of_pos
    (mul_pos i.2.property.1 (Real.rpow_pos_of_pos hS _)) _
  let U : I → Set (PParabolic.Space n × ℝ) := fun i =>
    PParabolic.FunctionSpaces.quantitativePhysicalBall i.1.val (r i) ×ˢ Ioo (b+3*i.2.val/4) (b+i.2.val)
  have hU (i : I) : IsOpen (U i) := (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall _ _).prod isOpen_Ioo
  let K := (PParabolic.euclideanBall (n := n) (3*R)) ×ˢ Ioo b T
  have hKm : MeasurableSet K := (PParabolic.Analysis.isOpen_euclideanBall _).measurableSet.prod measurableSet_Ioo
  have hcover : K ⊆ ⋃ i, U i := by
    intro y hy
    have ht : 0 < y.2-b := by linarith [hy.2.1]
    have hgap : y.2-b < min (4*(y.2-b)/3) (T-b) := lt_min (by linarith) (by linarith [hy.2.2])
    obtain ⟨tau,htau1,htau2⟩ := exists_between hgap
    let i : I := (⟨y.1,hy.1⟩,⟨tau,ht.trans htau1,htau2.trans_le (min_le_right _ _)⟩)
    apply mem_iUnion.mpr
    refine ⟨i,?_,?_,?_⟩
    · change PParabolic.spatialLength (y.1-y.1) < r i
      simpa only [sub_self,PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVec,WithLp.toLp_zero,norm_zero] using hrpos i
    · change b+3*tau/4 < y.2
      have hh := htau2.trans_le (min_le_left _ _)
      linarith
    · change y.2 < b+tau
      linarith
  have hP (i : I) : ∀ᵐ y ∂(volume.prod volume).restrict (U i),
      V y ≤ C*(y.2-b)^(-(n:ℝ)/lambda)*S^(p.val/lambda) := by
    have hl := H R b T S hR hbt hS V G hraw hweak M hr hm hsmall i.2.val i.2.property i.1.val i.1.property
    dsimp only at hl
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict] at hl
    filter_upwards [hl,ae_restrict_mem (hU i).measurableSet] with y hy hym
    have ht : 0 < y.2-b := by
      have hh : b+3*i.2.val/4 < y.2 := hym.2.1
      linarith [i.2.property.1]
    have htime : y.2-b ≤ i.2.val := by
      have hh : y.2 < b+i.2.val := hym.2.2
      linarith
    have hpow := Real.rpow_le_rpow_of_nonpos ht htime
      (show -(n:ℝ)/lambda ≤ 0 from div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) hL.le)
    exact hy.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (Real.rpow_nonneg hS.le _))
  have hall := PParabolic.Regularity.Internal.Necessity.ae_restrict_of_open_cover (volume.prod volume) K
    (HereditarilyLindelofSpace.isLindelof K) hKm U hU hcover
    (fun y => V y ≤ C*(y.2-b)^(-(n:ℝ)/lambda)*S^(p.val/lambda)) hP
  simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict] using hall
end Wiener.Necessity
