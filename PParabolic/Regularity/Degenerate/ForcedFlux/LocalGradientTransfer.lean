/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.LocalSobolevCoherence
public import PParabolic.Analysis.Geometry.EuclideanBall
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
namespace Wiener.Necessity
open LocalEnergy.Weak
/-- Literal product-volume restriction identity. -/
private theorem raw_cylinderMeasure_eq_restrict {n : ℕ} (D : Set (PParabolic.Space n)) (b T : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D b T) := by
  change (volume.restrict D).prod (volume.restrict (Ioo b T)) =
    (volume.prod volume).restrict (D ×ˢ Ioo b T)
  exact Measure.prod_restrict _ _
/-- Local raw gradients of equal values agree throughout the full original
interior time window on a compactly contained ball. Rational intervals exhaust
the time window; no endpoint regularity or supplied gradient equality. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.replacement_local_gradient_transfer {n : ℕ} (p : PParabolic.Exponent)
    (R : ℝ) (hR : 0 < R) (b T : ℝ)
    (V W : PParabolic.Space n × ℝ → ℝ) (G H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hV : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.euclideanBall (4*R)) b T V G)
    (hW : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p (PParabolic.euclideanBall (4*R)) b T W H)
    (he : V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (4*R)) b T] W) :
    G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (2*R)) b T] H := by
  let B := PParabolic.euclideanBall (n := n) (2*R)
  have hBD : B ⊆ PParabolic.euclideanBall (4*R) := by
    intro x hx
    change PParabolic.spatialLength x < 4*R
    change PParabolic.spatialLength x < 2*R at hx
    linarith
  have hcBD : closure B ⊆ PParabolic.euclideanBall (4*R) := by
    intro x hx
    have hx' : PParabolic.spatialLength x ≤ 2*R := by
      have hc : closure B ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ 2*R} := closure_minimal (fun x hx => (show PParabolic.spatialLength x < 2*R from hx).le) (isClosed_le (show Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) from by
        simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm) continuous_const)
      exact hc hx
    change PParabolic.spatialLength x < 4*R
    linarith
  let I := {ac : ℚ × ℚ // b < (ac.1:ℝ) ∧ (ac.1:ℝ) < (ac.2:ℝ) ∧ (ac.2:ℝ) < T}
  have hcover : PParabolic.spaceTimeCylinder B b T = ⋃ i : I, PParabolic.spaceTimeCylinder B (i.val.1:ℝ) (i.val.2:ℝ) := by
    ext y
    constructor
    · intro hy
      obtain ⟨a,hba,hat⟩ := exists_rat_btwn hy.2.1
      obtain ⟨c,htc,hcT⟩ := exists_rat_btwn hy.2.2
      exact mem_iUnion.mpr ⟨⟨(a,c),hba,hat.trans htc,hcT⟩,hy.1,hat,htc⟩
    · intro hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact ⟨hi.1,i.property.1.trans hi.2.1,hi.2.2.trans i.property.2.2⟩
  rw [Wiener.Necessity.raw_cylinderMeasure_eq_restrict,hcover]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro i
  have ht : Ioo (i.val.1:ℝ) (i.val.2:ℝ) ⊆ Ioo b T :=
    fun _ hy => ⟨i.property.1.trans hy.1,hy.2.trans i.property.2.2⟩
  have h0 := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hV) hBD ht)
  have h1 := hW.localEnergy B (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isBounded_euclideanBall _).isCompact_closure hcBD
    (i.val.1:ℝ) (i.val.2:ℝ) i.property.1 i.property.2.1 i.property.2.2
  have he' := ae_mono (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono hBD ht) he
  have hh := (PParabolic.Equation.Internal.SobolevFoundations.energy_overlap_unique p (PParabolic.Analysis.isOpen_euclideanBall _) (PParabolic.Analysis.isOpen_euclideanBall _)
    W G H ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := h0) he' EventuallyEq.rfl)) h1).1
  have hh' : G =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B (i.val.1:ℝ) (i.val.2:ℝ)] H := by
    simpa only [inter_self,max_self,min_self] using hh
  rw [Wiener.Necessity.raw_cylinderMeasure_eq_restrict] at hh'
  exact hh' 
end Wiener.Necessity
