/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.JointEntropyPrimitives
import PParabolic.Equation.Weak.Basic.MeasureAdapters
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.Evolution
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- The primitive of the actual continuous path admits an integrable zero
extension whose spatial sections are the literal entropy primitives. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_global_entropy_primitive {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hDb : Bornology.IsBounded D) {b T ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (Z : PParabolic.FunctionSpaces.Evolution.HPath D b T) :
    ∃ W : PParabolic.Space n × ℝ → ℝ,
      Integrable W volume ∧
      (∀ y, y ∉ D ×ˢ Ioo b T → W y = 0) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        W (x,t.val) = ∫ r in (0 : ℝ)..(Z.interior t x), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r := by
  classical
  have hs := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd36_source_joint_entropy_primitives hDb Z
  obtain ⟨S,_hS,hS2,hsect,hprims,_hweighted⟩ := hs
  have hprim := (hprims ε hε).2 δ hδ
  let V : PParabolic.Space n × ℝ → ℝ := fun y =>
    if ht : y.2 ∈ Ioo b T then ∫ r in (0 : ℝ)..S (y.1,⟨y.2,ht⟩), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r else 0
  have hVinner : MemLp (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => V (y.1,y.2.val)) 1
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have hm : MemLp (fun y => ∫ r in (0 : ℝ)..S y, PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) 1
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := memLp_one_iff_integrable.mpr hprim
    apply MemLp.ae_eq _ hm
    exact Eventually.of_forall fun y => by
      obtain ⟨x,t⟩ := y
      change (∫ r in (0 : ℝ)..S (x,t), PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.entropySlopeApprox ε δ r) = V (x,t.val)
      dsimp only [V]
      rw [dif_pos t.property]
  have hVcyl : MemLp V 1 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp hVinner
  let W := (D ×ˢ Ioo b T).indicator V
  have hW : MemLp W 1 volume := by
    apply (memLp_indicator_iff_restrict (hD.measurableSet.prod measurableSet_Ioo).nullMeasurableSet).mpr
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] using hVcyl
  refine ⟨W,memLp_one_iff_integrable.mp hW,?_,?_⟩
  · intro y hy
    exact indicator_of_notMem hy V
  · filter_upwards [hsect] with t ht
    filter_upwards [ht,ae_restrict_mem hD.measurableSet] with x hx hxD
    change (D ×ˢ Ioo b T).indicator V (x,t.val) = _
    rw [indicator_of_mem (show (x,t.val) ∈ D ×ˢ Ioo b T from ⟨hxD,t.property⟩)]
    dsimp only [V]
    rw [dif_pos t.property]
    rw [hx]

end Wiener.Resolutivity.Dirichlet
end
