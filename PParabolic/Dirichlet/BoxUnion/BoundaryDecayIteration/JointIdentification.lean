/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.LocalCylinder
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.RawEnergy
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.GradientUnique
import Mathlib.MeasureTheory.Integral.Prod
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- The original coherent gradient agrees with a joint Sobolev representative
of the same original function, on almost every source slice. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_original_gradient_eq_joint {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (a b : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.spaceTimeCylinder D a b) u)
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) u G)
    (V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
    (H : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n)
    (hV : MemLp V p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b))
    (hH : MemLp H p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b))
    (hweak : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => V (x,t)) (fun x i => H (x,t) i))
    (hvalue : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, V (x,t) = u (x,t.val)) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      G (x,t.val) = H (x,t) := by
  obtain ⟨v,g,hE,hv,hg⟩ := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_raw_energy_of_joint_sections p D a b V H hV hH hweak
  have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hsliceT : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t.val) = u (x,t.val) := by
    filter_upwards [hvalue] with t ht
    filter_upwards [ht] with x hx
    exact (hv t x).trans hx
  have hslice : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t) = u (x,t) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := a) (T := b)
      (P := fun t => ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t) = u (x,t))).mp hsliceT
  have hvm : AEStronglyMeasurable v (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := hE.value_memLp.aestronglyMeasurable
  have hum : AEStronglyMeasurable u (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    rw [hmeasure]
    exact hu.1
  have hvs := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hvm.ae_eq_mk
  have hus := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hum.ae_eq_mk
  have hmksec : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      hvm.mk v (x,t) = hum.mk u (x,t) := by
    filter_upwards [hslice,hvs,hus] with t ht hv' hu'
    filter_upwards [ht,hv',hu'] with x hx hxv hxu
    exact hxv.symm.trans (hx.trans hxu)
  have hm : MeasurableSet {z : PParabolic.Space n × ℝ | hvm.mk v z = hum.mk u z} :=
    measurableSet_eq_fun hvm.stronglyMeasurable_mk.measurable hum.stronglyMeasurable_mk.measurable
  have hmk : hvm.mk v =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] hum.mk u :=
    (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hmksec)
  have heq : v =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b] u := hvm.ae_eq_mk.trans (hmk.trans hum.ae_eq_mk.symm)
  have hE' : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u g := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hE) heq Filter.EventuallyEq.rfl)
  have hcoh : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) u g := by
    refine ⟨?_,?_⟩
    · rw [← hmeasure]
      exact hE'.gradient_memLp.aestronglyMeasurable
    · intro U hU c d hcd hcompact hsub
      by_cases hn : U.Nonempty
      · obtain ⟨x,hx⟩ := hn
        have htime : Ioo c d ⊆ Ioo a b := by
          intro t ht
          exact (hsub (subset_closure (show (x,t) ∈ PParabolic.spaceTimeCylinder U c d from ⟨hx,ht⟩))).2
        have hspace : U ⊆ D := by
          intro y hy
          have hmid : (c+d)/2 ∈ Ioo c d := by constructor <;> linarith
          exact (hsub (subset_closure (show (y,(c+d)/2) ∈ PParabolic.spaceTimeCylinder U c d from ⟨hy,hmid⟩))).1
        exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE') hspace htime)
      · have hUempty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
        subst U
        have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (∅ : Set (PParabolic.Space n)) c d = 0 := by
          simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.restrict_empty,Measure.zero_prod]
        refine ⟨by rw [hμ]; exact memLp_measure_zero,by rw [hμ]; exact memLp_measure_zero,?_⟩
        filter_upwards with t
        intro i φ _ _ _
        simp only [Measure.restrict_empty,integral_zero_measure,neg_zero]
  have hcompare := PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_coherent_gradients_equal_slices p hD a b u G g hu hG hcoh
  filter_upwards [hcompare] with t ht
  filter_upwards [ht] with x hx
  exact hx.trans (hg t x)
end Wiener.Resolutivity.Dirichlet
