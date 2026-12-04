/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
public import PParabolic.Equation.Weak.Basic.Adapters
public import PParabolic.Equation.Weak.ForcedEnergyEquation
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Singular
end Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular.Lower
end Wiener.LocalEnergy.Singular.Lower


/-! AE slice order for actual joint measurable representatives. -/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Singular.Lower

/-- Joint measurability makes almost-everywhere spatial order a product order. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f g : α × β → ℝ}
    (hf : AEStronglyMeasurable f (μ.prod ν))
    (hg : AEStronglyMeasurable g (μ.prod ν))
    (hsec : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, f (x,t) ≤ g (x,t)) :
    f ≤ᵐ[μ.prod ν] g := by
  have hmax : (fun y => max (f y) (g y)) =ᵐ[μ.prod ν] g :=
    PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections (continuous_max.comp_aestronglyMeasurable (hf.prodMk hg)) hg
      (hsec.mono fun _ ht => ht.mono fun _ hx => max_eq_right hx)
  exact hmax.mono fun _ hy => (le_max_left _ _).trans hy.le


/-- Product cylinder measure is literal ambient volume restricted to the cylinder. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict {n : ℕ} (U : Set (PParabolic.Space n)) (a b : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a b = volume.restrict (PParabolic.spaceTimeCylinder U a b) := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict]
  rfl

/-- A raw slice lower bound on an open time neighborhood gives its continuous
profile at every point, without evaluating any exceptional raw time slice. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Singular.Lower.continuous_time_lower_le_essLiminf {n : ℕ}
    (D : Set (PParabolic.Space n × ℝ)) (U : Set (PParabolic.Space n)) (hU : IsOpen U)
    (a b : ℝ) (V : PParabolic.Space n × ℝ → ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hV : AEStronglyMeasurable V (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a b))
    (hbound : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∀ᵐ x ∂volume.restrict U, f t ≤ V (x,t))
    (z : D) (hz : z.val ∈ PParabolic.spaceTimeCylinder U a b) :
    (f z.val.2 : EReal) ≤ PParabolic.essLiminf D V z := by
  have hraw : (fun y : PParabolic.Space n × ℝ => f y.2) ≤ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure U a b] V :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.ae_le_of_spatial_sections (hf.comp continuous_snd).aestronglyMeasurable hV hbound
  rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict] at hraw
  have hlocal : ∀ᵐ y ∂(volume.restrict D).restrict (PParabolic.spaceTimeCylinder U a b),
      f y.2 ≤ V y :=
    ae_mono (Measure.restrict_mono le_rfl Measure.restrict_le_self) hraw
  exact PParabolic.Analysis.LocalEnergy.Singular.Lower.continuous_lower_le_essLiminf D V (fun y => f y.2) z
    (PParabolic.spaceTimeCylinder U a b) ((hU.prod isOpen_Ioo).mem_nhds hz)
    (hf.comp continuous_snd).continuousAt hlocal

/-- Measurable raw fields representing one actual H path have identical full
canonical lower limits. Only AE time sharing is needed. -/
theorem _root_.PParabolic.Regularity.LocalEnergy.Singular.Lower.essLiminf_eq_of_path_representatives {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (V W : PParabolic.Space n × ℝ → ℝ)
    (hV : AEStronglyMeasurable V (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hW : AEStronglyMeasurable W (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hVP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (P.interior t : PParabolic.Space n → ℝ))
    (hWP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => W (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (P.interior t : PParabolic.Space n → ℝ))
    (z : PParabolic.spaceTimeCylinder D b T) :
    PParabolic.essLiminf (PParabolic.spaceTimeCylinder D b T) V z =
      PParabolic.essLiminf (PParabolic.spaceTimeCylinder D b T) W z := by
  have htime : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => W (x,t.val)) := by
    filter_upwards [hVP,hWP] with t htV htW
    exact htV.trans htW.symm
  have hreal : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (fun x => V (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => W (x,t)) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp htime
  have hjoint := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_eq_of_spatial_sections hV hW hreal
  change V =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T] W at hjoint
  rw [PParabolic.Regularity.LocalEnergy.Singular.Lower.cylinderMeasure_eq_restrict] at hjoint
  exact PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_congr_ae (PParabolic.spaceTimeCylinder D b T) hjoint z
end Wiener.LocalEnergy.Singular.Lower
