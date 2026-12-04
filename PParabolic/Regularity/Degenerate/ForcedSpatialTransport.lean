/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.AffineHarnackData
public import PParabolic.Equation.Scaling.Equation
public import PParabolic.Equation.Scaling.Norms
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

/-- Spatial recentering preserves the actual restricted space-time measure. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.map_spatial_translate_restrict {n : ℕ} (x0 : PParabolic.Space n)
    (U : Set (PParabolic.Space n × ℝ)) :
    Measure.map (fun z : PParabolic.Space n × ℝ => (x0+z.1,z.2))
      (volume.restrict ((fun z : PParabolic.Space n × ℝ => (x0+z.1,z.2)) ⁻¹' U)) =
      volume.restrict U := by
  let e := Homeomorph.addLeft (x0,(0:ℝ))
  have hm := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpaceTime_restrict x0 0
    zero_lt_one zero_lt_one univ univ
  simp only [preimage_univ,Measure.restrict_univ] at hm
  have hfun : (fun z : PParabolic.Space n × ℝ => (x0+z.1,z.2)) =
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime x0 0 1 1 := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,
      one_smul,one_mul,zero_add]
  have hglobal : Measure.map (fun z : PParabolic.Space n × ℝ => (x0+z.1,z.2)) volume = volume := by
    rw [hfun]
    simpa only [one_pow,one_mul,inv_one,ENNReal.ofReal_one,one_smul,
      ← Measure.volume_eq_prod] using hm
  have h := e.toMeasurableEquiv.restrict_map volume U
  change (Measure.map (fun z : PParabolic.Space n × ℝ => (x0+z.1,0+z.2)) volume).restrict U =
    Measure.map (fun z : PParabolic.Space n × ℝ => (x0+z.1,0+z.2))
      (volume.restrict ((fun z : PParabolic.Space n × ℝ => (x0+z.1,0+z.2)) ⁻¹' U)) at h
  simp only [zero_add] at h
  rw [← h,hglobal]

/-- Spatial recentering transports the forced equation with its literal source. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.forced_equation_spatial_translate {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u f : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (heq : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G Φ.val z) = ∫ z in U, f z*Φ.val z)
    (x0 : PParabolic.Space n) :
    ∀ Φ : PParabolic.Analysis.smoothTestSubmodule ((fun z : PParabolic.Space n × ℝ => (x0+z.1,z.2)) ⁻¹' U),
      (∫ z in ((fun z : PParabolic.Space n × ℝ => (x0+z.1,z.2)) ⁻¹' U),
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (x0+z.1,z.2))
          (fun z => G (x0+z.1,z.2)) Φ.val z) =
      ∫ z in ((fun z : PParabolic.Space n × ℝ => (x0+z.1,z.2)) ⁻¹' U),
        f (x0+z.1,z.2)*Φ.val z := by
  intro Φ
  let e := Homeomorph.addLeft (x0,(0:ℝ))
  let ψf := PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 0 1 1 Φ.val
  have he : ψf = Φ.val ∘ e.symm := by
    funext z
    simp only [ψf,PParabolic.Equation.LocalEnergy.Scaling.pushedTest,inv_one,one_smul,sub_zero,div_one,
      Function.comp_apply]
    change Φ.val (z.1-x0,z.2) = Φ.val (-x0+z.1,-0+z.2)
    rw [neg_zero,zero_add,sub_eq_add_neg,add_comm z.1]
  have hψ : ψf ∈ PParabolic.Analysis.smoothTestSubmodule U := by
    refine ⟨Φ.property.1.comp (by fun_prop),?_,?_⟩
    · rw [he]
      exact Φ.property.2.1.comp_homeomorph e.symm
    · rw [he,tsupport_comp_eq_preimage]
      intro z hz
      have ht := Φ.property.2.2 hz
      change (x0+(e.symm z).1,(e.symm z).2) ∈ U at ht
      have hh : (x0+(e.symm z).1,(e.symm z).2) = z := by
        have hh := e.apply_symm_apply z
        change (x0+(e.symm z).1,0+(e.symm z).2) = z at hh
        simpa only [zero_add] using hh
      rwa [hh] at ht
  let ψ : PParabolic.Analysis.smoothTestSubmodule U := ⟨ψf,hψ⟩
  have hmap := PParabolic.Regularity.Internal.LocalEnergy.Weak.map_spatial_translate_restrict x0 U
  have integral_transport (F : PParabolic.Space n × ℝ → ℝ) :
      (∫ z in U,F z) = ∫ z in ((fun z : PParabolic.Space n × ℝ => (x0+z.1,z.2)) ⁻¹' U),
        F (x0+z.1,z.2) := by
    have hi := e.measurableEmbedding.integral_map
      (μ := volume.restrict ((fun z : PParabolic.Space n × ℝ => (x0+z.1,z.2)) ⁻¹' U)) F
    have hefun : (e : (PParabolic.Space n × ℝ) → PParabolic.Space n × ℝ) =
        (fun z => (x0+z.1,z.2)) := by
      funext z
      change (x0+z.1,0+z.2) = (x0+z.1,z.2)
      rw [zero_add]
    rw [hefun,hmap] at hi
    exact hi
  have hint : (∫ z in ((fun z : PParabolic.Space n × ℝ => (x0+z.1,z.2)) ⁻¹' U),
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => u (x0+z.1,z.2)) (fun z => G (x0+z.1,z.2)) Φ.val z) =
      ∫ z in U,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val z := by
    rw [integral_transport]
    apply integral_congr_ae
    filter_upwards with z
    have hs := PParabolic.Equation.Internal.LocalEnergy.Scaling.weakIntegrand_scaled p x0 0
      (R := 1) (T := 1) (K := 1) zero_lt_one zero_lt_one zero_lt_one
      (by simp) u G Φ.property.1 z
    have hval : PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 0 1 1 1 u =
        (fun z => u (x0+z.1,z.2)) := by
      funext z
      simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,inv_one,one_smul,one_mul,zero_add]
    have hgrad : PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 0 1 1 1 G =
        (fun z => G (x0+z.1,z.2)) := by
      funext z
      simp only [PParabolic.Equation.LocalEnergy.Scaling.scaledGradient,div_one,one_smul,one_mul,zero_add]
    rw [hval,hgrad] at hs
    simpa only [PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,PParabolic.Equation.LocalEnergy.Scaling.affineSpace,PParabolic.Equation.LocalEnergy.Scaling.affineTime,
      div_one,one_smul,one_mul,zero_add] using hs
  rw [hint,heq ψ,integral_transport]
  apply integral_congr_ae
  filter_upwards with z
  change f (x0+z.1,z.2)*PParabolic.Equation.LocalEnergy.Scaling.pushedTest x0 0 1 1 Φ.val (x0+z.1,z.2) = _
  simp only [PParabolic.Equation.LocalEnergy.Scaling.pushedTest,inv_one,one_smul,sub_zero,div_one,add_sub_cancel_left]

/-- Spatial recentering preserves the full original energy carrier. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.spatial_translate {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u G)
    (x0 : PParabolic.Space n) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p ((fun x => x0+x) ⁻¹' D) b T
      (fun z => u (x0+z.1,z.2)) (fun z => G (x0+z.1,z.2)) := by
  have he := PParabolic.Equation.Internal.LocalEnergy.Scaling.hasEnergyOn_scaled hE x0 0
    (R := 1) (T := 1) (K := 1) zero_lt_one zero_lt_one zero_lt_one
  have hspace : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 = (fun x => x0+x) := by
    funext x
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpace,one_smul]
  have hval : PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 0 1 1 1 u =
      (fun z => u (x0+z.1,z.2)) := by
    funext z
    simp only [PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,inv_one,one_smul,one_mul,zero_add]
  have hgrad : PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 0 1 1 1 G =
      (fun z => G (x0+z.1,z.2)) := by
    funext z
    simp only [PParabolic.Equation.LocalEnergy.Scaling.scaledGradient,div_one,one_smul,one_mul,zero_add]
  rw [hspace,hval,hgrad] at he
  simpa only [sub_zero,div_one] using he

/-- Literal recentering of the physical spatial ball. -/
private theorem spatial_translate_preimage_ball {n : ℕ} (x0 : PParabolic.Space n) (r : ℝ) :
    (fun x => x0+x) ⁻¹' PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r = PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r := by
  ext x
  change PParabolic.spatialLength (x0+x-x0) < r ↔ PParabolic.spatialLength (x-0) < r
  rw [show x0+x-x0=x by abel,sub_zero]

/-- Literal recentering of a physical cylinder keeps its time interval. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.spatial_translate_preimage_cylinder {n : ℕ} (x0 : PParabolic.Space n) (r a b : ℝ) :
    (fun z : PParabolic.Space n × ℝ => (x0+z.1,z.2)) ⁻¹'
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r ×ˢ Ioo a b) = PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r ×ˢ Ioo a b := by
  change ((fun x => x0+x) ⁻¹' PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r) ×ˢ Ioo a b = _
  rw [Wiener.LocalEnergy.Weak.spatial_translate_preimage_ball]

/-- Recentered almost-everywhere statements retain the original cylinder. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.ae_spatial_translate_iff {n : ℕ} (x0 : PParabolic.Space n)
    (U : Set (PParabolic.Space n × ℝ)) (P : PParabolic.Space n × ℝ → Prop) :
    (∀ᵐ z ∂volume.restrict ((fun z : PParabolic.Space n × ℝ => (x0+z.1,z.2)) ⁻¹' U),
      P (x0+z.1,z.2)) ↔ ∀ᵐ z ∂volume.restrict U,P z := by
  let e := Homeomorph.addLeft (x0,(0:ℝ))
  have he : (e : (PParabolic.Space n × ℝ) → PParabolic.Space n × ℝ) = (fun z => (x0+z.1,z.2)) := by
    funext z
    change (x0+z.1,0+z.2) = (x0+z.1,z.2)
    rw [zero_add]
  have hh := e.measurableEmbedding.ae_map_iff
    (μ := volume.restrict ((fun z : PParabolic.Space n × ℝ => (x0+z.1,z.2)) ⁻¹' U)) (p := P)
  rw [he,PParabolic.Regularity.Internal.LocalEnergy.Weak.map_spatial_translate_restrict] at hh
  exact hh.symm

/-- The actual first-slice average is unchanged by spatial recentering. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.spatial_average_translate {n : ℕ} (x0 : PParabolic.Space n) (r : ℝ) (g : PParabolic.Space n → ℝ) :
    (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) r)).toReal⁻¹ *
      (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r,g (x0+x)) =
    (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)).toReal⁻¹ * (∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r,g x) := by
  have hh := PParabolic.Equation.Internal.LocalEnergy.Scaling.spatial_average_affine x0 zero_lt_one r g
  have hphysical : PParabolic.FunctionSpaces.quantitativePhysicalBall x0 (1*r) = PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r := by
    rw [one_mul]
    rfl
  rw [hphysical,← PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] at hh
  simpa only [PParabolic.Equation.LocalEnergy.Scaling.affineSpace,one_smul] using hh

end Wiener.LocalEnergy.Weak
