/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedSpatialTransport
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak.Trace

/-- Recenter the original forced data before producing its continuous energy
representative. This gives the same function for Harnack and plateau persistence. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.exists_recentered_forced_harnack_input {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (x0 : PParabolic.Space n) {R s T0 : ℝ}
    (hR : 0 < R) (hT0 : 0 < T0)
    {V f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+T0) V G)
    (hraw : PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0)) V G)
    (M F : ℝ)
    (hfm : AEStronglyMeasurable f (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0))))
    (hf : ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0)), |f y| ≤ F)
    (heq : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0)),
      (∫ y,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G Φ.val y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0))) =
        ∫ y,f y*Φ.val y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0)))
    (hbound : ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0)), 0 ≤ V y ∧ V y ≤ M)
    (g : PParabolic.Space n → ℝ)
    (hgood : ∀ r : ℝ, 0 < r → r < 8*R →
      MemLp g 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ t in Ioo s (s+h),
        eLpNorm (fun x => V (x,t)-g x) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)))
        (𝓝[>] 0) (𝓝 0)) :
    ∃ W : PParabolic.Space n × ℝ → ℝ,
      W =ᵐ[volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R) ×ˢ Ioo s (s+T0))]
        (fun z => V (x0+z.1,z.2)) ∧
      (PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R) ×ˢ Ioo s (s+T0)) W
          (fun z => G (x0+z.1,z.2)) ∧
        (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R) ×ˢ Ioo s (s+T0)), 0 ≤ W y) ∧
        MemLp W ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R) ×ˢ Ioo s (s+T0))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R)) s (s+T0) W (fun z => G (x0+z.1,z.2)) ∧
        ∀ r : ℝ, 0 < r → r < 8*R → ∀ t ∈ Ioo s (s+T0),
          MemLp (fun x => W (x,t)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r)) ∧
          Tendsto (fun a => eLpNorm (fun x => W (x,a)-W (x,t)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r))) (𝓝[Ioo s (s+T0)] t) (𝓝 0)) ∧
      (∀ r : ℝ, 0 < r → r < 8*R →
        MemLp (fun x => g (x0+x)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r)) ∧
        Tendsto (fun a => eLpNorm (fun x => W (x,a)-g (x0+x)) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r))) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s (s+T0)) (𝓝 0)) := by
  let Q := PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0)
  let τ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (x0+z.1,z.2)
  have hpre (r : ℝ) : (fun x => x0+x) ⁻¹' PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r = PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r := by
    ext x
    change PParabolic.spatialLength (x0+x-x0) < r ↔ PParabolic.spatialLength (x-0) < r
    rw [show x0+x-x0=x by abel,sub_zero]
  have hQpre : τ ⁻¹' Q = PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8*R) ×ˢ Ioo s (s+T0) := by
    change ((fun x => x0+x) ⁻¹' PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) ×ˢ Ioo s (s+T0) = _
    rw [hpre]
  have hE0 := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.spatial_translate (hE := hE) x0)
  rw [hpre] at hE0
  have hraw0 := (PParabolic.IsWeakSupersolutionWith.Internal.translate (hu := hraw) (x0,(0:ℝ)))
  have hτ : (fun z : PParabolic.Space n × ℝ => (x0,(0:ℝ))+z) = τ := by
    funext z
    change (x0+z.1,0+z.2) = (x0+z.1,z.2)
    rw [zero_add]
  change PParabolic.IsWeakSupersolutionWith p ((fun z => (x0,(0:ℝ))+z) ⁻¹' Q)
    (V ∘ (fun z => (x0,(0:ℝ))+z)) (G ∘ (fun z => (x0,(0:ℝ))+z)) at hraw0
  rw [hτ,hQpre] at hraw0
  have heq0 := PParabolic.Regularity.Internal.LocalEnergy.Weak.forced_equation_spatial_translate heq x0
  change ∀ Φ : PParabolic.Analysis.smoothTestSubmodule (τ ⁻¹' Q),
    (∫ y in τ ⁻¹' Q,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (V ∘ τ) (G ∘ τ) Φ.val y) =
      ∫ y in τ ⁻¹' Q,(f ∘ τ) y*Φ.val y at heq0
  rw [hQpre] at heq0
  have hemb : MeasurableEmbedding τ := by
    have he : ((Homeomorph.addLeft (x0,(0:ℝ))) : (PParabolic.Space n × ℝ) → PParabolic.Space n × ℝ) = τ := by
      funext z
      change (x0+z.1,0+z.2) = (x0+z.1,z.2)
      rw [zero_add]
    rw [← he]
    exact (Homeomorph.addLeft (x0,(0:ℝ))).measurableEmbedding
  have hmap : Measure.map τ (volume.restrict (τ ⁻¹' Q)) = volume.restrict Q :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.map_spatial_translate_restrict x0 Q
  have hfm0 : AEStronglyMeasurable (f ∘ τ) (volume.restrict (τ ⁻¹' Q)) := by
    apply hemb.aestronglyMeasurable_map_iff.mp
    rwa [hmap]
  have hae (P : PParabolic.Space n × ℝ → Prop) (hP : ∀ᵐ z ∂volume.restrict Q,P z) :
      ∀ᵐ z ∂volume.restrict (τ ⁻¹' Q),P (τ z) := by
    have hh := hemb.ae_map_iff (μ := volume.restrict (τ ⁻¹' Q)) (p := P)
    rw [hmap] at hh
    exact hh.mp hP
  have hf0 := hae (fun z => |f z| ≤ F) hf
  have hb0 := hae (fun z => 0 ≤ V z ∧ V z ≤ M) hbound
  rw [hQpre] at hfm0 hf0 hb0
  have hspace : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 = (fun x => x0+x) := by
    funext x
    simp only [PParabolic.Equation.LocalEnergy.Scaling.affineSpace,one_smul]
  have hg0 : ∀ r : ℝ, 0 < r → r < 8*R →
      MemLp (fun x => g (x0+x)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ t in Ioo s (s+h),
        eLpNorm (fun x => V (x0+x,t)-g (x0+x)) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r))) (𝓝[>] 0) (𝓝 0) := by
    intro r hr hrR
    have hM := (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpace_iff x0 zero_lt_one
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r) g (2:ℝ≥0∞)).mpr (hgood r hr hrR).1
    rw [hspace,hpre] at hM
    refine ⟨hM,?_⟩
    convert (hgood r hr hrR).2 using 1
    funext h
    congr 1
    apply lintegral_congr_ae
    filter_upwards with t
    have hnorm := PParabolic.Equation.Internal.LocalEnergy.Scaling.eLpNorm_affineSpace x0 zero_lt_one
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r) (fun x => V (x,t)-g x) (2:ℝ≥0∞)
    rw [hspace,hpre] at hnorm
    have hfun : ((fun x => V (x,t)-g x) ∘ (fun x => x0+x)) =
        (fun x => V (x0+x,t)-g (x0+x)) := rfl
    rw [hfun] at hnorm
    simpa only [one_pow,inv_one,ENNReal.ofReal_one,
      ENNReal.one_rpow,one_mul] using hnorm
  exact PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.exists_forced_harnack_input hn p hp 0 hR hT0 hE0 hraw0 M F hfm0 hf0 heq0 hb0
    (fun x => g (x0+x)) hg0

end Wiener.LocalEnergy.Weak.Trace
