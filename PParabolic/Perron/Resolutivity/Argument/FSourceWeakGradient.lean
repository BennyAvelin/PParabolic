/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Regularity.Continuity.Argument.FWeakImage
import PParabolic.Regularity.Continuity.Argument.FSourceValueInjection
import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.Existence.Rothe.Legacy.EulerCellSteps
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
private theorem source_c10_small_spec {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    ∃ maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps ∧
      (∀ W : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueSections d W → W = maps.P) ∧
      (∀ W : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d W → W = maps.G) := by
  let sourceSmallXModule : Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule
  rcases PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d with
    ⟨P,G,hP,hG,hPu,hGu,_hrest⟩
  exact ⟨⟨P,G⟩,⟨⟨hP⟩,⟨hG⟩⟩,fun W hW => hPu W hW.holds,fun W hW => hGu W hW.holds⟩

private theorem source_value_map_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (huniq : ∀ W : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueMapType d, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolValueSections d W → W = maps.P)
    (N : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (hs : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d N) (u : d.X) :
    N.P u = maps.P u :=
  DFunLike.congr_fun (huniq N.P hs.value_sections) u

private theorem source_gradient_map_eq {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d)
    (huniq : ∀ W : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientMapType d, PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C14RegSolGradientSections d W → W = maps.G)
    (N : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (hs : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d N) (u : d.X) :
    N.G u = maps.G u :=
  DFunLike.congr_fun (huniq N.G hs.gradient_sections) u

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.source_gradient_weak_of_value_strong {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (seq : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d) (v : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (hsections : ∀ m, PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (seq m)) (hvsections : PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections v)
    (hXbound : ∃ C : ℝ, ∀ m, ‖(seq m).value‖ ≤ C)
    (hconv : Tendsto (fun m => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq m) z - PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v z)
      p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0)) :
    ∀ L : StrongDual ℝ (Lp (PParabolic.HilbertVec n) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)),
      Tendsto (fun m => L (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (seq m))) atTop
        (𝓝 (L (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient v))) := by
  intro L
  let sourceWeakVGroup : NormedAddCommGroup d.V := PParabolic.FunctionSpaces.mixedGraph_normedAddCommGroup p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let sourceWeakVSpace : NormedSpace ℝ d.V := PParabolic.FunctionSpaces.mixedGraph_timeNormedSpace p
    (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
  let sourceWeakXModule : Module ℝ d.X := (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule
  let sourceWeakXComplete : CompleteSpace d.X := @Lp.instCompleteSpace ℝ inferInstance p.q
    (PParabolic.FunctionSpaces.timeMeasure d.T) d.V sourceWeakVGroup
    (PParabolic.FunctionSpaces.Internal.sourceMixedGraph_complete p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)) ⟨p.q_one_lt.le⟩
  obtain ⟨maps,sections,hVuniq,hGuniq⟩ := Wiener.Resolutivity.Argument.source_c10_small_spec d
  let Vmap := maps.P
  let Gmap := maps.G
  have hVsections := sections.value_sections.holds
  have hVinj := PParabolic.Regularity.Internal.Resolutivity.Argument.source_product_value_injective d (fun u => Vmap u) hVsections
  have hPvalue (m : ℕ) : PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq m) = Vmap (seq m).value :=
    Wiener.Resolutivity.Argument.source_value_map_eq d maps hVuniq (seq m).maps (Classical.choice (hsections m)) (seq m).value
  have hGvalue (m : ℕ) : PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (seq m) = Gmap (seq m).value :=
    Wiener.Resolutivity.Argument.source_gradient_map_eq d maps hGuniq (seq m).maps (Classical.choice (hsections m)) (seq m).value
  have hPtarget : PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v = Vmap v.value :=
    Wiener.Resolutivity.Argument.source_value_map_eq d maps hVuniq v.maps (Classical.choice hvsections) v.value
  have hGtarget : PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient v = Gmap v.value :=
    Wiener.Resolutivity.Argument.source_gradient_map_eq d maps hGuniq v.maps (Classical.choice hvsections) v.value
  have hstrong : Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq m)) atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v)) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr hconv
  have hVstrong : Tendsto (fun m => Vmap (seq m).value) atTop (𝓝 (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue v)) :=
    hstrong.congr hPvalue
  have hVstrong' : Tendsto (fun m => Vmap (seq m).value) atTop (𝓝 (Vmap v.value)) := by
    simpa only [hPtarget] using hVstrong
  have hXref : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ d.X) := PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cDataC11SourceTimeLpReflexive p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) d.T d.T_pos
  have hweak : Tendsto (fun m => L (Gmap (seq m).value)) atTop (𝓝 (L (Gmap v.value))) :=
    PParabolic.Regularity.Internal.Resolutivity.Argument.weak_image_of_strong_injective_image hXref Vmap Gmap hVinj
      (fun m => (seq m).value) v.value hXbound hVstrong' L
  have hlim : Tendsto (fun m => L (PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (seq m))) atTop
      (𝓝 (L (Gmap v.value))) :=
    hweak.congr (fun k => congrArg L (hGvalue k).symm)
  have heq : L (Gmap v.value) = L (PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient v) := congrArg L hGtarget.symm
  exact heq ▸ hlim

end Wiener.Resolutivity.Argument
end
