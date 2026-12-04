/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.FPositiveSource
import PParabolic.Existence.Rothe.Legacy.CData
import PParabolic.Analysis.Exponent
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates
import PParabolic.Obstacle.Shifted.RegularizedObstacleLimit.RegSolData
import PParabolic.FunctionSpaces.ParabolicSobolev.TimeRepresentations
public import PParabolic.Existence.Rothe.Legacy.EulerScheme
import PParabolic.Obstacle.Shifted.EulerEnergyEstimates.ParentAdapters
import PParabolic.Obstacle.Shifted.EulerWeakCompactness.Helpers
import PParabolic.Existence.Rothe.Legacy.EulerCellSteps
import PParabolic.Analysis.BochnerFoundations.WeakCompactness
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationFiniteEnergy
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationGradientBound
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationValueLimits
import PParabolic.Perron.Resolutivity.Argument.ResolutivityCompactness.PathBound
import PParabolic.Perron.Resolutivity.Argument.ResolutivityCompactness.Bounds
import PParabolic.Perron.Resolutivity.Argument.ResolutivityCompactness.ExtractBridge
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument


@[expose] public section
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace Wiener.Resolutivity.Argument

attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.rfub4mainVGroup {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedAddCommGroup d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedAddCommGroup d
local instance _root_.PParabolic.Perron.Internal.Resolutivity.Argument.rfub4mainVSpace {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) :
    NormedSpace ℝ d.V := PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerSchemeGraphNormedSpace d
private instance rfub4mainXModule {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p) : Module ℝ d.X :=
  (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace d).toModule

/-- The limits of the fixed negative source families are elements of the
zero-lateral-trace source space, with the source's common gradient bound. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_f7b_source_limits
    {n : ℕ} (p : PParabolic.Exponent) (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ))
    (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d) (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) 
    (h6a : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    (h6d : StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H)
    (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c) :
    ∃ (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d),
      (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z = sInf (Set.range fun m =>
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z)) ∧
      (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
        PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z = sInf (Set.range fun m =>
          PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)) ∧
      ∃ B : ℝ, 0 ≤ B ∧
        (∀ j, PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections (wt j)) ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections w ∧
        (∀ j m, ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1‖ ≤ B ∧
          ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).2‖ ≤ B) ∧
        (∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j)‖ ≤ B) ∧ ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ≤ B := by
  have hsections := PParabolic.Perron.Internal.Resolutivity.Argument.negative_c12a_finite_identities p d D c Cen Cst F R h30 W hW H ns
  have hF7a := PParabolic.Perron.Internal.Resolutivity.Argument.negative_f7a_value_limits p d Θ D c Cen Cst F R h30 W hW H ns h6a h6d hc
  obtain ⟨B, hB, hgrad⟩ := PParabolic.Perron.Internal.Resolutivity.Argument.negative_c12e_uniform_gradient_bound p d Θ D c Cen Cst F R
    h30 W hW H ns h6a h6d hc
  rcases PParabolic.Obstacle.Internal.Resolutivity.Obstacle.cData_C10_step1_estimates d with
    ⟨Vmap, Gmap, hC10V, hC10G, hVuniq, hGuniq, _, _⟩
  have hExtract := PParabolic.Perron.Internal.Resolutivity.Argument.rfub5_extract_limit_bridge d Vmap Gmap hVuniq hGuniq hC10V hC10G
  rcases hF7a with ⟨_, _, _, _, hLp⟩
  have hLpQ := hLp p.q p.q_one_lt.le p.q_lt_top.ne
  rcases hLpQ with ⟨hLpJ, hLp0, hLpLimit, hLpConvergence⟩
  let E₁ (j : ℕ) := ‖PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j‖ ^ p.val +
    d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q ^ (2 : ℕ) * (volume d.Q).toReal
  let E₂ := ‖PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H‖ ^ p.val +
    d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q ^ (2 : ℕ) * (volume d.Q).toReal
  let S₁ (j : ℕ) := Real.sqrt (|Cen| * E₁ j)
  let S₂ := Real.sqrt (|Cen| * E₂)
  have hE₁ (j : ℕ) : 0 ≤ E₁ j := by
    dsimp [E₁]
    exact add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) <|
      mul_nonneg (mul_nonneg d.T_pos.le (sq_nonneg _)) ENNReal.toReal_nonneg
  have hE₂ : 0 ≤ E₂ := by
    dsimp [E₂]
    exact add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) <|
      mul_nonneg (mul_nonneg d.T_pos.le (sq_nonneg _)) ENNReal.toReal_nonneg
  have hS₁ (j : ℕ) : 0 ≤ S₁ j := Real.sqrt_nonneg _
  have hS₂ : 0 ≤ S₂ := Real.sqrt_nonneg _
  have hPath₁ (j m : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
      ‖(PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1.path t‖ ≤ S₁ j := by
    let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d c.q (c.ψ (ns m))
    let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d'
    let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
    let a := PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundAt D c W ns j
    let phys := F.limit g data a
    have hpathEq : (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1.path = phys.U := by
      dsimp only [a, phys]
      rw [hW]
      dsimp only [PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt, PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30, PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData,
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData, PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce]
      rfl
    have hclaims := h30.1.1 g data a
    have henergy := hclaims.2.2.2.2.2.1
    have hgeomT : g.T = d.T := by rfl
    have hgeomQ : g.Q = d.Q := by rfl
    have hq : ‖data.q‖ = PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q := by
      change ‖c.q.val‖ = ‖c.q.val‖
      rfl
    let Eraw := ‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal
    have henergy' : (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖phys.U t‖ ^ (2 : ℕ)) +
        ‖phys.G phys.u‖ ^ p.val ≤ Cen * Eraw := henergy
    have hEraw_nonneg : 0 ≤ Eraw := by
      dsimp [Eraw]
      exact add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) <|
        mul_nonneg (mul_nonneg g.T_pos.le (sq_nonneg _)) ENNReal.toReal_nonneg
    have hbound := PParabolic.Perron.Internal.Resolutivity.Argument.rfub4_path_from_energy d g.T phys.U ‖phys.G phys.u‖ Cen Eraw
      (norm_nonneg _) hEraw_nonneg henergy'
    have hEraw : Eraw = E₁ j := by
      dsimp only [Eraw, E₁, a, PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm]
      rw [hgeomT, hq, hgeomQ]
      rfl
    calc
      ‖(PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1.path t‖ = ‖phys.U t‖ := by
        rw [hpathEq]
        rfl
      _ ≤ Real.sqrt (|Cen| * Eraw) := hbound t
      _ = S₁ j := by dsimp only [S₁]; rw [hEraw]
  have hPath₂ (m : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 d.T) :
      ‖(PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2.path t‖ ≤ S₂ := by
    let d' := PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce d c.q (c.ψ (ns m))
    let g := PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData d'
    let data := PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData d'
    let a := PParabolic.Perron.Internal.Resolutivity.Argument.backgroundLimit D.gradient H
    let phys := F.limit g data a
    have hpathEq : (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2.path = phys.U := by
      dsimp only [a, phys]
      rw [hW]
      dsimp only [PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt, PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30, PParabolic.Perron.Internal.Resolutivity.Argument.sourceGeometryOfData,
        PParabolic.Perron.Internal.Resolutivity.Argument.sourceDatumOfData, PParabolic.Perron.Internal.Resolutivity.Argument.withObstacleAndForce]
      rfl
    have hclaims := h30.1.1 g data a
    have henergy := hclaims.2.2.2.2.2.1
    have hgeomT : g.T = d.T := by rfl
    have hgeomQ : g.Q = d.Q := by rfl
    have hq : ‖data.q‖ = PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q := by
      change ‖c.q.val‖ = ‖c.q.val‖
      rfl
    let Eraw := ‖a‖ ^ p.val + g.T * ‖data.q‖ ^ (2 : ℕ) * (volume g.Q).toReal
    have henergy' : (⨆ t : PParabolic.FunctionSpaces.Evolution.ClosedTime 0 g.T, ‖phys.U t‖ ^ (2 : ℕ)) +
        ‖phys.G phys.u‖ ^ p.val ≤ Cen * Eraw := henergy
    have hEraw_nonneg : 0 ≤ Eraw := by
      dsimp [Eraw]
      exact add_nonneg (Real.rpow_nonneg (norm_nonneg _) _) <|
        mul_nonneg (mul_nonneg g.T_pos.le (sq_nonneg _)) ENNReal.toReal_nonneg
    have hbound := PParabolic.Perron.Internal.Resolutivity.Argument.rfub4_path_from_energy d g.T phys.U ‖phys.G phys.u‖ Cen Eraw
      (norm_nonneg _) hEraw_nonneg henergy'
    have hEraw : Eraw = E₂ := by
      dsimp only [Eraw, E₂, a, PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm]
      rw [hgeomT, hq, hgeomQ]
      rfl
    calc
      ‖(PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2.path t‖ = ‖phys.U t‖ := by
        rw [hpathEq]
        rfl
      _ ≤ Real.sqrt (|Cen| * Eraw) := hbound t
      _ = S₂ := by dsimp only [S₂]; rw [hEraw]
  have hsourceSection₁ (j m : ℕ) : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 :=
    (hsections j m).1
  have hsourcePath₁ (j m : ℕ) : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 :=
    (hsections j m).2.1
  have hsourceSection₂ (m : ℕ) : PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 :=
    (hsections 0 m).2.2.1
  have hsourcePath₂ (m : ℕ) : PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 :=
    (hsections 0 m).2.2.2
  let seq₂ : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d := fun m => (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2
  let limit₂ : PParabolic.Space n × ℝ → ℝ := fun z =>
    sInf (Set.range fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)
  have hmem₂ : MemLp limit₂ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    simpa only [limit₂] using hLpLimit
  have hconv₂ : Tendsto (fun m => eLpNorm
      (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq₂ m) z - limit₂ z) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
      atTop (𝓝 0) := by
    simpa only [seq₂, limit₂] using hLpConvergence
  have hsections₂ : ∀ m, PParabolic.Perron.Internal.Resolutivity.Argument.sourceSections (seq₂ m) := hsourceSection₂
  have hpaths₂ : ∀ m, PParabolic.Perron.Internal.Resolutivity.Argument.sourcePathIdentity (seq₂ m) := hsourcePath₂
  have hsup₂ : ∀ m t, ‖(seq₂ m).path t‖ ≤ S₂ := by
    intro m t
    exact hPath₂ m t
  have hgrads₂ : ∀ m, ‖PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (seq₂ m)‖ ≤ B :=
    fun m => (hgrad 0 m).2
  have hlimit₁ (j : ℕ) : ∃ u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d,
      PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue u = (hLpJ j).2.1.toLp
        (fun z => sInf (Set.range fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z)) ∧
      ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient u‖ ≤ B ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections u := by
    let seq : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceEnergy d := fun m => (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1
    let limit : PParabolic.Space n × ℝ → ℝ := fun z =>
      sInf (Set.range fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z)
    have hmem : MemLp limit p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
      simpa only [limit] using (hLpJ j).2.1
    have hconv : Tendsto (fun m => eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (seq m) z - limit z) p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d))
        atTop (𝓝 0) := by
      simpa only [seq, limit] using (hLpJ j).2.2
    have hex : ∃ u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d,
        PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue u = hmem.toLp limit ∧
          ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient u‖ ≤ B ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections u := by
      exact hExtract seq
        (fun m => hsourceSection₁ j m) (fun m => hsourcePath₁ j m) (S₁ j) B
        (hS₁ j) hB (fun m t => hPath₁ j m t) (fun m => (hgrad j m).1)
        limit hmem hconv
    simpa only [limit] using hex
  have hlimit₂ : ∃ u : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d,
      PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue u = hmem₂.toLp limit₂ ∧
        ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient u‖ ≤ B ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerSections u := by
    exact hExtract seq₂ hsections₂ hpaths₂
      S₂ B hS₂ hB hsup₂ hgrads₂ limit₂ hmem₂ hconv₂
  let wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d := fun j => Classical.choose (hlimit₁ j)
  let w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d := Classical.choose hlimit₂
  refine ⟨wt, w, ?_, ?_, B, hB, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have hv := (Classical.choose_spec (hlimit₁ j)).1
    filter_upwards [(hLpJ j).2.1.coeFn_toLp] with z hz
    rw [hv, hz]
  · have hv := Classical.choose_spec hlimit₂ |>.1
    filter_upwards [hmem₂.coeFn_toLp] with z hz
    rw [hv, hz]
  · intro j
    exact (Classical.choose_spec (hlimit₁ j)).2.2
  · exact (Classical.choose_spec hlimit₂).2.2
  · intro j m
    exact hgrad j m
  · intro j
    exact (Classical.choose_spec (hlimit₁ j)).2.1
  · exact (Classical.choose_spec hlimit₂).2.1


end Wiener.Resolutivity.Argument
end
