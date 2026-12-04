/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.FPositiveSource
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationFiniteEnergy
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationBarriers
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationZeroOutside
import PParabolic.Regularity.Continuity.Argument.SliceZeroGradient
import PParabolic.Existence.Rothe.Legacy.EulerOperator
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
namespace Wiener.Resolutivity.Argument
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter Set
open scoped ENNReal Topology
attribute [local instance] PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXNormed PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXSpace PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataXTopology
private theorem source_section_weak {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (v : d.V) (f : PParabolic.Space n → ℝ) (g : PParabolic.Space n → PParabolic.HilbertVec n)
    (hf : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D,
      f x = PParabolic.Existence.Internal.Resolutivity.Obstacle.sourceMixedGraphPValue p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) v x)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure d.D, g x = PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x) :
    PParabolic.FunctionSpaces.HasWeakGradientOn d.D f (fun x i => g x i) := by
  have hw : PParabolic.FunctionSpaces.HasWeakGradientOn d.D (v.val.fst.val.fst : PParabolic.Space n → ℝ)
      (fun x i => v.val.fst.val.snd x i) :=
    PParabolic.FunctionSpaces.Internal.zeroTraceGraph_le_sobolevGraph p (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius)
      v.val.fst.property
  have hv : (v.val.fst.val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict d.D] f := by
    filter_upwards [hf] with x hx
    exact hx.symm
  have hmap : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v = v.val.fst.val.snd :=
    PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap_apply d v
  have hgrad (i : Fin n) :
      (fun x => v.val.fst.val.snd x i) =ᵐ[volume.restrict d.D] fun x => g x i := by
    filter_upwards [hg] with x hx
    have he : PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataEulerGradientMap d v x = v.val.fst.val.snd x :=
      congrArg (fun z : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure d.D) => z x) hmap
    exact congrArg (fun z : PParabolic.HilbertVec n => z i) (hx.trans he).symm
  exact (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) hv hgrad)

private theorem source_full_energy {n : ℕ} {p : PParabolic.Exponent} (d : PParabolic.ShiftedObstacleData n p)
    (maps : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMaps d) (sections : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.CDataRegSolMapSections d maps) (u : d.X) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p d.D 0 d.T (maps.P u) (maps.G u) := by
  refine ⟨Lp.memLp _, Lp.memLp _, ?_⟩
  filter_upwards [sections.value_sections.holds u, sections.gradient_sections.holds u]
    with t hP hG
  exact source_section_weak d (u.1 t)
    (fun x => maps.P u (x,t)) (fun x => maps.G u (x,t)) hP hG

theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_w_zero_gradients {n : ℕ} (p : PParabolic.Exponent)
    (d : PParabolic.ShiftedObstacleData n p) (Θ : Set (PParabolic.Space n × ℝ)) (D : PParabolic.Perron.Internal.Resolutivity.Argument.BoundarySourceDatum d)
    (c : PParabolic.Perron.Internal.Resolutivity.Argument.InitialCorrectionChoices d) (hc : PParabolic.Perron.Internal.Resolutivity.Argument.initialCorrectionChoicesBody d Θ D c)
    (Cen Cst : ℝ) (F : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30Family p n) (R : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30RegularizedFamily p n)
    (h30 : PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalClaims p n Cen Cst F ∧ PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalSmoothPin p n F R ∧
      PParabolic.Obstacle.Internal.Resolutivity.Obstacle.C30PhysicalRegularizedClaims p n R)
    (W : PParabolic.Perron.Internal.Resolutivity.Argument.ObstacleFamily d) (hW : W = PParabolic.Perron.Internal.Resolutivity.Argument.obstacleFamilyFromC30 d F)
    (H : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (ns : ℕ → ℕ) 
    (h6a : PParabolic.Perron.Internal.Resolutivity.Argument.positiveLimitBody d W c.minusH c.ψ D.gradient c.h c.M c.ρ H)
    (h6d : StrictMono ns ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.positiveBackgroundBody d W c.minusH (fun j => c.ψ (ns j)) D.gradient H)
    (wt : ℕ → PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d) (w : PParabolic.Perron.Internal.Resolutivity.Argument.SourceBochner d)
    (hF7b :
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
        (∀ j, ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient (wt j)‖ ≤ B) ∧ ‖PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w‖ ≤ B) :
    (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue (wt j) z = 0) ∧
    (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ →
      PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z = 0 ∧ PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z = 0) ∧
    (∀ m, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ →
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z = 0 ∧
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z = 0) := by
  rcases hF7b with ⟨hwt, hw, _B, _hB, _hwtsec, hwsec, _hbound, _hwtBound, _hwBound⟩
  have hsections := PParabolic.Perron.Internal.Resolutivity.Argument.negative_c12a_finite_identities p d D c Cen Cst F R h30 W hW H ns
  have hbar := PParabolic.Perron.Internal.Resolutivity.Argument.negative_c12b_barriers p d Θ D c Cen Cst F R h30 W hW H ns h6a h6d hc
  have hlimits := PParabolic.Perron.Internal.Resolutivity.Argument.negative_f7c_outside_zero p d Θ D c Cen Cst F R h30 W hW H ns h6a h6d hc
  have hcut := hc.2.2.2.2.1
  have hρ := hcut.2.2.2.2.1
  have hρzero (m : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∉ Θ) : c.ρ (ns m) z = 0 := by
    have hsupport : tsupport (c.ρ (ns m)) ⊆ Θ := (hρ (ns m)).2.2.2.1
    by_contra hne
    exact hz (hsupport (subset_tsupport (f := c.ρ (ns m)) hne))
  have hvalfin (m : ℕ) : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ →
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z = 0 := by
    filter_upwards [hbar 0 m] with z hz hzΘ
    have hlo := hz.2.2.2.1
    have hρz := hρzero m z hzΘ
    rw [hρz, mul_zero] at hlo
    exact le_antisymm hz.2.2.2.2.1 hlo
  have hvalw : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerValue w z = 0 := by
    filter_upwards [hw, hlimits.2] with z hz hzero hzΘ
    exact hz.trans (hzero hzΘ).1
  have hgradfin (m : ℕ) : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ →
      PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductGradient (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z = 0 := by
    obtain ⟨sections⟩ := (hsections 0 m).2.2.1
    have he := Wiener.Resolutivity.Argument.source_full_energy d (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2.maps sections
      (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2.value
    exact PParabolic.Regularity.Internal.Resolutivity.gradient_zero_outside_domain p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) he (hvalfin m)
  have hgradw : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d, z ∉ Θ → PParabolic.Perron.Internal.Resolutivity.Argument.bochnerGradient w z = 0 := by
    obtain ⟨sections⟩ := hwsec
    have he := Wiener.Resolutivity.Argument.source_full_energy d w.maps sections w.value
    exact PParabolic.Regularity.Internal.Resolutivity.gradient_zero_outside_domain p
      (PParabolic.Existence.Resolutivity.Obstacle.cDataDomain_isOpen d.center d.radius) (PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_domain_bounded d) he hvalw
  refine ⟨?_, ?_, ?_⟩
  · intro j
    filter_upwards [hwt j, hlimits.1 j] with z hz hzero hzΘ
    exact hz.trans (hzero hzΘ).1
  · filter_upwards [hvalw, hgradw] with z hv hg hzΘ
    exact ⟨hv hzΘ, hg hzΘ⟩
  · intro m
    filter_upwards [hvalfin m, hgradfin m] with z hv hg hzΘ
    exact ⟨hv hzΘ, hg hzΘ⟩
end Wiener.Resolutivity.Argument
end
