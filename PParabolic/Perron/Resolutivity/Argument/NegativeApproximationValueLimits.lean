/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Resolutivity.Argument.FPositiveSource
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationBarriers
import PParabolic.Perron.Resolutivity.Argument.NegativeApproximationOrder
import PParabolic.FunctionSpaces.Sobolev.SobolevTruncation
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
open Wiener Wiener.Resolutivity.Obstacle MeasureTheory Filter Set
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Argument

private theorem antitoneLp_real_value_limit
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {q : ℝ≥0∞} (f : ℕ → Lp ℝ q μ) (hanti : Antitone f)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ m, ∀ᵐ z ∂μ, -C ≤ f m z ∧ f m z ≤ 0) :
    (∀ᵐ z ∂μ, Tendsto (fun m => f m z) atTop
      (𝓝 (sInf (Set.range fun m => f m z)))) ∧
    ∀ r : ℝ≥0∞, 1 ≤ r → r ≠ ∞ →
      (∀ m, MemLp (f m) r μ) ∧
      MemLp (fun z => sInf (Set.range fun m => f m z)) r μ ∧
      Tendsto (fun m => eLpNorm
        (fun z => f m z - sInf (Set.range fun k => f k z)) r μ)
        atTop (𝓝 0) := by
  have hstep : ∀ m, f (m + 1) ≤ f m := fun m => hanti (Nat.le_succ m)
  have hstepAE : ∀ᵐ z ∂μ, ∀ m, f (m + 1) z ≤ f m z :=
    ae_all_iff.mpr (fun m => (Lp.coeFn_le _ _).mpr (hstep m))
  have hboundAE : ∀ᵐ z ∂μ, ∀ m, -C ≤ f m z ∧ f m z ≤ 0 :=
    ae_all_iff.mpr hbound
  have hpoint : ∀ᵐ z ∂μ, Tendsto (fun m => f m z) atTop
      (𝓝 (sInf (Set.range fun m => f m z))) := by
    filter_upwards [hstepAE, hboundAE] with z hzStep hzBound
    have hantiZ : Antitone (fun m => f m z) :=
      antitone_nat_of_succ_le (fun m => hzStep m)
    have hbelow : BddBelow (Set.range fun m => f m z) :=
      ⟨-C, by rintro y ⟨m, rfl⟩; exact (hzBound m).1⟩
    exact tendsto_atTop_ciInf hantiZ hbelow
  have hlimitBound : ∀ᵐ z ∂μ,
      -C ≤ sInf (Set.range fun m => f m z) ∧ sInf (Set.range fun m => f m z) ≤ 0 := by
    filter_upwards [hpoint, hboundAE] with z hz hzBound
    exact ⟨ge_of_tendsto hz (Eventually.of_forall fun m => (hzBound m).1),
      le_of_tendsto hz (Eventually.of_forall fun m => (hzBound m).2)⟩
  have hlimitMeas : AEStronglyMeasurable
      (fun z => sInf (Set.range fun m => f m z)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m => Lp.aestronglyMeasurable (f m)) hpoint
  have hseqMem (r : ℝ≥0∞) :
      MemLp (fun z => sInf (Set.range fun m => f m z)) r μ := by
    apply MemLp.of_bound hlimitMeas C
    filter_upwards [hlimitBound] with z hz
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨hz.1, by linarith [hz.2, hC]⟩
  refine ⟨hpoint, ?_⟩
  intro r hr hrTop
  have hconst : MemLp (fun _ : α => C) r μ := memLp_const C
  have hdom : ∀ m, ∀ᵐ z ∂μ,
      ‖f m z‖ ≤ ‖(fun _ : α => C) z‖ := by
    intro m
    filter_upwards [hbound m] with z hz
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hC]
    exact abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2, hC]⟩
  have hmember (m : ℕ) : MemLp (f m) r μ := by
    apply MemLp.of_bound (Lp.aestronglyMeasurable (f m)) C
    filter_upwards [hbound m] with z hz
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨hz.1, by linarith [hz.2, hC]⟩
  refine ⟨?_, hseqMem r, ?_⟩
  · exact hmember
  · exact PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (by exact ne_of_gt (zero_lt_one.trans_le hr)) hrTop
      (fun m => Lp.aestronglyMeasurable (f m)) (hseqMem r) hconst hdom hpoint

/-- Assuming `hc` and `h30` give the correction data, `hW` identifies the obstacle family,
and `h6a` and `h6d` give the positive correction estimates, the negative families decrease
to their pointwise infima and converge to those limits in every finite source `Lʳ`. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.negative_f7a_value_limits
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
    (∀ j, Antitone (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1)) ∧
    Antitone (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2) ∧
    (∀ j, ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z) atTop
        (𝓝 (sInf (Set.range fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z)))) ∧
    (∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      Tendsto (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z) atTop
        (𝓝 (sInf (Set.range fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)))) ∧
    (∀ r : ℝ≥0∞, 1 ≤ r → r ≠ ∞ →
      (∀ j,
        (∀ m, MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z)
          r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) ∧
        MemLp (fun z => sInf
          (Set.range fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z))
          r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
        Tendsto (fun m => eLpNorm
          (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1 z -
            sInf (Set.range fun k => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j k).1 z))
          r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0)) ∧
      (∀ m, MemLp (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z)
        r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) ∧
      MemLp (fun z => sInf
        (Set.range fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z))
        r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) ∧
      Tendsto (fun m => eLpNorm
        (fun z => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2 z -
          sInf (Set.range fun k => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 k).2 z))
        r (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d)) atTop (𝓝 0)) := by
  have horder := PParabolic.Perron.Internal.Resolutivity.Argument.negative_c12d_order p d Θ D c Cen Cst F R h30 W hW H ns h6a h6d hc
  have hbar := PParabolic.Perron.Internal.Resolutivity.Argument.negative_c12b_barriers p d Θ D c Cen Cst F R h30 W hW H ns h6a h6d hc
  have hfinite : IsFiniteMeasure (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := by
    change IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure d.D).prod (PParabolic.FunctionSpaces.timeMeasure d.T))
    have hq : IsFiniteMeasure (volume.restrict d.Q) := PParabolic.Existence.Internal.Resolutivity.Obstacle.cData_cylinder_finite d
    rw [PParabolic.Existence.Resolutivity.Obstacle.cData_cylinder_measure_eq d] at hq
    exact hq
  let C := d.T * PParabolic.Perron.Internal.Resolutivity.Argument.sourceForceNorm c.q
  have hC : 0 ≤ C := mul_nonneg d.T_pos.le (norm_nonneg _)
  let fJ : ℕ → ℕ → Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := fun j m =>
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1
  let f0 : ℕ → Lp ℝ p.q (PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d) := fun m =>
    PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2
  have hmonoJ (j : ℕ) : Antitone (fJ j) := by
    change Antitone (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns j m).1)
    exact horder.1 j
  have hmono0 : Antitone f0 := by
    change Antitone (fun m => PParabolic.Perron.Internal.Resolutivity.Argument.sourceProductValue (PParabolic.Perron.Internal.Resolutivity.Argument.negativeAt D c W H ns 0 m).2)
    exact horder.2
  have hboundsJ (j m : ℕ) : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      -C ≤ fJ j m z ∧ fJ j m z ≤ 0 := by
    filter_upwards [hbar j m] with z hz
    exact ⟨hz.2.2.1, hz.2.1⟩
  have hbounds0 (m : ℕ) : ∀ᵐ z ∂PParabolic.Existence.Internal.Resolutivity.Obstacle.cDataProductMeasure d,
      -C ≤ f0 m z ∧ f0 m z ≤ 0 := by
    filter_upwards [hbar 0 m] with z hz
    exact ⟨hz.2.2.2.2.2, hz.2.2.2.2.1⟩
  have hlimJ (j : ℕ) := @Wiener.Resolutivity.Argument.antitoneLp_real_value_limit _ _ _ hfinite _
    (fJ j) (hmonoJ j) C hC (hboundsJ j)
  have hlim0 := @Wiener.Resolutivity.Argument.antitoneLp_real_value_limit _ _ _ hfinite _
    f0 hmono0 C hC hbounds0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j
    change Antitone (fJ j)
    exact hmonoJ j
  · change Antitone f0
    exact hmono0
  · intro j
    have h := hlimJ j
    simpa only [fJ] using h.1
  · have h := hlim0
    simpa only [f0] using h.1
  · intro r hr hrTop
    constructor
    · intro j
      have h := hlimJ j
      simpa only [fJ] using h.2 r hr hrTop
    · have h := hlim0
      simpa only [f0] using h.2 r hr hrTop

end Wiener.Resolutivity.Argument
end
