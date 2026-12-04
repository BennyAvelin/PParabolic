/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Equation.Weak.SignAndConstants
public import PParabolic.Analysis.Geometry.ComparisonTopology
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison
namespace Wiener.Comparison.IsSuperparabolic
end Wiener.Comparison.IsSuperparabolic

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

theorem _root_.PParabolic.IsSuperparabolic.min {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hw : PParabolic.IsSuperparabolic p U w) :
    PParabolic.IsSuperparabolic p U (fun z => min (v z) (w z)) := by
  refine ⟨hv.1.inf hw.1, ?_, ?_, ?_⟩
  · intro z hz
    exact ne_of_gt (lt_min (bot_lt_iff_ne_bot.mpr (hv.2.1 z hz))
      (bot_lt_iff_ne_bot.mpr (hw.2.1 z hz)))
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hvz⟩
    refine ⟨hz, ?_⟩
    exact ne_top_of_le_ne_top hvz (min_le_left _ _)
  · intro a b s t hab hst hcl h hc hp hb z hz
    exact le_min
      (hv.2.2.2 a b s t hab hst hcl h hc hp
        (fun y hy => (hb y hy).trans (min_le_left _ _)) z hz)
      (hw.2.2.2 a b s t hab hst hcl h hc hp
        (fun y hy => (hb y hy).trans (min_le_right _ _)) z hz)

theorem _root_.PParabolic.isSuperparabolic_iff_isSubparabolic_neg {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) :
    PParabolic.IsSuperparabolic p U v ↔ PParabolic.IsSubparabolic p U (fun z => -v z) := by
  simp only [PParabolic.IsSubparabolic, neg_neg]


/-- The complete minimum/sign paragraph, including weak sign and constant solutions. -/
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.minimum_sign_and_constants {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) :
    (∀ v w : PParabolic.Space n × ℝ → EReal,
      PParabolic.IsSuperparabolic p U v → PParabolic.IsSuperparabolic p U w →
      PParabolic.IsSuperparabolic p U (fun z => min (v z) (w z))) ∧
    (∀ v : PParabolic.Space n × ℝ → EReal,
      (PParabolic.IsSuperparabolic p U v ↔ PParabolic.IsSubparabolic p U (fun z => -v z)) ∧
      (PParabolic.IsSubparabolic p U v ↔ PParabolic.IsSuperparabolic p U (fun z => -v z))) ∧
    (∀ u : PParabolic.Space n × ℝ → ℝ,
      (PParabolic.IsWeakSupersolution p U u ↔
        PParabolic.IsWeakSubsolution p U (fun z => -u z)) ∧
      (PParabolic.IsWeakSubsolution p U u ↔
        PParabolic.IsWeakSupersolution p U (fun z => -u z))) ∧
    (∀ c : ℝ, PParabolic.IsPParabolic p U (fun _ => c)) := by
  have _ := hU
  refine ⟨fun v w hv hw => hv.min hw, ?_, ?_, fun c => PParabolic.Equation.Internal.Comparison.constant_parabolic p U c⟩
  · intro v
    exact ⟨PParabolic.isSuperparabolic_iff_isSubparabolic_neg p U v, Iff.rfl⟩
  · intro u
    refine ⟨PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U u, ?_⟩
    have he := PParabolic.Equation.Internal.Comparison.weak_super_iff_neg_sub p U (fun z => -u z)
    simpa only [neg_neg] using he.symm



theorem _root_.PParabolic.Supersolutions.Internal.Comparison.pointwiseBalayage_lsc {n : ℕ} (p : PParabolic.Exponent)
    (R b : ℝ) (hR : 0 < R) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : PParabolic.Analysis.Comparison.IsBalayageObstacle R b ψ) :
    LowerSemicontinuousOn (PParabolic.balayage p R b ψ) (PParabolic.Analysis.Comparison.continuationCylinder R b) := by
  have hopen : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) :=
    (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have _ := hR
  have _ := hψ
  exact (PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope _ hopen _).1

end Wiener.Comparison
