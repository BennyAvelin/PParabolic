/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.FiniteMeasureStabilization
public import PParabolic.Capacity.CompactGlobalMeasure
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Wiener
open Wiener.LocalEnergy.Degenerate
open scoped ENNReal
namespace Wiener.Necessity

/-- One finite regular global Riesz measure represents every sufficiently
large finite-ball compact source, uniformly in the artificial top. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_stabilized_global_riesz_measure {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ : ℝ) (hR : 0 < R) (ha : 0 < a)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKbox : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    let L₀ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (t₂+1) + 3
    ∃ μ : Measure (PParabolic.Space n × ℝ),
      IsFiniteMeasure μ ∧ IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      μ Kᶜ = 0 ∧ μ K < ⊤ ∧
      ∀ d : PParabolic.CapacityDatum n,
        d.compactSet = K → d.height = a → d.bottom = b → L₀ ≤ d.radius → t₂ < d.top →
        Measure.map (Subtype.val : PParabolic.Capacity.cylinder d → PParabolic.Space n × ℝ)
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) d) = μ := by
  classical
  dsimp only
  let L₀ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (t₂+1) + 3
  have hbT : b ≤ t₂+1 := by linarith
  have hprop := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (R+1) a b (t₂+1) ha.le hbT
  have hRL : R < L₀+1 := by dsimp [L₀]; linarith
  have hLpos : 0 < L₀+1 := hR.trans hRL
  have hbt : b < t₂+1 := by linarith
  let d₀ : PParabolic.CapacityDatum n := ⟨L₀+1,b,t₂+1,a,K,hLpos,hbt,ha,hK,
    by intro z hz; have h := hKbox hz; exact ⟨h.1.trans hRL,hbt₁.trans_le h.2.1,by linarith [h.2.2]⟩⟩
  let μ : Measure (PParabolic.Space n × ℝ) := Measure.map (Subtype.val : PParabolic.Capacity.cylinder d₀ → PParabolic.Space n × ℝ)
    (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) d₀)
  have hμ := PParabolic.Capacity.Internal.Capacity.compact_finite_riesz_global_measure hn p.val (Or.inr p.property) d₀
  refine ⟨μ,hμ.1,hμ.2.1,hμ.2.2.1,?_,?_,?_⟩
  · simpa only [d₀] using hμ.2.2.2.1
  · simpa only [d₀] using hμ.2.2.2.2.1
  · intro d hdK hda hdb hdL hdt
    by_cases horder : d.radius ≤ d₀.radius
    · exact PParabolic.Capacity.Internal.Capacity.compact_riesz_measure_eventually_stable_in_balls hn p R a b t₁ t₂
        hR ha hbt₁ ht₁t₂ K hK hKbox d d₀ hdK rfl hda rfl hdb rfl hdL horder hdt (by dsimp [d₀]; linarith)
    · have horder' : d₀.radius ≤ d.radius := le_of_not_ge horder
      exact (PParabolic.Capacity.Internal.Capacity.compact_riesz_measure_eventually_stable_in_balls hn p R a b t₁ t₂
        hR ha hbt₁ ht₁t₂ K hK hKbox d₀ d rfl hdK rfl hda rfl hdb (by dsimp [d₀]; linarith) horder' (by dsimp [d₀]; linarith) hdt).symm

end Wiener.Necessity
