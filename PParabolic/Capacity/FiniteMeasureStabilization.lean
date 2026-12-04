/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.CapacityMeasureLocality
public import PParabolic.Capacity.FinitePotentialStabilization
namespace Wiener
end Wiener
namespace Wiener.Capacity
end Wiener.Capacity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open Wiener.Comparison Wiener.LocalEnergy.Degenerate
open scoped Topology ENNReal
namespace Wiener.Capacity

/-- The mapped compact Riesz measure itself stabilizes, uniformly in the
finite-cylinder top, once the ball reaches the source propagation radius. -/
theorem _root_.PParabolic.Capacity.Internal.Capacity.compact_riesz_measure_eventually_stable_in_balls {n : ℕ} (hn : 2 ≤ n)
    (p : {p : PParabolic.Exponent // 2 < p.val})
    (R a b t₁ t₂ : ℝ) (hR : 0 < R) (ha : 0 < a)
    (hbt₁ : b < t₁) (ht₁t₂ : t₁ ≤ t₂)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKbox : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂) :
    let L₀ := PParabolic.Obstacle.LocalEnergy.Degenerate.penaltyPropagationRadius p.val (R+1) a b (t₂+1) + 3
    ∀ d d' : PParabolic.CapacityDatum n,
      d.compactSet = K → d'.compactSet = K → d.height = a → d'.height = a →
      d.bottom = b → d'.bottom = b → L₀ ≤ d.radius → d.radius ≤ d'.radius →
      t₂ < d.top → t₂ < d'.top →
      Measure.map (Subtype.val : PParabolic.Capacity.cylinder d → PParabolic.Space n × ℝ)
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) d) =
        Measure.map (Subtype.val : PParabolic.Capacity.cylinder d' → PParabolic.Space n × ℝ)
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.compactReductionFiniteCylinderRieszMeasure hn p.val (Or.inr p.property) d') := by
  dsimp only
  intro d d' hdK hd'K hda hd'a hdb hd'b hL hLL' hdt hd't
  let O : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall d.radius) b (t₂+1)
  have hO : IsOpen O := (PParabolic.Analysis.isOpen_euclideanBall d.radius).prod isOpen_Ioo
  have hO₁ : O ⊆ PParabolic.Capacity.continuation d := by
    intro z hz
    exact ⟨hz.1,by rw [hdb]; exact hz.2.1⟩
  have hO₂ : O ⊆ PParabolic.Capacity.continuation d' := by
    intro z hz
    exact ⟨lt_of_lt_of_le hz.1 hLL',by rw [hd'b]; exact hz.2.1⟩
  have hbT : b ≤ t₂+1 := by linarith
  have hprop := PParabolic.Obstacle.Internal.LocalEnergy.Degenerate.penaltyPropagationRadius_lower p.val p.property (R+1) a b (t₂+1) ha.le hbT
  have hRlarge : R < d.radius := by linarith
  have hKO : d.compactSet ⊆ O := by
    rw [hdK]
    intro z hz
    have h := hKbox hz
    exact ⟨lt_trans h.1 hRlarge,hbt₁.trans_le h.2.1,by linarith [h.2.2]⟩
  have hpoint := (PParabolic.Capacity.Internal.Capacity.compact_potential_eventually_stable_in_balls hn p R a b t₁ t₂
    hR ha hbt₁ ht₁t₂ K hK hKbox d d' hdK hd'K hda hd'a hdb hd'b hL hLL' hdt hd't).1
  apply PParabolic.Capacity.Internal.Capacity.compact_capacity_measure_locality hn p.val (Or.inr p.property) d d'
    (hdK.trans hd'K.symm) O hO hO₁ hO₂ hKO
  filter_upwards [ae_restrict_mem hO.measurableSet] with z hz
  exact congrArg EReal.toReal (hpoint z hz)

end Wiener.Capacity
