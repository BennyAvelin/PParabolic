/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Wiener

/-- Nested closed enlarged cylinders and the nonnegativity needed for the
positivity expansion, derived from the source's current-cylinder bound. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_enlarged_receiver_geometry {n : ℕ} (x : PParabolic.Space n)
    (v : PParabolic.Space n × ℝ → ℝ) (Q : Set (PParabolic.Space n × ℝ))
    (r r₀ T T₀ t₀ s H : ℝ) (hr : 0 < r)
    (hrle : r ≤ r₀) (hTle : T ≤ T₀)
    (hslo : t₀-2*T < s) (hshi : s < t₀-T)
    (hQ : closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r₀) ×ˢ Ioo (t₀-2*T₀) t₀) ⊆ Q)
    (hbound : ∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r) ×ˢ Ioo (t₀-2*T) t₀), v z ≤ H) :
    closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r)) ×ˢ Icc s (s+T) ⊆ Q ∧
    closure (PParabolic.spaceTimeCylinder (Metric.ball x (2*r))
      (t₀-2*T) (t₀-T)) ⊆ Q ∧
    IsCompact (closure (PParabolic.spaceTimeCylinder (Metric.ball x (2*r))
      (t₀-2*T) (t₀-T))) ∧
    (∀ᵐ z ∂(volume : Measure (PParabolic.Space n × ℝ)).restrict
      (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r) ×ˢ Ioo s (s+T)), 0 ≤ H-v z) := by
  have hcube : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r) ⊆ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r₀) := by
    intro y hy
    apply (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff x y (16*r₀)).2
    intro i
    exact lt_of_lt_of_le ((PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff x y (16*r)).1 hy i) (by linarith)
  have htime : Icc s (s+T) ⊆ closure (Ioo (t₀-2*T₀) t₀) := by
    intro t ht
    apply subset_closure
    constructor <;> linarith [ht.1, ht.2]
  have hclosed : closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r)) ×ˢ Icc s (s+T) ⊆
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r₀) ×ˢ Ioo (t₀-2*T₀) t₀) := by
    rw [closure_prod_eq]
    exact Set.prod_mono (closure_mono hcube) htime
  have hsmall : PParabolic.spaceTimeCylinder (Metric.ball x (2*r))
      (t₀-2*T) (t₀-T) ⊆ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r₀) ×ˢ Ioo (t₀-2*T₀) t₀ := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    constructor
    · apply (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff x y (16*r₀)).2
      have hdist := Metric.mem_ball.mp hy
      have hrad : 0 < 2*r := by positivity
      have hcoords := (dist_pi_lt_iff hrad).mp hdist
      intro i
      have hi := hcoords i
      rw [Real.dist_eq] at hi
      exact lt_of_lt_of_le hi (by nlinarith)
    · constructor <;> linarith [ht.1, ht.2]
  have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder
      (Metric.ball x (2*r)) (t₀-2*T) (t₀-T))) := by
    apply IsCompact.of_isClosed_subset ?_ isClosed_closure
      (show closure (PParabolic.spaceTimeCylinder (Metric.ball x (2*r))
        (t₀-2*T) (t₀-T)) ⊆
        Metric.closedBall x (2*r) ×ˢ Icc (t₀-2*T) (t₀-T) from ?_)
    · exact (isCompact_closedBall x (2*r)).prod isCompact_Icc
    · apply closure_minimal ?_ (Metric.isClosed_closedBall.prod isClosed_Icc)
      rintro ⟨y,t⟩ ⟨hy,ht⟩
      exact ⟨Metric.ball_subset_closedBall hy, ⟨ht.1.le, ht.2.le⟩⟩
  have hsub : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r) ×ˢ Ioo s (s+T) ⊆
      PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*r) ×ˢ Ioo (t₀-2*T) t₀ := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    exact ⟨hy, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  refine ⟨hclosed.trans hQ, (closure_mono hsmall).trans hQ, hcompact, ?_⟩
  have hb := ae_mono (Measure.restrict_mono hsub le_rfl) hbound
  filter_upwards [hb] with z hz
  linarith
end Wiener.Resolutivity.Dirichlet
