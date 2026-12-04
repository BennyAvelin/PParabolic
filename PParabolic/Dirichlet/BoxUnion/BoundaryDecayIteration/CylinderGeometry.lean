/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.ExteriorOrthantVolume
public import PParabolic.Equation.Weak.OpenDomain
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener
open scoped Topology

/-- A centered cylinder with compact closure inside the source neighborhood. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_compact_centered_cylinder {n : ℕ} (x₀ : PParabolic.Space n) (t₀ a b : ℝ)
    (N : Set (PParabolic.Space n × ℝ)) (hN : IsOpen N) (hcenter : (x₀,t₀) ∈ N)
    (ha : a < t₀) (hb : t₀ < b) :
    ∃ r : ℝ, 0 < r ∧
      (x₀,t₀) ∈ PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r) ∧
      IsOpen (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r)) ∧
      IsCompact (closure (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r))) ∧
      closure (PParabolic.spaceTimeCylinder (Metric.ball x₀ r) (t₀-r) (t₀+r)) ⊆
        N ∩ (Set.univ ×ˢ Ioo a b) := by
  let U := N ∩ (Set.univ ×ˢ Ioo a b)
  have hU : IsOpen U := hN.inter (isOpen_univ.prod isOpen_Ioo)
  have hz : (x₀,t₀) ∈ U := ⟨hcenter, trivial, ha, hb⟩
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.mp hU (x₀,t₀) hz
  let r := e/2
  have hr : 0 < r := by dsimp [r]; linarith
  have hre : r < e := by dsimp [r]; linarith
  have hclosure : closure (PParabolic.spaceTimeCylinder
      (Metric.ball x₀ r) (t₀-r) (t₀+r)) =
      Metric.closedBall x₀ r ×ˢ Icc (t₀-r) (t₀+r) := by
    rw [PParabolic.spaceTimeCylinder, closure_prod_eq,
      closure_ball x₀ (ne_of_gt hr), closure_Ioo (by linarith : t₀-r ≠ t₀+r)]
  refine ⟨r,hr,?_,?_,?_,?_⟩
  · exact ⟨Metric.mem_ball_self hr, by constructor <;> linarith⟩
  · exact Metric.isOpen_ball.prod isOpen_Ioo
  · rw [hclosure]
    exact (isCompact_closedBall x₀ r).prod isCompact_Icc
  · rw [hclosure]
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hre
    · have ht' : dist t t₀ ≤ r := by
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      exact lt_of_le_of_lt ht' hre
end Wiener.Resolutivity.Dirichlet
