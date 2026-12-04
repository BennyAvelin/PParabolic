/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.FiniteCubeUnionTerminalMass
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Comparison Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.finite_cube_union_contact_tube_terminal_mass
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (d : PParabolic.CapacityDatum n) (N : ℕ) (x0 : Fin N → PParabolic.Space n)
    (r s T : Fin N → ℝ) (hr : ∀ j, 0 < r j) (hst : ∀ j, s j < T j)
    (hK : d.compactSet = ⋃ j : Fin N,
      (Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) ×ˢ Icc (s j) (T j))) :
    let U := PParabolic.Capacity.continuation d
    let P : PParabolic.Space n × ℝ → ℝ := fun z =>
      (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
    let C : Fin N → Set (PParabolic.Space n) := fun j =>
      Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
    (∀ j, ∀ z, PParabolic.Supersolutions.Comparison.pointwiseReduction p U
      ((C j ×ˢ Icc (s j) (T j)).indicator (fun _ => d.height)) z ≤
      PParabolic.Supersolutions.Comparison.pointwiseReduction p U (PParabolic.Capacity.obstacle d) z) ∧
    (∀ j, ∀ z, PParabolic.balayage p d.radius d.bottom
      ((C j ×ˢ Icc (s j) (T j)).indicator (fun _ => d.height)) z ≤
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z) ∧
    (∀ j, ∀ z ∈ C j ×ˢ Ioc (s j) (T j),
      PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z = (d.height : EReal)) ∧
    (∀ j, ∀ ε : ℝ, 0 < ε → ∃ (V : Set (PParabolic.Space n)) (δ : ℝ),
      IsOpen V ∧ C j ⊆ V ∧ V ⊆ PParabolic.euclideanBall d.radius ∧ 0 < δ ∧ d.bottom < T j-δ ∧
      ∀ x ∈ V, ∀ t ∈ Ioo (T j-δ) (T j+δ),
        ((d.height-ε : ℝ) : EReal) ≤
          PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t) ∧
        PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) (x,t) ≤ (d.height : EReal)) ∧
    ∃! μ : Measure U, IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
      (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U P G ∧ ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val) (volume.restrict U) ∧
          (∫ z in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val z) = ∫ z : U, φ.val z.val ∂μ) ∧
      ∀ j, μ (Subtype.val ⁻¹' (C j ×ˢ ({T j} : Set ℝ))) = 0 := by
  classical
  dsimp only
  let C : Fin N → Set (PParabolic.Space n) := fun j =>
    Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j))
  let P : PParabolic.Space n × ℝ → ℝ := fun z =>
    (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
  have hsub (j : Fin N) : C j ×ˢ Icc (s j) (T j) ⊆ d.compactSet := by
    intro z hz
    rw [hK]
    exact mem_iUnion.mpr ⟨j,hz⟩
  have hbs (j : Fin N) : d.bottom < s j := by
    have hx : x0 j ∈ C j := by
      intro i _
      exact ⟨le_rfl,by linarith [hr j]⟩
    have hz : (x0 j,s j) ∈ d.compactSet := hsub j ⟨hx,le_rfl,(hst j).le⟩
    exact (d.subset hz).2.1
  have hCint (j : Fin N) : (interior (C j)).Nonempty := by
    let y : PParabolic.Space n := fun i => x0 j i + r j/2
    refine ⟨y,?_⟩
    rw [show C j = Set.pi Set.univ (fun i : Fin n => Icc (x0 j i) (x0 j i+r j)) from rfl,
      interior_pi_set (Set.toFinite _)]
    intro i _
    change y i ∈ interior (Icc (x0 j i) (x0 j i+r j))
    rw [interior_Icc]
    dsimp [y]
    constructor <;> linarith [hr j]
  have hCube (j : Fin N) : ∀ i k : Fin n,
      (x0 j i+r j)-x0 j i = (x0 j k+r j)-x0 j k := by
    intro i k
    ring
  have hbase := PParabolic.Capacity.Internal.Necessity.finite_cube_union_potential_contact_terminal_mass hn p hp d N x0 r s T hr hst hK
  dsimp only at hbase
  refine ⟨hbase.1,hbase.2.1,hbase.2.2.1,?_,hbase.2.2.2⟩
  intro j
  exact PParabolic.Capacity.Internal.Necessity.compact_potential_selected_box_top_tube hn p hp d (s j) (T j)
    (hbs j) (hst j) (x0 j) (fun i => x0 j i+r j) (hCint j) (hCube j) (hsub j)
end Wiener.Necessity
end
