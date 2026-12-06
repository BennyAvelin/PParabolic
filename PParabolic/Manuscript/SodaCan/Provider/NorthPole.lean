/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.API.IsTraditionalBarrier
public import PParabolic.Examples.SodaCan.Geometry
public import PParabolic.Examples.SodaCan.NorthPoleGeometry
public import PParabolic.Manuscript.SodaCan.OneBarrier
public import PParabolic.Perron.API.IsRegularBoundaryPoint

/-! Provider for the frozen statement from arXiv:2610.06497v1, `cor:north-pole`, main.tex:293-298. -/

public section

open Set
open scoped Topology

namespace PParabolic.Internal.SodaCan

/-- Corollary 1.4 of arXiv:2610.06497v1, using the `l = 2`, `θ = 1` cusp
and the closed Euclidean ball with center `(0,-1/2)` and radius `1/2`. -/
theorem exists_irregular_northPole {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) :
    ∃ (Θ : Set (PParabolic.Space n × ℝ)) (ζ : frontier Θ),
      IsOpen Θ ∧ IsConnected Θ ∧ Bornology.IsBounded Θ ∧
      ¬ PParabolic.IsRegularBoundaryPoint p Θ ζ ∧
      (∃ w : PParabolic.Space n × ℝ → EReal,
        PParabolic.IsTraditionalBarrier p Θ ζ w) ∧
      ∃ (c : PParabolic.Space n × ℝ) (r : ℝ),
        0 < r ∧ (ζ : PParabolic.Space n × ℝ) = (c.1, c.2 + r) ∧
        {z : PParabolic.Space n × ℝ |
          PParabolic.spatialLength (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 ≤ r ^ 2}
          ⊆ Θᶜ := by
  have hnR : (2 : ℝ) < (n : ℝ) := lt_trans hp hpn
  have hn : 2 ≤ n := by exact_mod_cast hnR.le
  let Θ := PParabolic.Examples.cuspDomain (n := n) 2 1
  have hgeometry := PParabolic.Examples.sodaCan_geometry_all_parameters
    hn 2 1 (by norm_num) (by norm_num)
  have hopen : IsOpen Θ := by simpa [Θ] using hgeometry.1
  have hbounded : Bornology.IsBounded Θ := by simpa [Θ] using hgeometry.2.1
  have h0 : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ :=
    PParabolic.Examples.sodaCan_origin_mem_frontier_all_parameters
      hn 2 1 (by norm_num) (by norm_num)
  let ζ : frontier Θ := ⟨0, h0⟩
  have hconnected : IsConnected Θ := by
    simpa [Θ] using
      (PParabolic.Examples.SodaCan.cuspDomain_two_isPathConnected hn).isConnected
  obtain ⟨h0Cor, hirrCor, ⟨w, hbarrierCor⟩⟩ :=
    PParabolic.Manuscript.SodaCan.irregular_and_has_traditionalBarrier
      p hp hpn 2 1 (by norm_num) (by linarith) (by norm_num)
  have h0Eq : h0Cor = h0 := Subsingleton.elim _ _
  subst h0Cor
  have hirregular : ¬ PParabolic.IsRegularBoundaryPoint p Θ ζ := by
    simpa [Θ, ζ] using hirrCor
  have hbarrier : PParabolic.IsTraditionalBarrier p Θ ζ w := by
    simpa [Θ, ζ] using hbarrierCor
  let c : PParabolic.Space n × ℝ := (0, -1 / 2)
  let r : ℝ := 1 / 2
  have hnorth : (ζ : PParabolic.Space n × ℝ) = (c.1, c.2 + r) := by
    change (0 : PParabolic.Space n × ℝ) = (c.1, c.2 + r)
    apply Prod.ext
    · simp [c]
    · norm_num [c, r]
  have hball :
      {z : PParabolic.Space n × ℝ |
        PParabolic.spatialLength (z.1 - c.1) ^ 2 + (z.2 - c.2) ^ 2 ≤ r ^ 2}
          ⊆ Θᶜ := by
    simpa [Θ, c, r] using
      PParabolic.Examples.SodaCan.northPoleBall_subset_compl (n := n)
  refine ⟨Θ, ζ, hopen, hconnected, hbounded, hirregular,
    ⟨w, hbarrier⟩, c, r, ?_, hnorth, hball⟩
  norm_num [r]

end PParabolic.Internal.SodaCan
