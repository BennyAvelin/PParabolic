/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Boundary.API.IsTraditionalBarrier
public import PParabolic.Examples.SodaCan.Irregularity
public import PParabolic.Examples.SodaCan.Geometry
public import PParabolic.Manuscript.SodaCan.TraditionalBarrier
public import PParabolic.Perron.API.IsRegularBoundaryPoint
import PParabolic.Perron.Perron.SodaCanInterfaces

/-! Corollary 1.3 in arXiv:2610.06497v1 gives an irregular boundary point with a traditional barrier. -/

public section

open Set
open scoped Topology

namespace PParabolic.Internal.SodaCan

/-- For 2 < p < n and 0 < l < p, the origin of the cusp of any positive height is irregular and
admits a traditional barrier (arXiv:2610.06497v1, Corollary 1.3). -/
theorem irregular_and_has_traditionalBarrier {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ)) (l θ : ℝ)
    (hl : 0 < l) (hlp : l < p.val) (hθ : 0 < θ) :
    let Θ := PParabolic.Examples.cuspDomain (n := n) l θ
    ∃ h0 : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ,
      ¬ PParabolic.IsRegularBoundaryPoint p Θ ⟨0, h0⟩ ∧
        ∃ w : PParabolic.Space n × ℝ → EReal,
          PParabolic.IsTraditionalBarrier p Θ ⟨0, h0⟩ w := by
  let Θ := PParabolic.Examples.cuspDomain (n := n) l θ
  have hnR : (2 : ℝ) < (n : ℝ) := lt_trans hp hpn
  have hn : 2 ≤ n := by exact_mod_cast hnR.le
  have h0 : (0 : PParabolic.Space n × ℝ) ∈ frontier Θ :=
    PParabolic.Examples.sodaCan_origin_mem_frontier_all_parameters hn l θ hl hθ
  let ξ : frontier Θ := ⟨0, h0⟩
  have hirregularLegacy :
      ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ξ := by
    simpa [Θ, ξ] using
      PParabolic.Examples.SodaCan.Irregularity.origin_irregular_all_heights
        hn p (by linarith) hpn hl hlp hθ
  have hirregular : ¬ PParabolic.IsRegularBoundaryPoint p Θ ξ := by
    intro hregular
    exact hirregularLegacy
      ((PParabolic.Perron.SodaCan.sourceRegularity_iff_public hn p Θ ξ).mpr hregular)
  obtain ⟨h0Barrier, ⟨w, hbarrier⟩⟩ :=
    PParabolic.Manuscript.SodaCan.exists_traditionalBarrier hn p hp l θ hl hθ
  have h0Eq : h0Barrier = h0 := Subsingleton.elim _ _
  subst h0Barrier
  exact ⟨h0, hirregular, ⟨w, by simpa [Θ] using hbarrier⟩⟩

end PParabolic.Internal.SodaCan
