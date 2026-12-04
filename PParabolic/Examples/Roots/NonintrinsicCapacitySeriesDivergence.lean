/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Perron
public import PParabolic.Capacity.IntrinsicCapacity
import PParabolic.Examples.PowerDomain.NonintrinsicCapacity
import PParabolic.Examples.PowerDomain.IrregularApplication
import PParabolic.Examples.PowerDomain.PowerDomain
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples

public section
noncomputable section

namespace Wiener.Examples
open Wiener Wiener.PotentialTheory Wiener.Sufficiency Wiener.Selection Filter
open scoped Topology

/-- The paper's remark `rem:g-nonintrinsic-capacity`: for the
critical power domain with `C 4^{1/p} ≤ 1/4`, the height-one test sets give a divergent
capacity series at every height `a` and every power `θ`, although the origin is irregular.
-/
theorem _root_.PParabolic.Examples.Internal.Legacy.Examples.nonintrinsic_capacity_series_diverges {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < n) (C : ℝ) (hC : 0 < C)
    (hC4 : C * 4 ^ (1 / p.val) ≤ 1 / 4) :
    let Θ : Set (PParabolic.Space n × ℝ) :=
      {z | PParabolic.spatialLength z.1 < C * (-z.2) ^ (1 / p.val) ∧ -1 < z.2 ∧ z.2 < 0}
    (∀ ζ : frontier Θ, (ζ : PParabolic.Space n × ℝ) = 0 → ¬ PParabolic.Perron.Internal.Legacy.PotentialTheory.IsPerronRegular hn p Θ ζ) ∧
      ∀ T : PParabolic.IntrinsicData n p, T.theta = Θ → ∀ (a : ℝ) (ha : 0 < a) (θ : ℝ), 0 < θ →
        PParabolic.Analysis.Internal.Selection.DivergesNonnegativeSeries (fun j => if 3 ≤ j then
          (PParabolic.Capacity.Internal.Legacy.Sufficiency.capc_a hn p (Or.inr hp) T a ha j 1 one_pos /
            (a * PParabolic.intrinsicTime j ^ ((n : ℝ) / p.val))) ^ θ else 0) := by
  classical
  refine ⟨?_, ?_⟩
  · intro ζ hζ
    have htopo := PParabolic.Examples.Internal.Examples.power_domain_bounded_open_boundary hn C (1 / p.val) hC
      (one_div_pos.mpr p.pos)
    have hirreg := PParabolic.Examples.Internal.Examples.power_domain_irregular_application hn p hp hpn C (1 / p.val)
      hC (one_div_pos.mpr p.pos) le_rfl
    have hζeq : ζ = ⟨(0 : PParabolic.Space n × ℝ), htopo.2.2⟩ := by
      apply Subtype.ext
      exact hζ
    subst ζ
    simpa only [PParabolic.Examples.powerDomain] using hirreg
  · intro T hT a ha θ hθ
    exact PParabolic.Examples.Internal.Examples.PowerDomain.nonintrinsic_capacity_series_diverges hn p hp hpn C hC hC4 T (by simpa only [PParabolic.Examples.powerDomain] using hT) a ha θ hθ

end Wiener.Examples
