/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.ParabolicSobolev.Graph
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open MeasureTheory Wiener

/-- Negation preserves the dual derivative's time integrability. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_dual_path_neg_memLp {n : ℕ} {D : Set (PParabolic.Space n)}
    (p : PParabolic.Exponent) (hD : IsOpen D) (a b : ℝ)
    (g : ℝ → StrongDual ℝ (PParabolic.MixedGraph p hD))
    (hg : MemLp g p.dual.q (volume.restrict (Set.Ioo a b))) :
    MemLp (fun t => -g t) p.dual.q (volume.restrict (Set.Ioo a b)) := by
  let E := StrongDual ℝ (PParabolic.MixedGraph p hD)
  let inst : NormedAddCommGroup E := inferInstance
  change MemLp (-(g : ℝ → E)) p.dual.q (volume.restrict (Set.Ioo a b))
  exact @MemLp.neg ℝ E _ p.dual.q _ inst (g : ℝ → E) hg
end Wiener.Resolutivity.Dirichlet
