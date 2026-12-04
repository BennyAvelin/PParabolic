/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.Predicate
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.IsLocalWeakSolution
end Wiener.LocalEnergy.Weak.IsLocalWeakSolution
namespace Wiener.LocalEnergy.Weak.IsWeakSolutionOn
end Wiener.LocalEnergy.Weak.IsWeakSolutionOn


/-!
# How the weak-solution predicates relate

The primary notion of weak supersolution is `Raw.IsWeakSupersolutionOn p U u G`: an explicit
gradient `G`, local energy on every compact sub-cylinder of the open set `U`, and the
supersolution sign against nonnegative smooth tests. The other predicates are equivalent
forms:

* `IsWeakSupersolutionOn p U u` is the existential form:
  `weakSupersolution_iff_exists_raw` (`PParabolic.Equation.Weak.CarrierAdapters`);
* `IsWeakSolutionOn p U u` is equivalent to an explicit-gradient equation:
  `weakSolution_iff_exists_raw_equation` (`PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle`);
* `Raw.IsHomogeneousOn p U u G` is the explicit-gradient solution with integrable weak
  integrands: `isWeakSolutionOn_iff_exists_homogeneous` below;
* the cylinder structures `IsLocalWeakSolution p D b T u G` and
  `IsLocalWeakSubsolution p D b T u G` are the open-set predicates on `cylinder D b T`, with an
  explicit coherent gradient: `isWeakSolutionOn_cylinder_iff` and
  `isWeakSubsolutionOn_cylinder_iff` below.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter Wiener

namespace Wiener.LocalEnergy.Weak

variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}

/-- A local weak solution on a cylinder is a weak solution on the open cylinder. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.toOpenDomain {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u G) : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) u := by
  obtain ⟨hB, hG⟩ := h.toHasLocalEnergy.open_carriers
  refine ⟨hB, G, hG, ?_⟩
  intro φ
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  rw [← hμ]
  exact h.equation φ

/-- A weak solution on an open cylinder is a local weak solution there, with a coherent
gradient. -/
theorem _root_.PParabolic.IsWeakSolution.Internal.exists_local_cylinder (hu : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) u) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) u G ∧
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u G := by
  obtain ⟨G, hG, hi⟩ := hu.2
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  refine ⟨G, hG, ⟨⟨hμ.symm ▸ hu.1.1, hμ.symm ▸ hG.1, ?_⟩, ?_⟩⟩
  · intro V hV hcV hVD α β haα hαβ hβb
    have hcl : closure (PParabolic.spaceTimeCylinder V α β) = closure V ×ˢ Icc α β := by
      rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hαβ.ne]
    apply hG.2 V hV α β hαβ (hcl.symm ▸ hcV.prod isCompact_Icc)
    rw [hcl]
    rintro y ⟨hyV, hyt⟩
    exact ⟨hVD hyV, haα.trans_le hyt.1, hyt.2.trans_lt hβb⟩
  · intro φ
    rw [hμ]
    exact hi φ

/-- On an open cylinder, the weak solutions are exactly the local weak solutions with some
gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.LocalEnergy.Weak.isWeakSolutionOn_cylinder_iff :
    PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) u ↔
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u G :=
  ⟨fun hu => ((PParabolic.IsWeakSolution.Internal.exists_local_cylinder (hu := hu))).imp fun _ hG => hG.2,
    fun ⟨_, hG⟩ => (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.toOpenDomain (h := hG))⟩

/-- On an open cylinder, the weak subsolutions are exactly the local weak subsolutions with
some gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.LocalEnergy.Weak.isWeakSubsolutionOn_cylinder_iff :
    PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) u ↔
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b u G :=
  ⟨fun hu => ((PParabolic.IsWeakSubsolution.Internal.exists_local_cylinder (hu := hu))).imp fun _ hG => hG.2,
    fun ⟨_, hG⟩ => (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.toOpenDomain (h := hG))⟩

/-- On an open set, the weak solutions are exactly the functions that solve the homogeneous
equation with some explicit gradient. -/
theorem _root_.PParabolic.Dirichlet.Internal.LocalEnergy.Weak.isWeakSolutionOn_iff_exists_homogeneous {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) :
    PParabolic.IsWeakSolution p U u ↔ ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G :=
  ⟨PParabolic.IsWeakSolution.Internal.exists_raw_homogeneous p U hU u,
    fun ⟨G, hG⟩ => (PParabolic.Dirichlet.Internal.LocalEnergy.Weak.weakSolution_iff_exists_raw_equation p U u).2 ⟨G, hG.1, fun φ => (hG.2 φ).2⟩⟩

end Wiener.LocalEnergy.Weak
