/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Coefficient.Capacity.CompactPotential
public import PParabolic.Coefficient.Capacity.ParabolicCapacity

/-!
The compact coefficient potential agrees with the continuation reduction and lies between
zero and the prescribed height. The real capacity equals the supremum of admissible
masses after embedding into the extended nonnegative reals.
-/

public section

set_option autoImplicit false

open Set
open scoped ENNReal

namespace PParabolic.Coefficient

variable {n : ℕ}

/-- The chosen compact potential realizes the literal reduction on the continuation ray
and lies between zero and the prescribed height. -/
theorem compactPotentialFormula (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) :
    ∀ z : continuation d.domain d.bottom,
      (compactPotential hn p hp ν Λ ν₁ A d z : EReal) = Internal.continuationReduction p A d z ∧
        compactPotential hn p hp ν Λ ν₁ A d z ∈ Icc 0 d.height :=
  Classical.choose_spec (existsUnique_compactPotential hn p hp ν Λ ν₁ A d).exists

/-- The chosen real capacity satisfies the finite-cylinder capacity relation and equals
the supremum of admissible masses after embedding into the extended nonnegative reals. -/
theorem parabolicCapacityFormula (hn : 2 ≤ n) (p : Exponent) (hp : IsWienerExponent n p)
    (ν Λ : ℝ) (ν₁ : 2 < p.val → ℝ) (A : StructureOperator n)
    [IsWienerStructure p ν Λ (wienerMonotonicityConstant p ν₁) A] (d : CapacityDatum n) :
    IsRealCapacity p A d (Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d) ∧
      ENNReal.ofReal (Coefficient.parabolicCapacity hn p hp ν Λ ν₁ A d) =
        sSup (admissibleCapacityMasses p A d) := by
  have h := Classical.choose_spec (existsUnique_parabolicCapacity hn p hp ν Λ ν₁ A d).exists
  exact ⟨h.1, h.2.1⟩

end PParabolic.Coefficient
