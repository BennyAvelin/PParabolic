/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.API.LocalMajorantComparison
namespace Wiener
end Wiener
namespace Wiener.Sufficiency
end Wiener.Sufficiency

public section
noncomputable section
namespace Wiener.Sufficiency
open Set Wiener Wiener.Comparison

/-- The compact potential is below every nonnegative pointwise majorant on Q. -/
theorem _root_.PParabolic.Manuscript.local_majorant_comparison {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : PParabolic.IsWienerExponent n p)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKQ : K ⊆ PParabolic.euclideanBall R ×ˢ Ioo b c)
    (w : PParabolic.Space n × ℝ → EReal)
    (hw : PParabolic.IsSuperparabolic p (PParabolic.euclideanBall R ×ˢ Ioo b c) w)
    (hw0 : ∀ z ∈ PParabolic.euclideanBall R ×ˢ Ioo b c, (0 : EReal) ≤ w z)
    (hwa : ∀ z ∈ K, (a : EReal) ≤ w z) :
    let d : PParabolic.CapacityDatum n := ⟨R,b,c,a,K,hR,hbc,ha,hK,hKQ⟩
    ∀ z : PParabolic.Capacity.cylinder d, PParabolic.capacitaryPotential p d z ≤ w z.val :=
  PParabolic.capacitaryPotential_le_of_isSuperparabolic hn p hp R b c a hR hbc ha K hK hKQ w hw hw0 hwa

end Wiener.Sufficiency
