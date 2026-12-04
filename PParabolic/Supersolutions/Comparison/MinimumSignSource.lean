/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Properties
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
open Set Wiener
namespace Wiener.Comparison
theorem _root_.PParabolic.Supersolutions.Internal.Comparison.minimum_sign_source {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) :
    (∀ v w : PParabolic.Space n × ℝ → EReal,
      PParabolic.IsSuperparabolic p U v → PParabolic.IsSuperparabolic p U w →
      PParabolic.IsSuperparabolic p U (fun z => min (v z) (w z))) ∧
    (∀ v : PParabolic.Space n × ℝ → EReal,
      (PParabolic.IsSuperparabolic p U v ↔ PParabolic.IsSubparabolic p U (fun z => -v z)) ∧
      (PParabolic.IsSubparabolic p U v ↔ PParabolic.IsSuperparabolic p U (fun z => -v z))) ∧
    (∀ u : PParabolic.Space n × ℝ → ℝ,
      (PParabolic.IsWeakSupersolution p U u ↔
        PParabolic.IsWeakSubsolution p U (fun z => -u z)) ∧
      (PParabolic.IsWeakSubsolution p U u ↔
        PParabolic.IsWeakSupersolution p U (fun z => -u z))) ∧
    (∀ c : ℝ, PParabolic.IsPParabolic p U (fun _ => c)) :=
  PParabolic.Supersolutions.Internal.Comparison.minimum_sign_and_constants p U hU
end Wiener.Comparison
