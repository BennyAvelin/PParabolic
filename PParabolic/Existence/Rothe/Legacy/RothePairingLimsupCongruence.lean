/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.Order.LiminfLimsup
import PParabolic.FunctionSpaces.Internal.LibrarySuggestionsDeny
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Obstacle
end Wiener.Resolutivity.Obstacle

@[expose] public section
namespace Wiener.Resolutivity.Obstacle
open Filter

theorem _root_.PParabolic.Existence.Internal.Resolutivity.Obstacle.rothe_pairing_limsup_congr {X Y : Type*}
    (P I : X → Y → ℝ) (hPI : ∀ v g, P v g = I v g)
    (un : ℕ → X) (bn : ℕ → Y) (u : X) (b : Y)
    (hlim : limsup (fun j => ((I (un j) (bn j) : ℝ) : EReal)) atTop ≤
      ((I u b : ℝ) : EReal)) :
    limsup (fun j => ((P (un j) (bn j) : ℝ) : EReal)) atTop ≤
      ((P u b : ℝ) : EReal) := by
  have hs : (fun j => ((P (un j) (bn j) : ℝ) : EReal)) =
      (fun j => ((I (un j) (bn j) : ℝ) : EReal)) :=
    funext fun j => congrArg (fun r : ℝ => (r : EReal)) (hPI (un j) (bn j))
  calc
    _ = limsup (fun j => ((I (un j) (bn j) : ℝ) : EReal)) atTop :=
      congrArg (fun seq : ℕ → EReal => limsup seq atTop) hs
    _ ≤ ((I u b : ℝ) : EReal) := hlim
    _ = _ := congrArg (fun r : ℝ => (r : EReal)) (hPI u b).symm
end Wiener.Resolutivity.Obstacle
