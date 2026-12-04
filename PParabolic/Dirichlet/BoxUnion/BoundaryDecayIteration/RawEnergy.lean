/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.FunctionSpaces.Sobolev.BochnerFoundations.SobolevApplications
public import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
public import PParabolic.Equation.Evolution.CellReaction
public import PParabolic.Existence.Rothe.Variational.AffineDerivativeCompactness
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set Filter MeasureTheory Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal

/-- Full product Sobolev data on the source time carrier determine raw energy
on the original cylinder with the same value and gradient on every interior time. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_raw_energy_of_joint_sections {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (a b : ℝ)
    (V : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → ℝ)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.HilbertVec n)
    (hV : MemLp V p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b))
    (hG : MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b))
    (hweak : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => V (x,t)) (fun x i => G (x,t) i)) :
    ∃ v : PParabolic.Space n × ℝ → ℝ, ∃ g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v g ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (x : PParabolic.Space n), v (x,t.val) = V (x,t)) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.Time a b) (x : PParabolic.Space n), g (x,t.val) = G (x,t)) := by
  let emb := PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := a) (T := b)
  have hemb := PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) a b
  let v := Function.extend emb V (fun _ => 0)
  let g := Function.extend emb G (fun _ => 0)
  have hv (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b) : v (emb z) = V z :=
    hemb.injective.extend_apply V (fun _ => 0) z
  have hg (z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b) : g (emb z) = G z :=
    hemb.injective.extend_apply G (fun _ => 0) z
  have hvcomp : (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => v (z.1,z.2.val)) = V := by
    funext z
    exact hv z
  have hgcomp : (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => g (z.1,z.2.val)) = G := by
    funext z
    exact hg z
  have hvm : MemLp v p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp
    rw [hvcomp]
    exact hV
  have hgm : MemLp g p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mp
    rw [hgcomp]
    exact hG
  have hw : ∀ᵐ t ∂volume.restrict (Ioo a b),
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => v (x,t)) (fun x i => g (x,t) i) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff (b := a) (T := b)
      (P := fun t => PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => v (x,t)) (fun x i => g (x,t) i))).mp
    filter_upwards [hweak] with t ht
    have hv' : (fun x => v (x,t.val)) = fun x => V (x,t) := by
      funext x
      exact hv (x,t)
    have hg' : (fun x i => g (x,t.val) i) = fun x i => G (x,t) i := by
      funext x i
      exact congrArg (fun y : PParabolic.HilbertVec n => y i) (hg (x,t))
    rw [hv',hg']
    exact ht
  exact ⟨v,g,⟨hvm,hgm,hw⟩,fun t x => hv (x,t),fun t x => hg (x,t)⟩
end Wiener.Resolutivity.Dirichlet
