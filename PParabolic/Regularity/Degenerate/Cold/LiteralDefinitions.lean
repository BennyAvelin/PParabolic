/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldTail {n : ℕ} (p sigma : ℝ) (u : PParabolic.Space n × ℝ → ℝ) : Prop :=
  ∀ k : ℝ, (8 : ℝ)^(1/sigma) ≤ k →
    ∀ᵐ t ∂volume.restrict (Ioo 0 ((2 : ℝ)^p)),
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ 8*k^(1+sigma) < u (x,t)} ≤
        ENNReal.ofReal (8*k^(-sigma))*volume (PParabolic.euclideanBall (n := n) 2)

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldMoment {n : ℕ} (v : PParabolic.Space n × ℝ → ℝ) (R S q : ℝ) : ℝ :=
  ∫ z in PParabolic.euclideanBall R ×ˢ Ioo 0 S, (v z)^q

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldLocalL2Path {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) : Prop :=
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0)

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius (rho : ℝ) (M j : ℕ) : ℝ :=
  2-(2-rho)*(1-(2 : ℝ)^(-(j : ℝ)))/(1-(2 : ℝ)^(-(M : ℝ)-1))

end Wiener.LocalEnergy.Degenerate
