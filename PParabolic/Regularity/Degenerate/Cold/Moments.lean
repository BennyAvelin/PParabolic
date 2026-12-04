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
import PParabolic.Regularity.Singular.Necessity.ExcessShiftSmoothing
import PParabolic.Regularity.Singular.GoodBottomComparisonSource
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.Regularity.Moser.Cutoff.Product
import PParabolic.Regularity.Entropy.Calculus.Holder
import PParabolic.Regularity.Degenerate.Cold.NegativeEnergy
import PParabolic.Regularity.Degenerate.PositiveLevelPersistence
import PParabolic.Regularity.Power.Distribution
import PParabolic.Regularity.Degenerate.Cold.ScaledMoments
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

local notation3 "coldTail" => (fun {n : ℕ} (p sigma : ℝ) (u : PParabolic.Space n × ℝ → ℝ) =>
  ∀ k : ℝ, (8 : ℝ)^(1/sigma) ≤ k →
    ∀ᵐ t ∂volume.restrict (Ioo 0 ((2 : ℝ)^p)),
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ 8*k^(1+sigma) < u (x,t)} ≤
        ENNReal.ofReal (8*k^(-sigma))*volume (PParabolic.euclideanBall (n := n) 2))

local notation3 "coldMoment" => (fun {n : ℕ} (v : PParabolic.Space n × ℝ → ℝ) (R S q : ℝ) =>
  ∫ z in PParabolic.euclideanBall R ×ˢ Ioo 0 S, (v z)^q)


local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

-- exponent selection, finite-measure power comparison,
-- literal affine pullback, reverse Holder, affine Jacobian, time restriction.
private theorem cold_final_moment_integrable {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} (hp : 2 < p.val) {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G)
    (q : ℝ) (hq0 : p.val-2 < q) :
    IntegrableOn (fun z => (u z+1)^q) (PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo 0 2) := by
  exact (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_inner_time_restriction hp hu q (by linarith only [hp,hq0])).1

private theorem cold_final_moment_bound (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma)
    (q : ℝ) (hq0 : p.val-2 < q) (hq1 : q < p.val-1+p.val/n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G →
      coldTail p.val sigma u →
      coldMoment (fun z => u z+1) (3/2) 2 q ≤ C := by
  obtain ⟨_M,C,hC,_hslo,_hsup,hscaled⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_scaled_moment_iteration n hn p hp sigma hsigma q hq0 hq1
  refine ⟨C,hC,?_⟩
  intro u G hu htail
  exact (hscaled u G hu htail).2.2.2.2.2

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_moment_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma)
    (q : ℝ) (hq0 : p.val-2 < q) (hq1 : q < p.val-1+p.val/n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G →
      coldTail p.val sigma u →
      IntegrableOn (fun z => (u z+1)^q)
        (PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo 0 2) ∧
      coldMoment (fun z => u z+1) (3/2) 2 q ≤ C := by
  obtain ⟨C,hC,hbound⟩ := Wiener.LocalEnergy.Degenerate.cold_final_moment_bound n hn p hp sigma hsigma q hq0 hq1
  refine ⟨C,hC,?_⟩
  intro u G hu htail
  exact ⟨Wiener.LocalEnergy.Degenerate.cold_final_moment_integrable hp hu q hq0,hbound u G hu htail⟩

end Wiener.LocalEnergy.Degenerate
