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
import PParabolic.Regularity.Degenerate.Cold.Moments
import PParabolic.Regularity.Degenerate.Cold.GradientFactors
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
private theorem cold_gradient_integrable_from_factors (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G)
    (htail : coldTail p.val sigma u) :
    IntegrableOn (fun z => ‖G z‖^(p.val-1))
      (PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo 0 1) := by
  obtain ⟨_C,_hC,_he0,_he1,_phi,_hphi,_hrange,_hplateau,
      _hsupport,_htop,_hderiv,hFactors⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_gradient_factor_constant n hn p hp sigma hsigma
  obtain ⟨hAint,hBint,_heq,_hqhi,_hHolder,_hBbound,_hAupper,
      _hSumBound,_hGradientBound⟩ := hFactors u G hu htail
  let e : ℝ := p.val/(2*(n : ℝ)*(p.val-1))
  let Q0 := PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo (0 : ℝ) 1
  let Q := PParabolic.euclideanBall (n := n) (3/2) ×ˢ Ioo (0 : ℝ) 2
  let v : PParabolic.Space n × ℝ → ℝ := fun z => u z+1
  have hQsub : Q0 ⊆ Q := by
    intro z hz
    refine ⟨?_,hz.2.1,by linarith only [hz.2.2]⟩
    have hx : PParabolic.spatialLength z.1 < 5/4 := hz.1
    change PParabolic.spatialLength z.1 < 3/2
    linarith only [hx]
  rcases PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_unscaled_gradient_data hp hu with
    ⟨_hraw,_hpaths,_hlocal,⟨L,hL⟩⟩
  have hVnonQ0 : ∀ᵐ z ∂volume.restrict Q0, 1 ≤ v z := by
    have hL0 := hL.filter_mono
      (ae_mono (Measure.restrict_mono hQsub le_rfl))
    filter_upwards [hL0] with z hz
    exact hz.1
  have hHolder := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_weighted_gradient_holder p hp e v G
    (volume.restrict Q0) hVnonQ0 hAint hBint
  exact hHolder.1

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_gradient_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G →
      coldTail p.val sigma u →
      IntegrableOn (fun z => ‖G z‖^(p.val-1))
        (PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo 0 1) ∧
      (∫ z in PParabolic.euclideanBall (n := n) (5/4) ×ˢ Ioo 0 1, ‖G z‖^(p.val-1)) ≤ C := by
  obtain ⟨C,hC,_he0,_he1,_phi,_hphi,_hrange,_hplateau,
      _hsupport,_htop,_hderiv,hFactors⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_gradient_factor_constant n hn p hp sigma hsigma
  refine ⟨C,hC,?_⟩
  intro u G hu htail
  obtain ⟨_hAint,_hBint,_heq,_hqhi,_hHolder,_hBbound,_hAupper,
      _hSumBound,hGradientBound⟩ := hFactors u G hu htail
  have hGradientIntegrable :=
    Wiener.LocalEnergy.Degenerate.cold_gradient_integrable_from_factors n hn p hp sigma hsigma u G hu htail
  exact ⟨hGradientIntegrable,hGradientBound⟩

-- the spatial mass cutoff on B_(5/4), equal to one
-- on B_1, with the literal C-infinity index and derivative bound.

end Wiener.LocalEnergy.Degenerate
