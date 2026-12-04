/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ReplacementFlux.WeightedMoment
public import PParabolic.Regularity.Degenerate.ReplacementFlux.TimeExponents
public import PParabolic.Regularity.Degenerate.ReplacementFlux.Parameters
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Filter
namespace Wiener.Necessity
open Evolution

/-- The two actual moments in the weighted homogeneous energy estimate,
with their exact positive time primitives. Membership is derived from mass,
height and spatial L1 membership, including at zero values of the field. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.homogeneous_energy_moments {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] (n : ℕ) (p : PParabolic.Exponent) (hp : 2 < p.val)
    {b T : ℝ} (hbt : b < T) (v : α × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (hv : AEStronglyMeasurable v (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
    (hi : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, Integrable (fun x => v (x,t)) μ)
    (C S : ℝ) (hC : 0 ≤ C) (hS : 0 < S)
    (hn : ∀ᵐ y ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T), 0 ≤ v y)
    (hh : ∀ᵐ y ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T),
      v y ≤ C*(y.2.val-b)^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))*S^(p.val/((n:ℝ)*(p.val-2)+p.val)))
    (hm : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (∫ x, v (x,t) ∂μ) ≤ S) :
    let L := (n:ℝ)*(p.val-2)+p.val
    let beta := (p.val-2)/(2*(p.val-1))
    let gamma := 1/(2*(p.val-1))
    let a1 := gamma-(n:ℝ)*beta/L
    let a2 := 1+gamma-(n:ℝ)*(p.val-2+beta)/L
    (Integrable (fun y => (y.2.val-b)^(gamma-1)*(v y)^(1+beta)) (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      (∫ y, (y.2.val-b)^(gamma-1)*(v y)^(1+beta) ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ≤
        (C^beta/a1)*S^(1+p.val*beta/L)*(T-b)^a1) ∧
    (Integrable (fun y => (y.2.val-b)^gamma*(v y)^(p.val-1+beta)) (μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
      (∫ y, (y.2.val-b)^gamma*(v y)^(p.val-1+beta) ∂μ.prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ≤
        (C^(p.val-2+beta)/a2)*S^(1+p.val*(p.val-2+beta)/L)*(T-b)^a2) := by
  dsimp only
  let L := (n:ℝ)*(p.val-2)+p.val
  let beta := (p.val-2)/(2*(p.val-1))
  let gamma := 1/(2*(p.val-1))
  have hb : 0 < beta := (PParabolic.Regularity.Internal.Necessity.homogeneous_flux_beta_range p hp).1
  have hex := PParabolic.Regularity.Internal.Necessity.homogeneous_moment_time_exponents n p hp
  have e1 : 1+(gamma-1)-((n:ℝ)/L)*(1+beta-1) = gamma-(n:ℝ)*beta/L := by ring
  have e2 : 1+gamma-((n:ℝ)/L)*(p.val-1+beta-1) = 1+gamma-(n:ℝ)*(p.val-2+beta)/L := by ring
  have H1 := PParabolic.Regularity.Internal.Necessity.weighted_product_moment_bound μ hbt v hv hi C S (gamma-1) ((n:ℝ)/L)
    (p.val/L) (1+beta) hC hS (by linarith) hn (by simpa only [neg_div] using hh) hm
    (by rw [e1]; exact hex.2.2.2.2.1)
  have H2 := PParabolic.Regularity.Internal.Necessity.weighted_product_moment_bound μ hbt v hv hi C S gamma ((n:ℝ)/L)
    (p.val/L) (p.val-1+beta) hC hS (by linarith) hn (by simpa only [neg_div] using hh) hm
    (by rw [e2]; exact hex.2.2.2.2.2.1)
  constructor
  · refine ⟨H1.1,H1.2.trans_eq ?_⟩
    rw [e1,show 1+beta-1=beta by ring,show 1+(p.val/L)*beta=1+p.val*beta/L by ring]
    ring
  · refine ⟨H2.1,H2.2.trans_eq ?_⟩
    rw [e2,show p.val-1+beta-1=p.val-2+beta by ring,
      show 1+(p.val/L)*(p.val-2+beta)=1+p.val*(p.val-2+beta)/L by ring]
    ring
end Wiener.Necessity
