/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Resolutivity.Argument.MollifierLimit
import PParabolic.FunctionSpaces.GelfandTriple.Source.LionsMagenesEnergyPath
import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
import PParabolic.Existence.Rothe.Legacy.ShiftedFluxContinuity
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument


@[expose] public section
noncomputable section

open MeasureTheory Set
open Filter
open scoped ENNReal ContDiff Topology
open Wiener.LocalEnergy.Weak

namespace Wiener.Resolutivity.Argument

/-- The source time-mollification step for a difference of weak shifted
solutions. The public conclusion includes the subtracted equation, the
mollified test identities, strong local convergence, and the limiting
cutoff identity. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Argument.source_shifted_difference_time_mollification {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {U C C' : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hC : IsCompact C) (hC' : IsCompact C') (hCC' : C ⊆ C') (hC'U : C' ⊆ U)
    {h0 : ℝ} (hh0 : 0 < h0)
    (hbuffer : ∀ z ∈ C, ∀ t : ℝ, |t| ≤ h0 → (z.1,z.2-t) ∈ C')
    {κ : ℝ → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hcκ : HasCompactSupport κ)
    (hκs : tsupport κ ⊆ Icc (-1) 1) (hκn : ∀ t, 0 ≤ κ t) (hκi : ∫ t, κ t = 1)
    {a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {u₁ u₂ : PParabolic.Space n × ℝ → ℝ} {g₁ g₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {F₁ F₂ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hF₁eq : ∀ z, F₁ z = PParabolic.Equation.pFlux p (a z + g₁ z) - PParabolic.Equation.pFlux p (a z))
    (hF₂eq : ∀ z, F₂ z = PParabolic.Equation.pFlux p (a z + g₂ z) - PParabolic.Equation.pFlux p (a z))
    (r : PParabolic.Space n × ℝ → ℝ)
    (hE₁ : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u₁ g₁)
    (hE₂ : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u₂ g₂)
    (ha : MemLp a p.q (volume.restrict C'))
    (hu₁₂ : MemLp u₁ 2 (volume.restrict C'))
    (hu₂₂ : MemLp u₂ 2 (volume.restrict C'))
    (hweak₁ : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (fun z => -u₁ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (F₁ z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) (volume.restrict U) ∧
      Integrable (fun z => r z * ψ.val z) (volume.restrict U) ∧
      (∫ z in U, -u₁ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (F₁ z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) =
        (∫ z in U, r z * ψ.val z))
    (hweak₂ : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      Integrable (fun z => -u₂ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (F₂ z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) (volume.restrict U) ∧
      Integrable (fun z => r z * ψ.val z) (volume.restrict U) ∧
      (∫ z in U, -u₂ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (F₂ z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) =
        (∫ z in U, r z * ψ.val z))
    (η : PParabolic.Analysis.smoothTestSubmodule (interior C)) :
    let u : PParabolic.Space n × ℝ → ℝ := fun z => u₁ z - u₂ z
    let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => g₁ z - g₂ z
    let J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => F₁ z - F₂ z
    let wh := fun h (z : PParabolic.Space n × ℝ) => ∫ s : ℝ,
      (h⁻¹ * κ (s / h)) * (U.indicator u) (z.1,z.2-s)
    let gh := fun h (z : PParabolic.Space n × ℝ) => ∫ s : ℝ,
      (h⁻¹ * κ (s / h)) • (U.indicator g) (z.1,z.2-s)
    let Jh := fun h (z : PParabolic.Space n × ℝ) => ∫ s : ℝ,
      (h⁻¹ * κ (s / h)) • (U.indicator J) (z.1,z.2-s)
    let dh := fun h (z : PParabolic.Space n × ℝ) => ∫ s : ℝ,
      (h⁻¹)^2 * deriv κ (s / h) * (U.indicator u) (z.1,z.2-s)
    let ζ : PParabolic.Space n × ℝ → ℝ := fun z => η.val z * η.val z
    let b : PParabolic.Space n × ℝ → ℝ := fun z => η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z
    (∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) = 0) ∧
      (∀ z, J z = PParabolic.Equation.pFlux p (a z + g₁ z) - PParabolic.Equation.pFlux p (a z + g₂ z)) ∧
      (∀ (h : ℝ) (_hh : h ∈ Ioo 0 h0),
        MemLp (wh h) 2 (volume.restrict C) ∧
        MemLp (wh h) p.q (volume.restrict C) ∧
        MemLp (gh h) p.q (volume.restrict C) ∧
        MemLp (Jh h) p.dual.q (volume.restrict C) ∧
        MemLp (dh h) 2 (volume.restrict C) ∧
        (∀ᵐ z ∂(volume.restrict C), HasDerivAt
          (fun t => ∫ s : ℝ, h⁻¹ * κ (s / h) * (U.indicator u) (z.1,t-s))
          (dh h z) z.2) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (interior C),
          (∫ z in C, dh h z * φ.val z +
            inner ℝ (Jh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) = 0) ∧
        (ContDiff ℝ (⊤ : ℕ∞) ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ interior C) ∧
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (interior C) (fun z => ζ z * wh h z)
          (fun z => ζ z • gh h z + wh h z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z) ∧
        (∫ z in C, dh h z * (ζ z * wh h z) +
          inner ℝ (Jh h z) (ζ z • gh h z + wh h z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ζ z)) = 0 ∧
        (∫ z in C, ζ z * wh h z * dh h z) =
          -∫ z in C, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z * (wh h z)^2 ∧
        (∫ z in C, ζ z * inner ℝ (Jh h z) (gh h z)) =
          (∫ z in C, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z * (wh h z)^2) -
            2 * ∫ z in C, η.val z * wh h z *
              inner ℝ (Jh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z)) ∧
      Tendsto (fun h => eLpNorm (fun z => wh h z - u z) 2
        (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => eLpNorm (fun z => wh h z - u z) p.q
        (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => eLpNorm (fun z => gh h z - g z) p.q
        (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun h => eLpNorm (fun z => Jh h z - J z) p.dual.q
        (volume.restrict C)) (𝓝[>] 0) (𝓝 0) ∧
      (Tendsto (fun h => ∫ z in C, η.val z^2 * inner ℝ (Jh h z) (gh h z))
          (𝓝[>] 0) (𝓝 (∫ z in C, η.val z^2 * inner ℝ (J z) (g z))) ∧
        Tendsto (fun h => ∫ z in C, b z * (wh h z)^2)
          (𝓝[>] 0) (𝓝 (∫ z in C, b z * (u z)^2)) ∧
        Tendsto (fun h => ∫ z in C, η.val z * wh h z *
            inner ℝ (Jh h z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z))
          (𝓝[>] 0) (𝓝 (∫ z in C, η.val z * u z *
            inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z)))) ∧
      ((∫ z in C, η.val z^2 * inner ℝ (J z) (g z)) =
        (∫ z in C, b z * (u z)^2) -
          2 * (∫ z in C, η.val z * u z *
            inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z))) := by
  dsimp only
  let u : PParabolic.Space n × ℝ → ℝ := fun z => u₁ z - u₂ z
  let g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => g₁ z - g₂ z
  let J : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => F₁ z - F₂ z
  have hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u g := PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen.sub hE₁ hE₂
  let μC' : Measure (PParabolic.Space n × ℝ) := volume.restrict C'
  let : IsFiniteMeasure μC' := isFiniteMeasure_restrict.mpr hC'.measure_lt_top.ne
  obtain ⟨_, hg₁p⟩ := hE₁.memLp_compact hU hC' hC'U
  obtain ⟨_, hg₂p⟩ := hE₂.memLp_compact hU hC' hC'U
  have hF₁mem : MemLp F₁ p.dual.q (volume.restrict C') := by
    have hshift := (PParabolic.Existence.Internal.shiftedFlux_integrability hn p 0 (by intro hp; rfl)
      a g₁ ha hg₁p 0 0).1
    have hsource : MemLp (fun z => PParabolic.Equation.pFlux p (a z + g₁ z) - PParabolic.Equation.pFlux p (a z))
        p.dual.q (volume.restrict C') := by
      simpa only [PParabolic.Existence.Internal.shiftedFlux, PParabolic.Equation.Internal.regularizedFlux_zero_parameter] using hshift
    exact (memLp_congr_ae (ae_of_all _ hF₁eq)).2 hsource
  have hF₂mem : MemLp F₂ p.dual.q (volume.restrict C') := by
    have hshift := (PParabolic.Existence.Internal.shiftedFlux_integrability hn p 0 (by intro hp; rfl)
      a g₂ ha hg₂p 0 0).1
    have hsource : MemLp (fun z => PParabolic.Equation.pFlux p (a z + g₂ z) - PParabolic.Equation.pFlux p (a z))
        p.dual.q (volume.restrict C') := by
      simpa only [PParabolic.Existence.Internal.shiftedFlux, PParabolic.Equation.Internal.regularizedFlux_zero_parameter] using hshift
    exact (memLp_congr_ae (ae_of_all _ hF₂eq)).2 hsource
  have hu2 : MemLp u 2 (volume.restrict C') := by
    change MemLp (u₁ - u₂) 2 (volume.restrict C')
    exact hu₁₂.sub hu₂₂
  have hJ : MemLp J p.dual.q (volume.restrict C') := by
    change MemLp (F₁ - F₂) p.dual.q (volume.restrict C')
    exact hF₁mem.sub hF₂mem
  have heq : ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ z in U, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
        inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) = 0 := by
    intro ψ
    have h1 := hweak₁ ψ
    have h2 := hweak₂ ψ
    have hdiff : (fun z =>
        -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (J z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) =
        (fun z => (-u₁ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
            inner ℝ (F₁ z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) -
          (-u₂ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
            inner ℝ (F₂ z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z))) := by
      funext z
      simp [u, J, sub_mul, inner_sub_left]
      ring
    calc
      _ = ∫ z, ((-u₁ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
            inner ℝ (F₁ z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) -
          (-u₂ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
            inner ℝ (F₂ z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)))
            ∂volume.restrict U := by
        apply integral_congr_ae
        exact ae_of_all _ (fun z => congrFun hdiff z)
      _ = (∫ z in U, -u₁ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
            inner ℝ (F₁ z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) -
          (∫ z in U, -u₂ z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
            inner ℝ (F₂ z) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) :=
        integral_sub h1.1 h2.1
      _ = (∫ z in U, r z * ψ.val z) - (∫ z in U, r z * ψ.val z) := by
        rw [h1.2.2, h2.2.2]
      _ = 0 := sub_self _
  have hflux : ∀ z, J z = PParabolic.Equation.pFlux p (a z + g₁ z) - PParabolic.Equation.pFlux p (a z + g₂ z) := by
    intro z
    calc
      _ = (PParabolic.Equation.pFlux p (a z + g₁ z) - PParabolic.Equation.pFlux p (a z)) -
          (PParabolic.Equation.pFlux p (a z + g₂ z) - PParabolic.Equation.pFlux p (a z)) := by
        simp only [J, hF₁eq z, hF₂eq z]
      _ = _ := by abel
  obtain ⟨hup, hgp⟩ := hE.memLp_compact hU hC' hC'U
  have hstep := fun (h : ℝ) (hh : h ∈ Ioo 0 h0) =>
    PParabolic.Regularity.Internal.Resolutivity.mollified_product_test_step p hn hU hC hC' hCC' hC'U hh0 hbuffer
      hκ hcκ hκs hκn hκi hE hu2 hJ heq η hh
  have hconv := PParabolic.Regularity.Internal.Resolutivity.local_mollifier_convergence p hC hC' hCC' hC'U hh0 hbuffer
    hκ hcκ hκs hκn hκi hu2 hup hgp hJ
  have hlimit := PParabolic.Regularity.Internal.Resolutivity.mollifier_limit_product_identity p hn hU hC hC' hCC' hC'U
    hh0 hbuffer hκ hcκ hκs hκn hκi hE hu2 hJ heq η
  refine ⟨heq, ?_⟩
  refine ⟨hflux, ?_⟩
  refine ⟨?_, ?_⟩
  · intro h hh
    simpa only [u, g, J] using hstep h hh
  · rcases hconv with ⟨_, hL2, hLp, hGrad, hFlux⟩
    refine ⟨hL2, hLp, hGrad, hFlux, ?_⟩
    simpa only [u, g, J] using hlimit

end Wiener.Resolutivity.Argument
end
