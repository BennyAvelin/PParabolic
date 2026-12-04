/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
/- Composition of the local cutoff, monotonicity, gradient identification, and
flux-limit estimates. -/
module
public import PParabolic.Regularity.Continuity.Argument.LocalIdentifyEquation
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument


@[expose] public section
noncomputable section

namespace Wiener.Resolutivity.Argument
open MeasureTheory

/-- Under the source local-energy, convergence, gradient-bound, and eventual
weak-equation data, the cutoff right side vanishes, the gradients converge
locally strongly to the weak gradient of the fixed limit, and the shifted
parabolic equation passes to that same limit. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Argument.local_cauchy_and_pass_shifted_equation {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {Q U : Set (PParabolic.Space n × ℝ)}
    (hU : IsOpen U) (hUQ : U ⊆ Q)
    (a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (r : PParabolic.Space n × ℝ → ℝ)
    (vk : ℕ → PParabolic.Space n × ℝ → ℝ)
    (gk : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (v : PParabolic.Space n × ℝ → ℝ)
    (henergy : ∀ k, PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q (vk k) (gk k))
    (ha : MeasureTheory.MemLp a p.q (MeasureTheory.volume.restrict Q))
    (hv : MeasureTheory.MemLp v p.q (MeasureTheory.volume.restrict Q))
    (hv₂ : MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict Q))
    (hvk : ∀ k, MeasureTheory.MemLp (vk k) p.q (MeasureTheory.volume.restrict Q))
    (hvk₂ : ∀ k, MeasureTheory.MemLp (vk k) 2 (MeasureTheory.volume.restrict Q))
    (hg : ∀ k, MeasureTheory.MemLp (gk k) p.q (MeasureTheory.volume.restrict Q))
    (B : ℝ) (hB : 0 ≤ B)
    (hgbound : ∀ k, ‖(hg k).toLp (gk k)‖ ≤ B)
    (hvlp : Filter.Tendsto
      (fun k => MeasureTheory.eLpNorm (fun z => vk k z-v z) p.q
        (MeasureTheory.volume.restrict Q)) Filter.atTop (nhds 0))
    (hvl₂ : Filter.Tendsto
      (fun k => MeasureTheory.eLpNorm (fun z => vk k z-v z) 2
        (MeasureTheory.volume.restrict Q)) Filter.atTop (nhds 0))
    (hweakLocal : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
      ∃ N : ℕ, ∀ k, N ≤ k → ∀ ψ : PParabolic.Analysis.smoothTestSubmodule U,
        tsupport ψ.val ⊆ K →
        MeasureTheory.Integrable (fun z => -vk k z *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z))
          (MeasureTheory.volume.restrict U) ∧
        MeasureTheory.Integrable (fun z => r z * ψ.val z)
          (MeasureTheory.volume.restrict U) ∧
        (∫ z in U, -vk k z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + gk k z) - PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val z)) =
        (∫ z in U, r z * ψ.val z)) :
    ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      MeasureTheory.AEStronglyMeasurable H (MeasureTheory.volume.restrict U) ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U v H ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        MeasureTheory.MemLp H p.q (MeasureTheory.volume.restrict K) ∧
        Filter.Tendsto (fun k => MeasureTheory.eLpNorm (fun z => gk k z-H z) p.q
          (MeasureTheory.volume.restrict K)) Filter.atTop (nhds 0)) ∧
      (∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ k l,
        MeasureTheory.MemLp
          (fun z => PParabolic.Equation.pFlux p (a z + gk k z)-PParabolic.Equation.pFlux p (a z + gk l z))
          p.dual.q (MeasureTheory.volume.restrict Q) ∧
        (MeasureTheory.eLpNorm
          (fun z => PParabolic.Equation.pFlux p (a z + gk k z)-PParabolic.Equation.pFlux p (a z + gk l z))
          p.dual.q (MeasureTheory.volume.restrict Q)).toReal ≤ C₀) ∧
      (∀ η : PParabolic.Analysis.smoothTestSubmodule U,
        Filter.Tendsto (fun kl : ℕ × ℕ => ∫ z,
          η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
            (vk kl.1 z-vk kl.2 z)^2 ∂(MeasureTheory.volume.restrict Q))
          (Filter.atTop ×ˢ Filter.atTop) (nhds 0) ∧
        Filter.Tendsto (fun kl : ℕ × ℕ => -2 * ∫ z,
          η.val z * (vk kl.1 z-vk kl.2 z) *
            inner ℝ (PParabolic.Equation.pFlux p (a z + gk kl.1 z)-PParabolic.Equation.pFlux p (a z + gk kl.2 z))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z)
          ∂(MeasureTheory.volume.restrict Q))
          (Filter.atTop ×ˢ Filter.atTop) (nhds 0) ∧
        Filter.Tendsto (fun kl : ℕ × ℕ =>
          (∫ z, η.val z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η.val z *
            (vk kl.1 z-vk kl.2 z)^2 ∂(MeasureTheory.volume.restrict Q)) -
          2 * ∫ z, η.val z * (vk kl.1 z-vk kl.2 z) *
            inner ℝ (PParabolic.Equation.pFlux p (a z + gk kl.1 z)-PParabolic.Equation.pFlux p (a z + gk kl.2 z))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η.val z)
            ∂(MeasureTheory.volume.restrict Q))
          (Filter.atTop ×ˢ Filter.atTop) (nhds 0)) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        (∀ k l, MeasureTheory.MemLp
          (fun z => ‖a z + gk k z‖ + ‖a z + gk l z‖) p.q
          (MeasureTheory.volume.restrict K)) ∧
        ∃ M : ℝ, ∀ k l,
          (MeasureTheory.eLpNorm
            (fun z => ‖a z + gk k z‖ + ‖a z + gk l z‖) p.q
            (MeasureTheory.volume.restrict K)).toReal ≤ M) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        Filter.Tendsto (fun k => MeasureTheory.eLpNorm
          (fun z => (PParabolic.Equation.pFlux p (a z + gk k z)-PParabolic.Equation.pFlux p (a z)) -
            (PParabolic.Equation.pFlux p (a z + H z)-PParabolic.Equation.pFlux p (a z))) p.dual.q
          (MeasureTheory.volume.restrict K)) Filter.atTop (nhds 0)) ∧
      (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ k l, N ≤ k → N ≤ l →
          MeasureTheory.eLpNorm (fun z => gk k z-gk l z) p.q
            (MeasureTheory.volume.restrict K) < ENNReal.ofReal ε) ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
        MeasureTheory.Integrable
          (fun z => -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
            inner ℝ (PParabolic.Equation.pFlux p (a z + H z)-PParabolic.Equation.pFlux p (a z))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))
          (MeasureTheory.volume.restrict (tsupport φ.val)) ∧
        MeasureTheory.Integrable (fun z => r z * φ.val z)
          (MeasureTheory.volume.restrict (tsupport φ.val)) ∧
        (∫ z in U, -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          inner ℝ (PParabolic.Equation.pFlux p (a z + H z)-PParabolic.Equation.pFlux p (a z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) =
        (∫ z in U, r z * φ.val z) := by
  have hresult := PParabolic.Regularity.Internal.Resolutivity.Argument.local_shifted_equation_limit_on_open
    hn p hU hUQ a r vk gk v henergy ha hv hv₂ hvk hvk₂ hg B hB hgbound hvlp hvl₂ hweakLocal
  rcases hresult with
    ⟨H, hHmeas, hHenergy, hgrad, hJbound, hcutoff, hweight, hflux, hequation⟩
  refine ⟨H, hHmeas, hHenergy, hgrad, hJbound, hcutoff, hweight, hflux, ?_, hequation⟩
  intro K hK hKU ε hε
  let μ := MeasureTheory.volume.restrict K
  have hμleQ : μ ≤ MeasureTheory.volume.restrict Q :=
    Measure.restrict_mono (hKU.trans hUQ) le_rfl
  have hHmem := (hgrad K hK hKU).1
  have hHstrong : MeasureTheory.AEStronglyMeasurable H μ := hHmem.1
  have hgstrong : ∀ k, MeasureTheory.AEStronglyMeasurable (gk k) μ := by
    intro k
    exact (henergy k).2.1.mono_measure hμleQ
  have hp : 1 ≤ p.q := le_of_lt (PParabolic.Exponent.q_one_lt p)
  have hsmall : 0 < ENNReal.ofReal (ε / 2) := by positivity
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      MeasureTheory.eLpNorm (fun z => gk k z-H z) p.q μ < ENNReal.ofReal (ε / 2) :=
    (hgrad K hK hKU).2.eventually (Iio_mem_nhds hsmall)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    calc
      ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) =
          ENNReal.ofReal (ε / 2 + ε / 2) :=
            (ENNReal.ofReal_add (by linarith) (by linarith)).symm
      _ = ENNReal.ofReal ε := by congr 1; ring
  refine ⟨N, ?_⟩
  intro k l hk hl
  have hleft : MeasureTheory.AEStronglyMeasurable (fun z => gk k z-H z) μ :=
    (hgstrong k).sub hHstrong
  have hright : MeasureTheory.AEStronglyMeasurable (fun z => H z-gk l z) μ :=
    hHstrong.sub (hgstrong l)
  have hflip : (fun z => H z-gk l z) = fun z => -(gk l z-H z) := by
    funext z
    abel
  have hbound : MeasureTheory.eLpNorm (fun z => gk k z-gk l z) p.q μ <
      ENNReal.ofReal ε := by
    calc
      MeasureTheory.eLpNorm (fun z => gk k z-gk l z) p.q μ ≤
          MeasureTheory.eLpNorm (fun z => gk k z-H z) p.q μ +
            MeasureTheory.eLpNorm (fun z => H z-gk l z) p.q μ := by
          have htriangle := MeasureTheory.eLpNorm_add_le hleft hright hp
          have hidentity : (fun z => gk k z-gk l z) =
              fun z => (gk k z-H z) + (H z-gk l z) := by
            funext z
            abel
          rw [hidentity]
          exact htriangle
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
          apply ENNReal.add_lt_add (hN k hk) ?_
          rw [hflip]
          change MeasureTheory.eLpNorm (-(fun z => gk l z-H z)) p.q μ < _
          rw [MeasureTheory.eLpNorm_neg]
          exact hN l hl
      _ = ENNReal.ofReal ε := hsum
  exact hbound

end Wiener.Resolutivity.Argument
end
