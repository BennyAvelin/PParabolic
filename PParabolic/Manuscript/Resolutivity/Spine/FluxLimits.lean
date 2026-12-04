/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.Argument.FirstSetBound
import PParabolic.Regularity.Continuity.Argument.FluxErrorInApproximateFlux
import PParabolic.Regularity.Continuity.Argument.FluxErrorInLiftGradient

@[expose] public section

namespace Wiener.Resolutivity

open MeasureTheory Filter
open scoped ENNReal Topology

/-- The two successive flux-error limits from `lem:r-two-limits`, in the
specified order of limits, with every term in `L^{p'}`.
The `firstFluxError` value is exactly
`A(a_j + η) - A(a_j) - A(a + η) + A(a)` on the source cylinder. -/
theorem successive_flux_error_limits
    {n : ℕ} (p : PParabolic.Exponent) (hn : 1 ≤ n)
    (Q : Set (PParabolic.Space n × ℝ)) (hQ : MeasurableSet Q)
    [IsFiniteMeasure (volume.restrict Q)]
    (a : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (aj : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ξm : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (ξ : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (haj : ∀ j, MemLp (aj j) p.q (volume.restrict Q))
    (hajBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      eLpNorm (aj j) p.q (volume.restrict Q) ≤ ENNReal.ofReal B)
    (hajae : ∀ᵐ z ∂(volume.restrict Q),
      Tendsto (fun j => aj j z) atTop (𝓝 (a z)))
    (hξm : ∀ m, MemLp (ξm m) p.q (volume.restrict Q))
    (hξmBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ m,
      eLpNorm (ξm m) p.q (volume.restrict Q) ≤ ENNReal.ofReal B)
    (hξconv : ∀ᵐ z ∂(volume.restrict Q),
      Tendsto (fun m => ξm m z) atTop (𝓝 (ξ z))) :
    (∀ j,
      (∀ m, MemLp
        (fun z => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a (aj j) (ξm m) z)
        (ENNReal.ofReal p.conjugate) (volume.restrict Q)) ∧
      MemLp (fun z => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a (aj j) ξ z)
        (ENNReal.ofReal p.conjugate) (volume.restrict Q) ∧
      Tendsto
        (fun m => eLpNorm
          (fun z => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a (aj j) (ξm m) z -
            PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a (aj j) ξ z)
          (ENNReal.ofReal p.conjugate) (volume.restrict Q))
        atTop (𝓝 0)) ∧
    ((∀ j, MemLp (fun z => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a (aj j) ξ z)
        (ENNReal.ofReal p.conjugate) (volume.restrict Q)) ∧
      Tendsto
        (fun j => eLpNorm
          (fun z => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a (aj j) ξ z)
          (ENNReal.ofReal p.conjugate) (volume.restrict Q))
        atTop (𝓝 0)) := by
  have hfirst := PParabolic.Regularity.Internal.Resolutivity.source_flux_error_first_limit p hn Q hQ a aj ξm ξ
    haj hajBound hajae hξm hξmBound hξconv
  have hsecond := PParabolic.Regularity.Internal.Resolutivity.source_flux_error_second_limit p hn Q hQ a aj ξm ξ
    haj hajBound hajae hξm hξmBound hξconv
  refine ⟨hfirst, ?_⟩
  constructor
  · simpa [PParabolic.Regularity.Internal.Resolutivity.firstFluxError, PParabolic.Regularity.Internal.Resolutivity.secondFluxError] using hsecond.1
  · simpa [PParabolic.Regularity.Internal.Resolutivity.firstFluxError, PParabolic.Regularity.Internal.Resolutivity.secondFluxError] using hsecond.2

end Wiener.Resolutivity
