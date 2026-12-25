/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Continuity.Argument.FirstSetBound
import PParabolic.Regularity.Continuity.Argument.FirstUi
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity


@[expose] public section

namespace Wiener.Resolutivity

open MeasureTheory Filter
open scoped ENNReal Topology

private theorem rn76_memLp_limit_of_bounded_ae
    {n : ℕ} (p : PParabolic.Exponent) (Q : Set (PParabolic.Space n × ℝ))
    (fseq : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (f : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hseq : ∀ k, MemLp (fseq k) p.q (volume.restrict Q))
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ k,
      eLpNorm (fseq k) p.q (volume.restrict Q) ≤ ENNReal.ofReal B)
    (hlim : ∀ᵐ z ∂(volume.restrict Q),
      Tendsto (fun k => fseq k z) atTop (𝓝 (f z))) :
    MemLp f p.q (volume.restrict Q) := by
  obtain ⟨B, _hB, hBseq⟩ := hbound
  have hm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun k => (hseq k).aestronglyMeasurable) hlim
  apply (memLp_iff_eLpNorm_of_ne_zero p.q_ne_zero).2
  have hlimnorm := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm
    (p := p.q) (fun k => (hseq k).aestronglyMeasurable) f hm hlim
  have hlimbound : liminf (fun k => eLpNorm (fseq k) p.q
      (volume.restrict Q)) atTop ≤ ENNReal.ofReal B := by
    calc
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal B) atTop :=
        liminf_le_liminf (Eventually.of_forall hBseq)
      _ = ENNReal.ofReal B := liminf_const _
  exact lt_of_le_of_lt (hlimnorm.trans hlimbound) ENNReal.ofReal_lt_top

/-- The first successive flux-error limit in the source, for every fixed index.
The two sequence limits and their uniform `L^p` bounds are the source data;
membership of their pointwise limits in `L^p` is obtained by Fatou. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.source_flux_error_first_limit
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
    ∀ j,
      (∀ m, MemLp (fun z => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a (aj j) (ξm m) z)
        (ENNReal.ofReal p.conjugate) (volume.restrict Q)) ∧
      MemLp (fun z => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a (aj j) ξ z)
        (ENNReal.ofReal p.conjugate) (volume.restrict Q) ∧
      Tendsto
        (fun m => eLpNorm
          (fun z => PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a (aj j) (ξm m) z -
            PParabolic.Regularity.Internal.Resolutivity.firstFluxError p a (aj j) ξ z)
          (ENNReal.ofReal p.conjugate) (volume.restrict Q))
        atTop (𝓝 0) := by
  have ha : MemLp a p.q (volume.restrict Q) :=
    Wiener.Resolutivity.rn76_memLp_limit_of_bounded_ae p Q aj a haj hajBound hajae
  intro j
  rcases PParabolic.Regularity.Internal.Resolutivity.first_ui_source_exports p hn Q hQ a aj j ξm ξ ha haj hajBound hajae
      hξm hξmBound hξconv with
    ⟨_, _, _, _, _, hSeqMem, hLimitMem, _, hlimit⟩
  exact ⟨hSeqMem, hLimitMem, hlimit⟩

end Wiener.Resolutivity
