/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Profiles
public import PParabolic.Equation.Weak.Testing.Steklov
public import PParabolic.Equation.Operator.Euler.FluxPairing
public import PParabolic.Analysis.ConjugateExponent
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Testing
end Wiener.LocalEnergy.Weak.Testing


/-! Literal local energy produces global zero-extended Sobolev and flux profiles.
The flux regularization is the average of A(gradient), with its conjugate-Lp
convergence. It is never replaced by A(average gradient). The resulting profiles
require neither a time derivative nor a continuous original time path. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.Testing

variable {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b T : ℝ}
  {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}

/-- Genuine raw energy data produce spatial Sobolev sections and sections of
its physical nonlinear flux. Both are extended by zero outside the time slab. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.exists_zeroExtended_energy_flux_profiles (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G) :
    ∃ (z : ℝ → PParabolic.Sobolev p hD)
      (F : ℝ → Lp (PParabolic.HilbertVec n) p.dual.q (volume.restrict D)),
      MemLp z p.q volume ∧ MemLp F p.dual.q volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => V (x,t)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
          (fun x => G (x,t)) ∧
        (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
          (fun x => PParabolic.Equation.pFlux p (G (x,t)))) ∧
      (∀ t ∉ Ioo b T, z t = 0 ∧ F t = 0) := by
  classical
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioo b T)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨z₀, hz₀, hzs⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := h) hD hb)
  have hflux : MemLp (fun y => PParabolic.Equation.pFlux p (G y)) p.dual.q (μ.prod ν) :=
    PParabolic.Equation.Internal.memLp_pFlux p h.gradient_memLp
  obtain ⟨F₀, hF₀, hFs⟩ := PParabolic.Analysis.Internal.exists_lp_sections (μ := μ) (ν := ν) p.dual
    (fun y => PParabolic.Equation.pFlux p (G y)) hflux
  let z := (Ioo b T).indicator z₀
  let F := (Ioo b T).indicator F₀
  have hz : MemLp z p.q volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hz₀
  have hF : MemLp F p.dual.q volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hF₀
  refine ⟨z, F, hz, hF, ?_, ?_⟩
  · filter_upwards [hzs, hFs, ae_restrict_mem measurableSet_Ioo] with t hzt hFt ht
    dsimp only [z, F]
    rw [indicator_of_mem ht, indicator_of_mem ht]
    exact ⟨hzt.1, hzt.2, hFt⟩
  · intro t ht
    exact ⟨indicator_of_notMem ht _, indicator_of_notMem ht _⟩

/-- Original raw energy data internally produce forward averages with strong
Sobolev and conjugate-flux convergence, and simultaneous terminal Lebesgue limits.
In particular this theorem applies to weak subsolutions with time jumps. -/
private theorem exists_steklov_energy_flux_profiles {ι : Type*} {l : Filter ι}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G)
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hst : Tendsto s l (𝓝 0)) :
    ∃ (z : ℝ → PParabolic.Sobolev p hD)
      (F : ℝ → Lp (PParabolic.HilbertVec n) p.dual.q (volume.restrict D)),
      MemLp z p.q volume ∧ MemLp F p.dual.q volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => V (x,t)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
          (fun x => G (x,t)) ∧
        (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
          (fun x => PParabolic.Equation.pFlux p (G (x,t)))) ∧
      Tendsto (fun i => eLpNorm
        (fun t => PParabolic.Analysis.Internal.movingTimeAverage (s i) z t - z t) p.q volume) l (𝓝 0) ∧
      Tendsto (fun i => eLpNorm
        (fun t => PParabolic.Analysis.Internal.movingTimeAverage (s i) F t - F t) p.dual.q volume) l (𝓝 0) ∧
      (∀ᵐ t ∂volume, Tendsto (fun r => PParabolic.Analysis.Internal.movingTimeAverage r z t)
          (𝓝[>] (0 : ℝ)) (𝓝 (z t)) ∧
        Tendsto (fun r => PParabolic.Analysis.Internal.movingTimeAverage r F t)
          (𝓝[>] (0 : ℝ)) (𝓝 (F t))) := by
  obtain ⟨z, F, hz, hF, hsections, _⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.exists_zeroExtended_energy_flux_profiles hD hb h
  refine ⟨z, F, hz, hF, hsections,
    PParabolic.Analysis.Internal.tendsto_eLpNorm_movingTimeAverage_sub p hz hs hst,
    PParabolic.Analysis.Internal.tendsto_eLpNorm_movingTimeAverage_sub p.dual hF hs hst, ?_⟩
  exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_tendsto_movingTimeAverage_of_memLp p hz).and
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ae_tendsto_movingTimeAverage_of_memLp p.dual hF)

/-- The same average convergence is produced directly from the literal local
source data on any compactly contained spatial region and interior time slab. -/
private theorem exists_local_steklov_energy_flux_profiles {ι : Type*} {l : Filter ι}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T V G)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hc : IsCompact (closure U))
    (hUD : closure U ⊆ D) (a c : ℝ) (hba : b < a) (hac : a < c) (hcT : c < T)
    {s : ι → ℝ} (hs : ∀ i, 0 < s i) (hst : Tendsto s l (𝓝 0)) :
    ∃ (z : ℝ → PParabolic.Sobolev p hU)
      (F : ℝ → Lp (PParabolic.HilbertVec n) p.dual.q (volume.restrict U)),
      MemLp z p.q volume ∧ MemLp F p.dual.q volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo a c),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict U] (fun x => V (x,t)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict U]
          (fun x => G (x,t)) ∧
        (F t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict U]
          (fun x => PParabolic.Equation.pFlux p (G (x,t)))) ∧
      Tendsto (fun i => eLpNorm
        (fun t => PParabolic.Analysis.Internal.movingTimeAverage (s i) z t - z t) p.q volume) l (𝓝 0) ∧
      Tendsto (fun i => eLpNorm
        (fun t => PParabolic.Analysis.Internal.movingTimeAverage (s i) F t - F t) p.dual.q volume) l (𝓝 0) ∧
      (∀ᵐ t ∂volume, Tendsto (fun r => PParabolic.Analysis.Internal.movingTimeAverage r z t)
          (𝓝[>] (0 : ℝ)) (𝓝 (z t)) ∧
        Tendsto (fun r => PParabolic.Analysis.Internal.movingTimeAverage r F t)
          (𝓝[>] (0 : ℝ)) (𝓝 (F t))) :=
  exists_steklov_energy_flux_profiles hU (hc.isBounded.subset subset_closure)
    (h.localEnergy U hU hc hUD a c hba hac hcT) hs hst

end Wiener.LocalEnergy.Weak.Testing
