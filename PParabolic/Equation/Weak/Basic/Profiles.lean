/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn
namespace Wiener.LocalEnergy.Weak.HasLocalEnergy
end Wiener.LocalEnergy.Weak.HasLocalEnergy


/-! Raw local data produce genuine full Sobolev Bochner profiles by Fubini. -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal
namespace Wiener.LocalEnergy.Weak

/-- Projection to spatial sections retains the same full-measure time set. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {P : α × β → Prop} (h : ∀ᵐ y ∂μ.prod ν, P y) :
    ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, P (x,t) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)

/-- Raw product energy and spatial distributional gradients produce a full,
non-zero-trace Sobolev Bochner profile with both actual section identities. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G) :
    ∃ z : ℝ → PParabolic.Sobolev p hD,
      MemLp z p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => V (x,t)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D]
          (fun x => G (x,t)) := by
  classical
  let μ : Measure (PParabolic.Space n) := volume.restrict D
  let ν : Measure ℝ := volume.restrict (Ioo b T)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  obtain ⟨v, hv, hvs⟩ := PParabolic.Analysis.Internal.exists_lp_sections (μ := μ) (ν := ν) p V h.value_memLp
  obtain ⟨g, hg, hgs⟩ := PParabolic.Analysis.Internal.exists_lp_sections (μ := μ) (ν := ν) p G h.gradient_memLp
  let w : ℝ → PParabolic.FunctionSpaces.SobolevLpPair p D := fun t => WithLp.toLp p.q (v t, g t)
  have hw : MemLp w p.q ν := memLp_prodLp_iff.mpr ⟨hv, hg⟩
  have hgraph : ∀ᵐ t ∂ν, PParabolic.FunctionSpaces.Internal.IsSobolevPair p D (w t) := by
    filter_upwards [hvs, hgs, h.weakGradient] with t hvt hgt hwt
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hwt) hvt.symm)
    intro i
    filter_upwards [hgt] with x hx
    exact congrArg (fun a : PParabolic.HilbertVec n => a i) hx.symm
  let z : ℝ → PParabolic.Sobolev p hD := fun t =>
    if ht : PParabolic.FunctionSpaces.Internal.IsSobolevPair p D (w t) then ⟨w t, ht⟩ else 0
  have hzval : (fun t => (z t).val) =ᵐ[ν] w := by
    filter_upwards [hgraph] with t ht
    simp only [z, dif_pos ht]
  have hzsm : AEStronglyMeasurable z ν :=
    Topology.IsEmbedding.aestronglyMeasurable_comp_iff
      Topology.IsEmbedding.subtypeVal |>.mp (hw.aestronglyMeasurable.congr hzval.symm)
  have hz : MemLp z p.q ν := hw.congr_norm hzsm (hzval.symm.fun_comp norm)
  refine ⟨z, hz, ?_⟩
  filter_upwards [hvs, hgs, hzval] with t hvt hgt ht
  exact ⟨by rw [ht]; exact hvt, by rw [ht]; exact hgt⟩

/-- Local source membership supplies a full profile on every compactly contained
spatial region and interior time window. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy.exists_profile {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {b T : ℝ} {V : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b T V G)
    (U : Set (PParabolic.Space n)) (hU : IsOpen U) (hc : IsCompact (closure U))
    (hUD : closure U ⊆ D) (a c : ℝ) (hba : b < a) (hac : a < c) (hcT : c < T) :
    ∃ z : ℝ → PParabolic.Sobolev p hU,
      MemLp z p.q (volume.restrict (Ioo a c)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo a c),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict U] (fun x => V (x,t)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict U]
          (fun x => G (x,t)) :=
  (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := (h.localEnergy U hU hc hUD a c hba hac hcT)) hU
    (hc.isBounded.subset subset_closure))

end Wiener.LocalEnergy.Weak
