/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.MeasureToPoint.IterationEnergy
public import PParabolic.Regularity.Analysis.QuantitativeSobolev.ParabolicSource
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn

/-! Actual zero-trace slices for the cutoff truncations in the iteration. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace Wiener.LocalEnergy.Weak

/-- The source cutoff support upgrades raw cylinder energy to actual
zero-trace Sobolev slices, preserving both original representatives. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.zeroTrace_slices_of_cutoff_support {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} {f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b f G) (ζ : PParabolic.Space n × ℝ → ℝ)
    (hc : HasCompactSupport ζ)
    (hs : ∀ t ∈ Ioo a b, tsupport (fun x => ζ (x,t)) ⊆ D)
    (hf : ∀ x t, ζ (x,t) = 0 → f (x,t) = 0) :
    ∀ᵐ t ∂volume.restrict (Ioo a b), ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => f (x,t)) =ᵐ[volume.restrict D] v.toFun ∧
      (fun x => G (x,t)) =ᵐ[volume.restrict D]
        (fun x => PParabolic.HilbertVec.ofVec (v.grad x)) := by
  obtain ⟨z,_hz,hprofile⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) hD hb)
  have hcompact (t : ℝ) : IsCompact (tsupport (fun x => ζ (x,t))) := by
    have hK := hc.isCompact.image continuous_fst
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro x hx
    exact ⟨(x,t),subset_closure hx,rfl⟩
  filter_upwards [hprofile,ae_restrict_mem measurableSet_Ioo] with t ht htime
  obtain ⟨w,hwv,hwg⟩ := (PParabolic.FunctionSpaces.Internal.isSobolevPair_iff_exists_w1p p (z t).val).mp (z t).property
  have hval : (fun x => f (x,t)) =ᵐ[volume.restrict D] w.toFun := ht.1.symm.trans hwv
  have hgrad : (fun x => G (x,t)) =ᵐ[volume.restrict D]
      (fun x => PParabolic.HilbertVec.ofVec (w.grad x)) := ht.2.symm.trans hwg
  have hzero : ∀ᵐ x ∂volume.restrict D,
      x ∉ tsupport (fun x => ζ (x,t)) → w x = 0 := by
    filter_upwards [hval] with x hx hxK
    rw [← hx]
    exact hf x t (image_eq_zero_of_notMem_tsupport (f := fun x => ζ (x,t)) hxK)
  obtain ⟨v,hv⟩ := PParabolic.FunctionSpaces.Internal.CompactSobolev.exists_w10p_of_compact_ae_support p hD
    (hcompact t) (hs t htime) w hzero
  exact ⟨v,by simpa only [hv] using hval,by simpa only [hv] using hgrad⟩

end Wiener.LocalEnergy.Weak

namespace Wiener.LocalEnergy.Degenerate

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_truncation_zeroTrace_slices {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {s t μ M a : ℝ} {j : ℕ} (u ζ : PParabolic.Space n × ℝ → ℝ)
    (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s t
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardTruncation u ζ μ M a j p) H)
    (hc : HasCompactSupport ζ)
    (hs : ∀ τ ∈ Ioo s t, tsupport (fun x => ζ (x,τ)) ⊆ D) :
    ∀ᵐ τ ∂volume.restrict (Ioo s t), ∃ v : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardTruncation u ζ μ M a j p (x,τ)) =ᵐ[volume.restrict D] v.toFun ∧
      (fun x => H (x,τ)) =ᵐ[volume.restrict D] (fun x => PParabolic.HilbertVec.ofVec (v.grad x)) := by
  apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.zeroTrace_slices_of_cutoff_support (hE := hE) hD hb ζ hc hs)
  intro x τ hz
  dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPointBackwardTruncation]
  rw [hz]
  have hzpow : Real.rpow (0:ℝ) (max p.val 2/min p.val 2) = 0 :=
    Real.zero_rpow (lt_of_lt_of_le zero_lt_one (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.measureToPoint_power_ratio_ge_one p)).ne'
  rw [hzpow,zero_mul]

end Wiener.LocalEnergy.Degenerate
