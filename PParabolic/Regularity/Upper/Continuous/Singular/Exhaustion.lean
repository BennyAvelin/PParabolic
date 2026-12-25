/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Regularity.Upper.Singular.Terminal
public import PParabolic.Equation.Scaling.Physical
import PParabolic.Regularity.Power.BallCaccioppoli
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Upper
end Wiener.LocalEnergy.Upper
namespace Wiener.LocalEnergy.Upper.Continuous
end Wiener.LocalEnergy.Upper.Continuous
namespace Wiener.LocalEnergy.Upper.Continuous.Singular
end Wiener.LocalEnergy.Upper.Continuous.Singular


/-! Essential initial-trace and compact-ball tools for continuous singular
smoothing. No height bound or temporal energy path is required. -/

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Wiener.LocalEnergy.Upper.Continuous.Singular
 theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.eventually_integrable_of_L1 {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} {l : Filter ι} {v : ι → X → ℝ} {v0 : X → ℝ}
    (hv : ∀ᶠ i in l, AEStronglyMeasurable (v i) μ)
    (hv0 : Integrable v0 μ)
    (ht : Tendsto (fun i => eLpNorm (fun x => v i x-v0 x) 1 μ) l (𝓝 0)) :
    ∀ᶠ i in l, Integrable (v i) μ := by
  have hfin : ∀ᶠ i in l, eLpNorm (fun x => v i x-v0 x) 1 μ < ⊤ :=
    (tendsto_order.1 ht).2 ⊤ ENNReal.zero_lt_top
  filter_upwards [hv,hfin] with i hi hfi
  have hd : MemLp (fun x => v i x-v0 x) 1 μ := (memLp_iff_eLpNorm_of_ne_zero one_ne_zero).2 hfi
  have hh := hd.add (memLp_one_iff_integrable.mpr hv0)
  have heq : (fun x => v i x-v0 x) + v0 = v i := by
    funext x
    exact sub_add_cancel _ _
  rw [heq] at hh
  exact memLp_one_iff_integrable.mp hh
 theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.initialTraceFilter_le_ae_restrict {a b : ℝ} :
    PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b ≤ ae (volume.restrict (Ioo a b)) := by
  intro S hS
  have hprop := (ae_restrict_iff' measurableSet_Ioo).mp hS
  have hmem0 : ∀ᶠ t : ℝ in 𝓝[Ioo a b] a, t ∈ Ioo a b := self_mem_nhdsWithin
  have hmem := hmem0.filter_mono (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin a b)
  filter_upwards [hprop.filter_mono (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae a b),hmem]
    with t ht hti
  exact ht hti
 theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.initial_trace_nonneg_and_mass {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} {u0 : PParabolic.Space n → ℝ}
    (hab : a < b) (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u g)
    (hn : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, 0 ≤ u y)
    (hi : Integrable u0 (PParabolic.FunctionSpaces.spatialMeasure D))
    (ht : Tendsto (fun t => eLpNorm (fun x => u (x,t)-u0 x) 1 (PParabolic.FunctionSpaces.spatialMeasure D))
      (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b) (𝓝 0)) :
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ u0 x) ∧
      (∀ᶠ t in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b, Integrable (fun x => u (x,t)) (PParabolic.FunctionSpaces.spatialMeasure D)) ∧
      Tendsto (fun t => ∫ x in D, u (x,t)) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b)
        (𝓝 (∫ x in D, u0 x)) := by
  let : NeBot (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b) := PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_neBot hab
  have hm := h.value_aestronglyMeasurable.prodMk_right.filter_mono
    (PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.initialTraceFilter_le_ae_restrict (a := a) (b := b))
  have hui := PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.eventually_integrable_of_L1 hm hi ht
  have hnn := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hn).filter_mono
    (PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.initialTraceFilter_le_ae_restrict (a := a) (b := b))
  have hreal := PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.tendsto_integral_abs_sub_of_eLpNorm hm hi.1 ht
  exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.nonneg_of_tendsto_L1 hi hui hnn hreal, hui,
    tendsto_integral_of_L1' u0 hui ht⟩

 theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.closure_ball_subset {n : ℕ} (x0 : PParabolic.Space n) {r R : ℝ} (hrR : r < R) :
    closure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r) ⊆ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R := by
  have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-x0)) := by
    simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_id.sub continuous_const)).norm
  have hsub : closure (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r) ⊆
      {x | PParabolic.spatialLength (x-x0) ≤ r} :=
    closure_minimal (fun x (hx : x ∈ PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r) =>
      (show PParabolic.spatialLength (x-x0) < r from hx).le) (isClosed_Iic.preimage hc)
  intro x hx
  exact (hsub hx).trans_lt hrR
 theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.radius_factor {p R T gamma : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hgamma : 0 < gamma) (q : ℝ) :
    (T / (gamma * R) ^ p) ^ q =
      ((gamma ^ p)⁻¹) ^ q * (T / R ^ p) ^ q := by
  rw [Real.mul_rpow hgamma.le hR.le]
  have heq : T / (gamma ^ p * R ^ p) = (gamma ^ p)⁻¹ * (T / R ^ p) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [heq, Real.mul_rpow (inv_nonneg.mpr (Real.rpow_nonneg hgamma.le _))
    (div_nonneg hT.le (Real.rpow_nonneg hR.le _))]

 theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Upper.Continuous.Singular.le_of_smoothing_limit {a b r C z A B q k : ℝ} {mass : ℝ → ℝ}
    (hab : a < b) (hq : 0 ≤ q) (hk : 0 ≤ k) (hm : Tendsto mass (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b) (𝓝 A))
    (he : ∀ᶠ s in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b,
      z ≤ C*((b-s)^B*(mass s)^q+((b-s)/r)^k)) :
    z ≤ C*((b-a)^B*A^q+((b-a)/r)^k) := by
  let : NeBot (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b) := PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_neBot hab
  have hid : Tendsto (fun s : ℝ => s) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b) (𝓝 a) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin a b).trans nhdsWithin_le_nhds
  have htime : Tendsto (fun s : ℝ => b-s) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter a b) (𝓝 (b-a)) :=
    tendsto_const_nhds.sub hid
  have hp := htime.rpow_const (Or.inl (sub_pos.mpr hab).ne') (p := B)
  have hm' := hm.rpow_const (Or.inr hq)
  have hr := (htime.div_const r).rpow_const (Or.inr hk)
  exact ge_of_tendsto (tendsto_const_nhds.mul ((hp.mul hm').add hr)) he

end Wiener.LocalEnergy.Upper.Continuous.Singular
