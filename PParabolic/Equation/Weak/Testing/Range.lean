/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Weak.Testing.EnergyAverages
public import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.LpSpace.Indicator


/-! Range preservation on genuine interior forward windows. Zero extension is
only an Lp device: no positive lower bound is claimed near its artificial time
boundary. These lemmas justify using nonlinear extensions whose sign is known
only on the actual bounded state interval. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener.LocalEnergy.Weak.Testing

/-- Normalization of the literal forward average, for Banach-valued constants. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.movingTimeAverage_const {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {h : ℝ} (hh : 0 < h) (c : X) (t : ℝ) :
    PParabolic.Analysis.Internal.movingTimeAverage h (fun _ => c) t = c := by
  simp only [PParabolic.Analysis.Internal.movingTimeAverage, integral_const, measureReal_def, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hh.le,
    smul_smul, inv_mul_cancel₀ hh.ne', one_smul]

/-- Actual bounded linear observations commute with the Steklov integral. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_movingTimeAverage {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (p : PParabolic.Exponent) {f : ℝ → X} (hf : MemLp f p.q volume)
    (L : X →L[ℝ] Y) (h t : ℝ) :
    L (PParabolic.Analysis.Internal.movingTimeAverage h f t) = PParabolic.Analysis.Internal.movingTimeAverage h (fun r => L (f r)) t := by
  rw [PParabolic.Analysis.Internal.movingTimeAverage, L.map_smul,
    ← L.integral_comp_comm (PParabolic.Analysis.Internal.integrableOn_movingTimeAverage p hf h t)]
  rfl

/-- The order on real-valued Lp functions is compatible with real scalar multiplication. -/
theorem lp_isOrderedModule {α : Type*} [MeasurableSpace α]
    (q : ℝ≥0∞) (μ : Measure α) : IsOrderedModule ℝ (Lp ℝ q μ) where
  smul_le_smul_of_nonneg_left := by
    intro c hc u v huv
    apply (Lp.coeFn_le (c • u) (c • v)).mp
    filter_upwards [Lp.coeFn_smul c u, Lp.coeFn_smul c v,
      (Lp.coeFn_le u v).mpr huv] with x hux hvx hx
    rw [hux, hvx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hx hc
  smul_le_smul_of_nonneg_right := by
    intro u hu c d hcd
    apply (Lp.coeFn_le (c • u) (d • u)).mp
    filter_upwards [Lp.coeFn_smul c u, Lp.coeFn_smul d u,
      (Lp.coeFn_nonneg u).mpr hu] with x hcx hdx hx
    rw [hcx, hdx, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcd hx

/-- An actual spatial Lp profile preserves its AE scalar range on every forward
window strictly inside the time slab where that range is known. -/
private theorem movingTimeAverage_mem_Icc_on_slab
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (p : PParabolic.Exponent) {f : ℝ → Lp ℝ p.q μ} (hf : MemLp f p.q volume)
    {a b m M h t : ℝ} (hh : 0 < h) (hat : a < t) (hthb : t+h < b)
    (hrange : ∀ᵐ r ∂volume.restrict (Ioo a b),
      ∀ᵐ x ∂μ, m ≤ f r x ∧ f r x ≤ M) :
    ∀ᵐ x ∂μ, m ≤ PParabolic.Analysis.Internal.movingTimeAverage h f t x ∧ PParabolic.Analysis.Internal.movingTimeAverage h f t x ≤ M := by
  let : IsOrderedModule ℝ (Lp ℝ p.q μ) := lp_isOrderedModule p.q μ
  let c : Lp ℝ p.q μ := Lp.const p.q μ m
  let C : Lp ℝ p.q μ := Lp.const p.q μ M
  have hc : (c : α → ℝ) =ᵐ[μ] fun _ => m := Lp.coeFn_const p.q μ m
  have hC : (C : α → ℝ) =ᵐ[μ] fun _ => M := Lp.coeFn_const p.q μ M
  have hr := (ae_restrict_iff' measurableSet_Ioo).mp hrange
  have hrs := (measurePreserving_add_left volume t).quasiMeasurePreserving.ae hr
  have horder : ∀ᵐ s ∂volume.restrict (Ioc 0 h), c ≤ f (t+s) ∧ f (t+s) ≤ C := by
    filter_upwards [ae_restrict_of_ae hrs, ae_restrict_mem measurableSet_Ioc]
      with s hs hsw
    have hts : t+s ∈ Ioo a b :=
      ⟨hat.trans (lt_add_of_pos_right t hsw.1),
        (add_le_add (le_refl t) hsw.2).trans_lt hthb⟩
    have hsr := hs hts
    constructor
    · apply (Lp.coeFn_le c (f (t+s))).mp
      filter_upwards [hc, hsr] with x hx hxr
      exact hx ▸ hxr.1
    · apply (Lp.coeFn_le (f (t+s)) C).mp
      filter_upwards [hC, hsr] with x hx hxr
      exact hx ▸ hxr.2
  have hi := PParabolic.Analysis.Internal.integrableOn_movingTimeAverage p hf h t
  have hl : c ≤ PParabolic.Analysis.Internal.movingTimeAverage h f t := by
    have hi' := integral_mono_ae (integrable_const c) hi (horder.mono fun _ hx => hx.1)
    have hs := smul_le_smul_of_nonneg_left hi' (inv_nonneg.mpr hh.le)
    change PParabolic.Analysis.Internal.movingTimeAverage h (fun _ => c) t ≤ PParabolic.Analysis.Internal.movingTimeAverage h f t at hs
    rwa [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.movingTimeAverage_const hh] at hs
  have hu : PParabolic.Analysis.Internal.movingTimeAverage h f t ≤ C := by
    have hi' := integral_mono_ae hi (integrable_const C) (horder.mono fun _ hx => hx.2)
    have hs := smul_le_smul_of_nonneg_left hi' (inv_nonneg.mpr hh.le)
    change PParabolic.Analysis.Internal.movingTimeAverage h f t ≤ PParabolic.Analysis.Internal.movingTimeAverage h (fun _ => C) t at hs
    rwa [PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.movingTimeAverage_const hh] at hs
  filter_upwards [(Lp.coeFn_le c (PParabolic.Analysis.Internal.movingTimeAverage h f t)).mpr hl,
    (Lp.coeFn_le (PParabolic.Analysis.Internal.movingTimeAverage h f t) C).mpr hu, hc, hC] with x hx hy hcx hCx
  exact ⟨hcx ▸ hx, hCx ▸ hy⟩

/-- Scalar components of actual averaged Sobolev classes inherit the source
range, including positive lower endpoints, on interior windows. -/
private theorem sobolev_movingTimeAverage_mem_Icc_on_slab
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {ho : IsOpen D}
    (hb : Bornology.IsBounded D) {z : ℝ → PParabolic.Sobolev p ho}
    (hz : MemLp z p.q volume) {a b m M h t : ℝ}
    (hh : 0 < h) (hat : a < t) (hthb : t+h < b)
    (hrange : ∀ᵐ r ∂volume.restrict (Ioo a b),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, m ≤ (z r).val.fst x ∧ (z r).val.fst x ≤ M) :
    ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      m ≤ (PParabolic.Analysis.Internal.movingTimeAverage h z t).val.fst x ∧
      (PParabolic.Analysis.Internal.movingTimeAverage h z t).val.fst x ≤ M := by
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let L : PParabolic.Sobolev p ho →L[ℝ] Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    (WithLp.fstL p.q ℝ _ _).comp (PParabolic.FunctionSpaces.Internal.sobolevGraph p ho).subtypeL
  have hLz : MemLp (fun r => L (z r)) p.q volume := L.comp_memLp' hz
  have hr := movingTimeAverage_mem_Icc_on_slab p hLz hh hat hthb hrange
  have he := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.map_movingTimeAverage p hz L h t
  rw [← he] at hr
  exact hr

/-- The original raw bounded energy data produce one genuine Sobolev profile
whose actual Steklov averages have the same state range on every interior
window. Range preservation is a conclusion, not a regularized input. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.exists_energy_steklov_range
    {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {a b m M : ℝ}
    {V : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b V G)
    (hrange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b, m ≤ V y ∧ V y ≤ M) :
    ∃ z : ℝ → PParabolic.Sobolev p hD, MemLp z p.q volume ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => V (x,t)) ∧
        ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (fun x => G (x,t))) ∧
      ∀ (h t : ℝ), 0 < h → a < t → t+h < b →
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
          m ≤ (PParabolic.Analysis.Internal.movingTimeAverage h z t).val.fst x ∧
          (PParabolic.Analysis.Internal.movingTimeAverage h z t).val.fst x ≤ M := by
  obtain ⟨z, F, hz, hF, hsections, _⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.exists_zeroExtended_energy_flux_profiles hD hb h
  have hzrange : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, m ≤ (z t).val.fst x ∧ (z t).val.fst x ≤ M := by
    filter_upwards [hsections, PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hrange] with t ht hrt
    filter_upwards [ht.1, hrt] with x hx hrx
    rw [hx]
    exact hrx
  refine ⟨z, hz, hsections.mono (fun _ ht => ⟨ht.1, ht.2.1⟩), ?_⟩
  intro h t hh hat hthb
  exact Wiener.LocalEnergy.Weak.Testing.sobolev_movingTimeAverage_mem_Icc_on_slab hb hz hh hat hthb hzrange

end Wiener.LocalEnergy.Weak.Testing
