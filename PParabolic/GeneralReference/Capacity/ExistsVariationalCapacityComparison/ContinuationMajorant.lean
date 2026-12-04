/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.GelfandTriple.DirichletTimeReflection
public import PParabolic.FunctionSpaces.ParabolicSobolev.SmoothProfileDensity
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
public import PParabolic.FunctionSpaces.TimeDependent.RayCutoff
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ReferenceDomain

import PParabolic.Analysis.SmoothApproximation.BoxKernelMass
import PParabolic.Capacity.Capacity.SmoothTestDuality
import PParabolic.GeneralReference.Capacity.ExistsVariationalCapacityComparison.ContinuationSelection
import PParabolic.FunctionSpaces.GelfandTriple.DirichletBottomReflection
import PParabolic.FunctionSpaces.GelfandTriple.DirichletBottomSmoothing
import PParabolic.FunctionSpaces.GelfandTriple.SmoothRayCost
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives

/-! Continuation majorant assembly for the variational capacity comparison. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.Internal.TierC.ExistsVariationalCapacityComparison

set_option linter.style.haveILetI false

private theorem cutoff_assembly_psm_box_pos
    {n : ℕ} (D : Set (PParabolic.Space n))
    (lo hi : PParabolic.Space n) (hbox : ∀ i, lo i < hi i)
    (hsub : Set.Icc lo hi ⊆ D) :
    0 < PParabolic.FunctionSpaces.spatialMeasure D (Set.Icc lo hi) := by
  change 0 < (volume.restrict D) (Set.Icc lo hi)
  rw [Measure.restrict_apply measurableSet_Icc]
  have hinter : Set.Icc lo hi ∩ D = Set.Icc lo hi :=
    Set.inter_eq_left.mpr hsub
  rw [hinter, Real.volume_Icc_pi]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact (ENNReal.ofReal_ne_zero_iff).2 (sub_pos.mpr (hbox i))

private theorem cutoff_assembly_psm_input_energy_pos
    {n m : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (lo hi : Fin m → PParabolic.Space n) (s t : Fin m → ℝ)
    (hbox : ∀ i k, lo i k < hi i k) (htime : ∀ i, s i < t i)
    (K : Set (PParabolic.Space n × ℝ))
    (hK : K = ⋃ i : Fin m,
      Set.Icc (lo i) (hi i) ×ˢ Set.Icc (s i) (t i))
    (hKsub : K ⊆ D.carrier ×ˢ Set.Ioi b)
    (v : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (hmajor : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.rayVolume b,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x,τ)) ≤
          ((v τ).scalarLp : PParabolic.Space n → ℝ) x)
    (hm : 0 < m) :
    0 < ‖hv.toLp v‖ ^ p.val := by
  classical
  letI : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  let i : Fin m := ⟨0, hm⟩
  let B : Set (PParabolic.Space n) := Set.Icc (lo i) (hi i)
  let J : Set ℝ := Set.Icc (s i) (t i)
  have hlo : lo i ∈ B := ⟨le_rfl, fun k => (hbox i k).le⟩
  have hsl : s i ∈ J := ⟨le_rfl, (htime i).le⟩
  have hKmem (x : PParabolic.Space n) (hx : x ∈ B)
      (τ : ℝ) (hτ : τ ∈ J) : (x,τ) ∈ K := by
    rw [hK]
    exact Set.mem_iUnion.mpr ⟨i, ⟨hx,hτ⟩⟩
  have hJsub : J ⊆ Set.Ioi b := by
    intro τ hτ
    exact (hKsub (hKmem (lo i) hlo τ hτ)).2
  have hBsub : B ⊆ D.carrier := by
    intro x hx
    exact (hKsub (hKmem x hx (s i) hsl)).1
  have hBpos : 0 < PParabolic.FunctionSpaces.spatialMeasure D.carrier B := by
    exact cutoff_assembly_psm_box_pos D.carrier (lo i) (hi i) (hbox i) hBsub
  have hJmeas : MeasurableSet J := measurableSet_Icc
  have hJpos : 0 < PParabolic.FunctionSpaces.Evolution.rayVolume b J := by
    change 0 < (volume.restrict (Set.Ioi b)) J
    rw [Measure.restrict_apply hJmeas]
    have hinter : J ∩ Set.Ioi b = J := Set.inter_eq_left.mpr hJsub
    rw [hinter, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (htime i))
  have hnotzero : hv.toLp v ≠ 0 := by
    intro hvzero
    have hvzeroFun : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.rayVolume b, v τ = 0 := by
      have hclass : (hv.toLp v : Lp _ _ _) = 0 := hvzero
      have hcoe : v =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b] (hv.toLp v : ℝ → _) :=
        hv.coeFn_toLp.symm
      have hclassFun : (hv.toLp v : ℝ → _) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b] 0 := by
        rw [hclass]
        exact Lp.coeFn_zero _ p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)
      filter_upwards [hcoe,hclassFun] with τ hτ hτzero
      exact hτ.trans hτzero
    have hgood_time : ∀ᵐ τ ∂(PParabolic.FunctionSpaces.Evolution.rayVolume b).restrict J,
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
          (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x,τ)) ≤
            ((v τ).scalarLp : PParabolic.Space n → ℝ) x) ∧ v τ = 0 := by
      filter_upwards
        [Filter.Eventually.filter_mono
          (ae_mono Measure.restrict_le_self) hmajor,
         Filter.Eventually.filter_mono
          (ae_mono Measure.restrict_le_self) hvzeroFun] with τ hτ hz
      exact ⟨hτ,hz⟩
    obtain ⟨τ,hτJ,hτgood⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae (ne_of_gt hJpos) hgood_time
    have hscalarzero : (v τ).scalarLp = 0 := congrArg
      PParabolic.FunctionSpaces.DirichletSpace.scalarLp hτgood.2
    have hscalar_ae : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier,
        ((v τ).scalarLp : PParabolic.Space n → ℝ) x = 0 := by
      rw [hscalarzero]
      exact Lp.coeFn_zero _ p.q _
    have hgood_space : ∀ᵐ x ∂(PParabolic.FunctionSpaces.spatialMeasure D.carrier).restrict B,
        ((Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x,τ)) ≤
          ((v τ).scalarLp : PParabolic.Space n → ℝ) x) ∧
        ((v τ).scalarLp : PParabolic.Space n → ℝ) x = 0 := by
      filter_upwards
        [Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) hτgood.1,
         Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) hscalar_ae]
        with x hx hz
      exact ⟨hx,hz⟩
    obtain ⟨x,hxB,hxgood⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae (ne_of_gt hBpos) hgood_space
    have hxK : (x,τ) ∈ K := hKmem x hxB τ hτJ
    have hInd : Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ))
        (x,τ) = 1 := by simp [hxK]
    have hfalse : (1 : ℝ) ≤ 0 := by
      simpa [hInd,hxgood.2] using hxgood.1
    norm_num at hfalse
  have hnorm : 0 < ‖hv.toLp v‖ := norm_pos_iff.mpr hnotzero
  exact Real.rpow_pos_of_pos hnorm _

private theorem cutoff_assembly_psm_on_upper_ray
    {E : Type*} [NormedAddCommGroup E]
    (a b : ℝ) (hab : a ≤ b) (q : ℝ≥0∞) (u : ℕ → ℝ → E)
    (h : Tendsto (fun k => eLpNorm (u k) q (volume.restrict (Set.Ioi a)))
      atTop (𝓝 0)) :
    Tendsto (fun k => eLpNorm (u k) q (volume.restrict (Set.Ioi b)))
      atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun k => eLpNorm_mono_measure (u k)
      (Measure.restrict_mono (Ioi_subset_Ioi hab) le_rfl))

private theorem cutoff_assembly_psm_norm_toLp_sub
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {f g : α → E} (hf : MemLp f q μ) (hg : MemLp g q μ) :
    (eLpNorm (fun x => f x - g x) q μ).toReal =
      ‖hf.toLp f - hg.toLp g‖ := by
  rw [← Lp.norm_toLp (fun x => f x - g x) (hf.sub hg)]
  rw [← MemLp.toLp_sub hf hg]
  rfl

private theorem cutoff_assembly_psm_toReal_lt
    {a : ℝ≥0∞} {η : ℝ} (ha : a < ENNReal.ofReal η) (hη : 0 ≤ η) :
    a.toReal < η := by
  have hlt : a.toReal < (ENNReal.ofReal η).toReal :=
    (ENNReal.toReal_lt_toReal
      (ne_of_lt (lt_trans ha ENNReal.ofReal_lt_top)) ENNReal.ofReal_ne_top).2 ha
  simpa [ENNReal.toReal_ofReal hη] using hlt

private theorem cutoff_assembly_psm_scaled_cost
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (c U H E : ℝ) (hc : 1 ≤ c) (hU : 0 ≤ U) (hH : 0 ≤ H)
    (hcost : U ^ p.val + H ^ p.dual.val ≤ 2 * E) :
    (c * U) ^ p.val + (c * H) ^ p.dual.val ≤ 2 * c ^ p.val * E := by
  have hdual : p.dual.val ≤ p.val := by
    change p.val / (p.val - 1) ≤ p.val
    apply (div_le_iff₀ (by linarith : 0 < p.val - 1)).2
    nlinarith [mul_nonneg p.pos.le (sub_nonneg.mpr hp.le)]
  have hc0 : 0 ≤ c := by linarith
  rw [Real.mul_rpow hc0 hU, Real.mul_rpow hc0 hH]
  calc
    _ ≤ c ^ p.val * U ^ p.val + c ^ p.val * H ^ p.dual.val :=
      add_le_add_right (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hc hdual)
        (Real.rpow_nonneg hH _)) _
    _ = c ^ p.val * (U ^ p.val + H ^ p.dual.val) := by ring
    _ ≤ c ^ p.val * (2 * E) :=
      mul_le_mul_of_nonneg_left hcost (Real.rpow_nonneg hc0 _)
    _ = _ := by ring

private theorem cutoff_assembly_psm_norm_four_add_le
    {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  calc
    ‖a + b + c + d‖ = ‖((a + b) + c) + d‖ := rfl
    _ ≤ ‖(a + b) + c‖ + ‖d‖ := norm_add_le _ _
    _ ≤ (‖a + b‖ + ‖c‖) + ‖d‖ := by
      exact add_le_add_left (norm_add_le (a + b) c) ‖d‖
    _ ≤ ((‖a‖ + ‖b‖) + ‖c‖) + ‖d‖ := by
      exact add_le_add_left
        (add_le_add_left (norm_add_le a b) ‖c‖) ‖d‖
    _ = _ := by ring

private theorem cutoff_assembly_psm_norm_three_add_le
    {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  calc
    ‖a + b + c‖ ≤ ‖a + b‖ + ‖c‖ := norm_add_le _ _
    _ ≤ (‖a‖ + ‖b‖) + ‖c‖ :=
      add_le_add_left (norm_add_le a b) ‖c‖

private theorem cutoff_assembly_derivative_strip_bound
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (v : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R, 0 < R →
      eLpNorm
        (fun t => deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) t •
          PParabolic.FunctionSpaces.DirichletSpace.valueToDual
            ((PParabolic.isEnergyExponent_iff n p).2
              (PParabolic.old_energy_exponent_bridge hn hp2)) (v t))
        p.dual.q (volume.restrict (Set.Ioi b)) ≤
      ENNReal.ofReal (C * ‖PParabolic.FunctionSpaces.DirichletSpace.valueToDual
        (hn := hn) (p := p) (D := D.carrier) (ho := D.geometry.1)
        (hb := D.geometry.2.2.1)
        ((PParabolic.isEnergyExponent_iff n p).2
          (PParabolic.old_energy_exponent_bridge hn hp2))‖ * R ^ (-(2 / p.val))) *
        eLpNorm v p.q (volume.restrict (Set.Ioo (b + R) (b + 2 * R))) := by
  let j := PParabolic.FunctionSpaces.DirichletSpace.valueToDual
    (hn := hn) (p := p) (D := D.carrier) (ho := D.geometry.1)
    (hb := D.geometry.2.2.1)
    ((PParabolic.isEnergyExponent_iff n p).2
      (PParabolic.old_energy_exponent_bridge hn hp2))
  have hvRay : MemLp v p.q (volume.restrict (Set.Ioi b)) := by
    simpa [PParabolic.FunctionSpaces.Evolution.rayVolume] using hv
  obtain ⟨C, hC, hη'⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_uniform_deriv_rayCutoff_bound b
  refine ⟨C, hC, ?_⟩
  intro R hR
  exact PParabolic.FunctionSpaces.Internal.Evolution.eLpNorm_deriv_rayCutoff_smul_le_on_ray
    p hp2 j v b R C hR hC (hη' R hR) hvRay

private theorem cutoff_assembly_eLpNorm_add_tendsto
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (f g : ℝ → α → E)
    (hf : Tendsto (fun R => eLpNorm (f R) q μ) atTop (𝓝 0))
    (hg : Tendsto (fun R => eLpNorm (g R) q μ) atTop (𝓝 0))
    (hfm : ∀ R, 0 < R → MemLp (f R) q μ)
    (hgm : ∀ R, 0 < R → MemLp (g R) q μ) :
    Tendsto (fun R => eLpNorm (fun x => f R x + g R x) q μ) atTop (𝓝 0) := by
  have hsum : Tendsto
      (fun R => eLpNorm (f R) q μ + eLpNorm (g R) q μ) atTop (𝓝 0) := by
    simpa using hf.add hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · exact Eventually.of_forall fun _ => bot_le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    change eLpNorm ((fun x => f R x) + g R) q μ ≤ _
    exact eLpNorm_add_le (hfm R hR).aestronglyMeasurable
      (hgm R hR).aestronglyMeasurable Fact.out

private theorem cutoff_assembly_lp_family_tendsto
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (target : α → E) (htarget : MemLp target q μ)
    (family : ℝ → Lp E q μ) (profile : ℝ → α → E)
    (hcoe : ∀ R, 0 < R → (family R : α → E) =ᵐ[μ] profile R)
    (herror : Tendsto (fun R => eLpNorm (fun x => profile R x - target x) q μ)
      atTop (𝓝 0)) :
    Tendsto family atTop (𝓝 (htarget.toLp target)) := by
  have herrorReal : Tendsto
      (fun R => (eLpNorm (fun x => profile R x - target x) q μ).toReal)
      atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp herror
  have hdist : Tendsto (fun R => dist (family R) (htarget.toLp target))
      atTop (𝓝 0) := by
    refine herrorReal.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Lp.dist_def]
    congr 1
    apply eLpNorm_congr_ae
    filter_upwards [hcoe R hR, htarget.coeFn_toLp] with x hfamily htargetcoe
    change profile R x - target x =
      ((family R : α → E) x - (htarget.toLp target : α → E) x)
    rw [← hfamily, ← htargetcoe]
  rw [tendsto_iff_dist_tendsto_zero]
  exact hdist

/-- Source

One package records the exact ray density, the fixed cutoff and zero-gluing
profiles, and the selected positive convolution together with the spatial
profiles used by the final smooth witness. -/
structure ContinuationMajorantWitness
    {n m : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (K : Set (PParabolic.Space n × ℝ))
    (v : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)))
    (w : PParabolic.Space n × ℝ → ℝ)
    (A : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b))) where
  /-- The unique ray density represents the original functional with its norm. -/
  density : Lp (StrongDual ℝ
    (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)
  density_pairing : PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) density = L
  density_norm : ‖density‖ = ‖L‖
  /-- The one radius selected for compact agreement, cutoff errors and gluing. -/
  radius : ℝ
  radius_pos : 0 < radius
  plateau_radius : ℝ
  plateau_radius_pos : 0 < plateau_radius
  radius_after_plateau : plateau_radius ≤ radius
  /-- Tolerance used for the simultaneous cutoff and smoothing selection. -/
  tolerance : ℝ
  tolerance_pos : 0 < tolerance
  value_family : ℝ → Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
    D.geometry.1 D.geometry.2.2.1) p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)
  dual_family : ℝ → Lp (StrongDual ℝ
    (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)
  value_formula : ∀ R, 0 < R →
    (value_family R : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b]
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • v t)
  dual_formula : ∀ R, 0 < R →
    (dual_family R : ℝ → StrongDual ℝ
      (PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1)) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b]
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • density t +
        deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) t •
          PParabolic.FunctionSpaces.DirichletSpace.valueToDual
            ((PParabolic.isEnergyExponent_iff n p).2
              (PParabolic.old_energy_exponent_bridge hn hp2)) (v t)) ∧
    MemLp (fun t => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • v t)
      p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ∧
    MemLp (fun t => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • density t)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ∧
    MemLp (fun t => deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) t •
      PParabolic.FunctionSpaces.DirichletSpace.valueToDual
        ((PParabolic.isEnergyExponent_iff n p).2
          (PParabolic.old_energy_exponent_bridge hn hp2)) (v t))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ∧
    (∀ (x : PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1) (φ : ℝ → ℝ)
      (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (_hc : HasCompactSupport φ),
      tsupport φ ⊆ Set.Ioi b →
      (∫ t, (PParabolic.FunctionSpaces.DirichletSpace.valueToDual
        ((PParabolic.isEnergyExponent_iff n p).2
          (PParabolic.old_energy_exponent_bridge hn hp2)) (value_family R t)) x * deriv φ t
        ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
        -(∫ t, (dual_family R t) x * φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b))
  value_family_limit : Tendsto value_family atTop (𝓝 (hv.toLp v))
  dual_family_limit : Tendsto dual_family atTop (𝓝 density)
  compact_agreement : ∀ R, plateau_radius ≤ R → ∀ z ∈ K,
    PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R z.2 = 1
  selected_value_cutoff_error :
    eLpNorm (fun t => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b radius t • v t - v t)
      p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) < ENNReal.ofReal tolerance
  selected_dual_cutoff_error :
    eLpNorm (fun t => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b radius t • density t -
      density t) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) < ENNReal.ofReal (tolerance / 2)
  selected_derivative_cutoff_error :
    eLpNorm (fun t => deriv
      (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b radius) t •
        PParabolic.FunctionSpaces.DirichletSpace.valueToDual
          ((PParabolic.isEnergyExponent_iff n p).2
            (PParabolic.old_energy_exponent_bridge hn hp2)) (v t))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) < ENNReal.ofReal (tolerance / 2)
  value_ray_limit : Tendsto
    (fun R => eLpNorm
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • v t - v t)
      p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) atTop (𝓝 0)
  dual_value_ray_limit : Tendsto
    (fun R => eLpNorm
      (fun t => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • density t - density t)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) atTop (𝓝 0)
  exact_dual_ray_limit : Tendsto
    (fun R => eLpNorm
      (fun t =>
        (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • density t - density t) +
        deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) t •
          PParabolic.FunctionSpaces.DirichletSpace.valueToDual
            ((PParabolic.isEnergyExponent_iff n p).2
              (PParabolic.old_energy_exponent_bridge hn hp2)) (v t))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) atTop (𝓝 0)
  derivative_strip_limit : Tendsto
    (fun R => eLpNorm
      (fun t => deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) t •
        PParabolic.FunctionSpaces.DirichletSpace.valueToDual
          ((PParabolic.isEnergyExponent_iff n p).2
            (PParabolic.old_energy_exponent_bridge hn hp2)) (v t))
      p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) atTop (𝓝 0)
  derivative_strip_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ R, 0 < R →
    eLpNorm
      (fun t => deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) t •
        PParabolic.FunctionSpaces.DirichletSpace.valueToDual
          ((PParabolic.isEnergyExponent_iff n p).2
            (PParabolic.old_energy_exponent_bridge hn hp2)) (v t))
      p.dual.q (volume.restrict (Set.Ioi b)) ≤
    ENNReal.ofReal (C * ‖PParabolic.FunctionSpaces.DirichletSpace.valueToDual
      (hn := hn) (p := p) (D := D.carrier) (ho := D.geometry.1)
      (hb := D.geometry.2.2.1)
      ((PParabolic.isEnergyExponent_iff n p).2
        (PParabolic.old_energy_exponent_bridge hn hp2))‖ * R ^ (-(2 / p.val))) *
      eLpNorm v p.q (volume.restrict (Set.Ioo (b + R) (b + 2 * R)))
  /-- The finite terminal zero extension and reflection at the bottom only. -/
  terminal : ℝ
  terminal_after_cutoff : b + 2 * radius < terminal
  terminal_value : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
    D.geometry.1 D.geometry.2.2.1) p.q (volume : Measure ℝ)
  terminal_dual : Lp (StrongDual ℝ
    (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)) p.dual.q (volume : Measure ℝ)
  terminal_value_agrees : (terminal_value : ℝ →
      PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b]
      (value_family radius : ℝ → _)
  terminal_dual_agrees : (terminal_dual : ℝ → StrongDual ℝ
      (PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1)) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b]
      (dual_family radius : ℝ → _)
  terminal_value_norm : ‖terminal_value‖ = ‖value_family radius‖
  terminal_dual_norm : ‖terminal_dual‖ = ‖dual_family radius‖
  terminal_zero_strip : ∀ᵐ t ∂(volume.restrict (Set.Ioo (b + 2 * radius) terminal)),
    terminal_value t = 0 ∧ terminal_dual t = 0
  bottom_value : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
    D.geometry.1 D.geometry.2.2.1
  bottom_dual : ℝ → StrongDual ℝ
    (PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
  bottom_value_reflection : ∀ t, bottom_value t =
    if t < b then terminal_value (2 * b - t) else terminal_value t
  bottom_dual_reflection : ∀ t, bottom_dual t =
    if t < b then -terminal_dual (2 * b - t) else terminal_dual t
  bottom_value_memLp : MemLp bottom_value p.q volume
  bottom_dual_memLp : MemLp bottom_dual p.dual.q volume
  bottom_value_nonnegative : ∀ᵐ t ∂volume,
    0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
      (PParabolic.old_energy_exponent_bridge hn hp2) (bottom_value t)
  bottom_zero_outside : ∀ᵐ t ∂volume,
    t ∉ Set.Icc (b - 2 * radius) (b + 2 * radius) →
      bottom_value t = 0 ∧ bottom_dual t = 0
  bottom_agrees_on_ray : ∀ᵐ t ∂volume.restrict (Set.Ioi b),
    bottom_value t = terminal_value t ∧ bottom_dual t = terminal_dual t
  bottom_value_reflection_integral :
    (∫ t, ‖bottom_value t‖ ^ p.val ∂volume) =
      2 * ∫ t, ‖terminal_value t‖ ^ p.val ∂volume
  bottom_dual_reflection_integral :
    (∫ t, ‖bottom_dual t‖ ^ p.dual.val ∂volume) =
      2 * ∫ t, ‖terminal_dual t‖ ^ p.dual.val ∂volume
  bottom_weak_derivative : ∀ (x : PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) (φ : ℝ → ℝ)
      (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (_hc : HasCompactSupport φ),
      (∫ t, (PParabolic.FunctionSpaces.DirichletSpace.valueToDual
        ((PParabolic.isEnergyExponent_iff n p).2
          (PParabolic.old_energy_exponent_bridge hn hp2)) (bottom_value t)) x * deriv φ t
        ∂volume) = -(∫ t, (bottom_dual t) x * φ t ∂volume)
  /-- The selected whole-ray convolution and its two errors against these profiles. -/
  epsilon : ℕ → {r : ℝ // 0 < r}
  epsilon_limit : Tendsto (fun k => (epsilon k).val) atTop (𝓝 0)
  convolution : ℕ → ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
    D.geometry.1 D.geometry.2.2.1
  convolution_formula : ∀ k t, convolution k t =
    ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (epsilon k) (t-s) •
      bottom_value s ∂volume
  convolution_smooth : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (convolution k) ∧
    HasCompactSupport (convolution k)
  convolution_derivative : ∀ k t,
    PParabolic.FunctionSpaces.DirichletSpace.valueToDual
      ((PParabolic.isEnergyExponent_iff n p).2
        (PParabolic.old_energy_exponent_bridge hn hp2)) (deriv (convolution k) t) =
    ∫ s, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (epsilon k) (t-s) •
      bottom_dual s ∂volume
  convolution_nonnegative : ∀ k t,
    0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
      (PParabolic.old_energy_exponent_bridge hn hp2) (convolution k t)
  convolution_value_limit : Tendsto
    (fun k => eLpNorm (fun t => convolution k t - bottom_value t) p.q
      (volume.restrict (Set.Ioi (b - 2 * radius)))) atTop (𝓝 0)
  convolution_dual_limit : Tendsto
    (fun k => eLpNorm (fun t =>
      PParabolic.FunctionSpaces.DirichletSpace.valueToDual
        ((PParabolic.isEnergyExponent_iff n p).2
          (PParabolic.old_energy_exponent_bridge hn hp2)) (deriv (convolution k) t) -
        bottom_dual t) p.dual.q
      (volume.restrict (Set.Ioi (b - 2 * radius)))) atTop (𝓝 0)
  selected_index : ℕ
  selected_value_error :
    (eLpNorm (fun t => convolution selected_index t - bottom_value t) p.q
      (PParabolic.FunctionSpaces.Evolution.rayVolume b)) < ENNReal.ofReal tolerance
  selected_dual_error :
    eLpNorm (fun t => PParabolic.FunctionSpaces.DirichletSpace.valueToDual
      ((PParabolic.isEnergyExponent_iff n p).2
        (PParabolic.old_energy_exponent_bridge hn hp2))
      (deriv (convolution selected_index) t) - bottom_dual t) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.rayVolume b) < ENNReal.ofReal tolerance
  /-- Same selected convolution, spatial profiles, and final `w,A`; the empty
  cylinder case records its zero witness explicitly. -/
  final_spatial_link :
    (m = 0 ∧ w = 0 ∧ A = 0) ∨
    ∃ (Q : PParabolic.Space n × ℝ → ℝ)
      (Z : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1)
      (H : ℝ → StrongDual ℝ
        (PParabolic.FunctionSpaces.DirichletSpace hn p
          D.geometry.1 D.geometry.2.2.1)),
      ContDiff ℝ (∞ : ℕ∞ω) Q ∧ HasCompactSupport Q ∧
      tsupport Q ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
      (∀ z, 0 ≤ Q z) ∧ (∀ z ∈ K, 1 ≤ (2 * (8 : ℝ) ^ n) * Q z) ∧
      w = (fun z => (2 * (8 : ℝ) ^ n) * Q z) ∧
      Continuous Z ∧ Continuous H ∧
      (∀ t, (Z t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (fun x => Q (x,t))) ∧
      (∀ t (ξ : PParabolic.FunctionSpaces.DirichletSpace hn p
          D.geometry.1 D.geometry.2.2.1),
        H t ξ = ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Q (x,t) *
          ((ξ.scalarLp : PParabolic.Space n → ℝ) x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ∧
      MemLp H p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ∧
      (eLpNorm (fun t => Z t - convolution selected_index t) p.q
          (PParabolic.FunctionSpaces.Evolution.rayVolume b)).toReal +
        (eLpNorm (fun t => H t -
          PParabolic.FunctionSpaces.DirichletSpace.valueToDual
            ((PParabolic.isEnergyExponent_iff n p).2
              (PParabolic.old_energy_exponent_bridge hn hp2))
            (deriv (convolution selected_index) t)) p.dual.q
          (PParabolic.FunctionSpaces.Evolution.rayVolume b)).toReal < tolerance ∧
      ∃ (Zscale : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
          D.geometry.1 D.geometry.2.2.1)
        (Hscale : ℝ → StrongDual ℝ
          (PParabolic.FunctionSpaces.DirichletSpace hn p
            D.geometry.1 D.geometry.2.2.1))
        (hZscale : MemLp Zscale p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
        (hHscale : MemLp Hscale p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)),
        (∀ t, (Zscale t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          (fun x => w (x,t))) ∧
        (∀ t (ξ : PParabolic.FunctionSpaces.DirichletSpace hn p
            D.geometry.1 D.geometry.2.2.1),
          Hscale t ξ = ∫ x,
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w (x,t) *
              ((ξ.scalarLp : PParabolic.Space n → ℝ) x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
        Integrable
          (fun z => ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w z‖ ^ p.val)
          ((volume.prod volume).restrict (D.carrier ×ˢ Set.Ioi b)) ∧
        (∫ z in D.carrier ×ˢ Set.Ioi b,
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w z‖ ^ p.val
          ∂(volume.prod volume)) = ‖hZscale.toLp Zscale‖ ^ p.val ∧
        ‖A‖ ≤ ‖hHscale.toLp Hscale‖

-- The reviewed package now carries the full nested terminal/reflection and
-- strong-dual `Lp` witness alongside the original cost proof. The explicit
-- Lp-family limits and linked spatial-cost output also need 800000 heartbeats.
set_option maxHeartbeats 800000 in
/-- Source

.
Assemble the cutoff, ray density, terminal-zero gluing, bottom-only reflection,
and whole-ray positive smoothing for the same continuation input. -/
theorem exists_continuation_majorant_witness
    {n m : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (lo hi : Fin m → PParabolic.Space n) (s t : Fin m → ℝ)
    (K : Set (PParabolic.Space n × ℝ))
    (v : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (L : StrongDual ℝ (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)))
    (u : PParabolic.Space n × ℝ → ℝ) :
    (∀ i k, lo i k < hi i k) →
    (∀ i, s i < t i) →
    K = ⋃ i : Fin m, Set.Icc (lo i) (hi i) ×ˢ Set.Icc (s i) (t i) →
    IsCompact K → K ⊆ D.carrier ×ˢ Set.Ioi b →
    (∀ (x : PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1) (φ : ℝ → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
      tsupport φ ⊆ Set.Ioi b →
      (∫ τ, (PParabolic.FunctionSpaces.DirichletSpace.valueToDual
        ((PParabolic.isEnergyExponent_iff n p).2
          (PParabolic.old_energy_exponent_bridge hn hp2)) (v τ)) x * deriv φ τ
        ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
        -L (PParabolic.FunctionSpaces.Internal.Evolution.rayScalarTestToLp p b φ x hφ hc)) →
    u =ᵐ[(PParabolic.FunctionSpaces.spatialMeasure D.carrier).prod
      (PParabolic.FunctionSpaces.Evolution.rayVolume b)]
      (fun z => ((v z.2).scalarLp : PParabolic.Space n → ℝ) z.1) →
    (∀ᵐ z ∂(PParabolic.FunctionSpaces.spatialMeasure D.carrier).prod
      (PParabolic.FunctionSpaces.Evolution.rayVolume b),
      (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) z) ≤ u z) →
    ∃ w : PParabolic.Space n × ℝ → ℝ,
      ContDiff ℝ (∞ : ℕ∞ω) w ∧ HasCompactSupport w ∧
      tsupport w ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) ∧
      (∀ z, 0 ≤ w z) ∧ (∀ z ∈ K, 1 ≤ w z) ∧
      ∃ A : StrongDual ℝ
          (Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
            D.geometry.1 D.geometry.2.2.1) p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)),
        (∀ ψ : {φ : PParabolic.Space n × ℝ → ℝ //
            ContDiff ℝ (∞ : ℕ∞ω) φ ∧ HasCompactSupport φ ∧
            tsupport φ ⊆ PParabolic.GeneralReference.continuation D b ∧
            (∫⁻ z in PParabolic.GeneralReference.continuation D b,
              ENNReal.ofReal
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖
                  ^ p.val) ≤ 1},
          ∃ (Z : PParabolic.FunctionSpaces.Evolution.RayTime b →
              PParabolic.FunctionSpaces.DirichletSpace hn p
                D.geometry.1 D.geometry.2.2.1)
            (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.rayTimeMeasure b)),
            (∀ t : PParabolic.FunctionSpaces.Evolution.RayTime b,
              ∃ (hψ' : ContDiff ℝ (⊤ : ℕ∞)
                  (fun x => ψ.val (x, t.val)))
                (hcψ' : HasCompactSupport (fun x => ψ.val (x, t.val)))
                (hsψ' : tsupport (fun x => ψ.val (x, t.val)) ⊆ D.carrier),
                Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
                  (hn := hn) (p := p) (ho := D.geometry.1)
                  (hb := D.geometry.2.2.1)
                  (fun x => ψ.val (x, t.val)) hψ' hcψ' hsψ') ∧
            hZ.toLp Z ∈ PParabolic.FunctionSpaces.Internal.Evolution.smoothRayProfiles
              (n := n) (hn := hn) (p := p) (D := D.carrier)
              (ho := D.geometry.1) (hb := D.geometry.2.2.1) b ∧
            ENNReal.ofReal ‖hZ.toLp Z‖ ^ p.val =
              ∫⁻ z in PParabolic.GeneralReference.continuation D b,
                ENNReal.ofReal
                  ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
                    ψ.val z‖ ^ p.val ∧
            A (hZ.toLp Z) =
              ∫ z in PParabolic.GeneralReference.continuation D b,
                w z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                  ψ.val z) ∧
        ENNReal.ofReal ‖A‖ =
          ⨆ ψ : {φ : PParabolic.Space n × ℝ → ℝ //
            ContDiff ℝ (∞ : ℕ∞ω) φ ∧ HasCompactSupport φ ∧
            tsupport φ ⊆ PParabolic.GeneralReference.continuation D b ∧
            (∫⁻ z in PParabolic.GeneralReference.continuation D b,
              ENNReal.ofReal
                ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖
                  ^ p.val) ≤ 1},
            ENNReal.ofReal |∫ z in PParabolic.GeneralReference.continuation D b,
              w z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
                ψ.val z| ∧
        (∫ z in D.carrier ×ˢ Set.Ioi b,
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w z‖ ^ p.val
          ∂(volume.prod volume)) + ‖A‖ ^ p.dual.val ≤
          2 * (2 * 8 ^ n) ^ p.val *
            (‖hv.toLp v‖ ^ p.val + ‖L‖ ^ p.dual.val) ∧
        Nonempty (ContinuationMajorantWitness
          (m := m) hn p hp2 D b K v hv L w A) := by
  classical
  intro hbox htime hK hKcompact hKsub hweak hrep hobs
  letI : Fact (1 ≤ p.q) := ⟨p.q_one_lt.le⟩
  letI : Fact (1 ≤ p.dual.q) := ⟨p.dual.q_one_lt.le⟩
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let μR := PParabolic.FunctionSpaces.Evolution.rayVolume b
  have hgeom : IsOpen D.carrier ∧ IsConnected D.carrier ∧
      Bornology.IsBounded D.carrier ∧
        PParabolic.Analysis.HasLipschitzBoundary D.carrier := by
    simpa only [PParabolic.GeneralReference.IsReferenceDomain] using D.geometry
  have hDopen : IsOpen D.carrier := hgeom.1
  have hDbounded : Bornology.IsBounded D.carrier := hgeom.2.2.1
  let X := PParabolic.FunctionSpaces.DirichletSpace hn p hDopen hDbounded
  let hp := PParabolic.old_energy_exponent_bridge hn hp2
  let χ : PParabolic.Space n × ℝ → ℝ :=
    Set.indicator K (fun _ => (1 : ℝ))
  let j : X →L[ℝ] StrongDual ℝ X :=
    PParabolic.FunctionSpaces.DirichletSpace.valueToDual
      ((PParabolic.isEnergyExponent_iff n p).2 hp)
  have hmajorProd : ∀ᵐ z ∂μD.prod μR,
      χ z ≤ ((v z.2).scalarLp : PParabolic.Space n → ℝ) z.1 := by
    filter_upwards [hobs,hrep] with z hzu hzr
    exact le_trans hzu (le_of_eq hzr)
  have hmajor : ∀ᵐ τ ∂μR, ∀ᵐ x ∂μD,
      (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x,τ)) ≤
        ((v τ).scalarLp : PParabolic.Space n → ℝ) x := by
    simpa [μD, μR, χ] using PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hmajorProd
  have hnonnegProd : ∀ᵐ z ∂μD.prod μR,
      0 ≤ ((v z.2).scalarLp : PParabolic.Space n → ℝ) z.1 := by
    filter_upwards [hmajorProd] with z hz
    have hχ : 0 ≤ χ z := by
      by_cases hzK : z ∈ K <;> simp [χ, hzK]
    exact hχ.trans hz
  have hnonneg : ∀ᵐ τ ∂μR,
      0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp
        (v τ) := by
    have hsections := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections hnonnegProd
    filter_upwards [hsections] with τ hτ
    apply (Lp.coeFn_nonneg _).1
    filter_upwards [hτ, PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (v τ)]
      with x hx hEq
    rw [hEq]
    exact hx
  let E : ℝ := ‖hv.toLp v‖ ^ p.val + ‖L‖ ^ p.dual.val
  have hEnonneg : 0 ≤ E := by
    dsimp [E]
    exact add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨Cstrip, hCstrip, hstripBound⟩ :=
    cutoff_assembly_derivative_strip_bound hn p hp2 D b v hv
  by_cases hEzero : E = 0
  · have hm : m = 0 := by
      by_contra hm
      have hmpos : 0 < m := Nat.pos_of_ne_zero hm
      have hVpos : 0 < ‖hv.toLp v‖ ^ p.val :=
        cutoff_assembly_psm_input_energy_pos hn p D b lo hi s t hbox htime K hK hKsub
          v hv hmajor hmpos
      have hEpos : 0 < E := by
        dsimp [E]
        exact add_pos_of_pos_of_nonneg hVpos
          (Real.rpow_nonneg (norm_nonneg L) _)
      rw [hEzero] at hEpos
      exact (lt_irrefl 0 hEpos)
    have hKempty : K = (∅ : Set (PParabolic.Space n × ℝ)) := by
      subst m
      rw [hK]
      simp
    let w : PParabolic.Space n × ℝ → ℝ := fun _ => 0
    have hw : ContDiff ℝ (∞ : ℕ∞ω) w := by
      simpa [w] using (contDiff_const : ContDiff ℝ (∞ : ℕ∞ω)
        (fun _ : PParabolic.Space n × ℝ => (0 : ℝ)))
    have hcw : HasCompactSupport w := by
      exact HasCompactSupport.zero
    have hsw : tsupport w ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) := by
      simp [w]
    obtain ⟨A,hAprof,hAnorm,hApower,hAsign,hAint⟩ :=
      PParabolic.Capacity.Internal.Capacity.exists_smooth_ray_source_action_with_dual_norm hn p hp2 D b w hw hcw hsw
    have hAof : ENNReal.ofReal ‖A‖ = 0 := by
      simpa [w] using hAnorm
    have hAle : ‖A‖ ≤ 0 := ENNReal.ofReal_eq_zero.mp hAof
    have hAzero : ‖A‖ = 0 := le_antisymm hAle (norm_nonneg _)
    obtain ⟨d,hpair,hdnorm,vR,dR,hvR,hderivFamily,hterminal⟩ :=
      PParabolic.FunctionSpaces.DirichletSpace.exists_bottom_reflection_of_rayCutoff hn p hp2
        hDopen hDbounded b v hv L (by simpa [hp] using hweak) hnonneg
    have hd : MemLp (fun τ : ℝ => (d : ℝ → StrongDual ℝ X) τ)
        p.dual.q μR := Lp.memLp d
    have hcutValue := PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_rayCutoff_smul_sub p b v hv
    have hcutDual := PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_rayCutoff_smul_sub_dual p b
      (fun τ : ℝ => (d : ℝ → StrongDual ℝ X) τ) hd
    have hcutDeriv :=
      PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_deriv_rayCutoff_smul_on_ray
        p hp2 j v b hv
    have hcutDualValueLimit : Tendsto
        (fun R => eLpNorm
          (fun τ => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • d τ - d τ)
          p.dual.q μR) atTop (𝓝 0) := by
      simpa [PParabolic.FunctionSpaces.Evolution.rayVolume] using hcutDual
    have hcutDerivativeLimit : Tendsto
        (fun R => eLpNorm
          (fun τ => deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) τ •
            j (v τ)) p.dual.q μR) atTop (𝓝 0) := by
      simpa [PParabolic.FunctionSpaces.Evolution.rayVolume] using hcutDeriv
    let fcut : ℝ → ℝ → StrongDual ℝ X := fun R τ =>
      PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • d τ - d τ
    let gcut : ℝ → ℝ → StrongDual ℝ X := fun R τ =>
      deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) τ • j (v τ)
    have hExactDualLimit : Tendsto
        (fun R => eLpNorm (fun τ => fcut R τ + gcut R τ) p.dual.q μR)
          atTop (𝓝 0) :=
      cutoff_assembly_eLpNorm_add_tendsto fcut gcut
        hcutDualValueLimit hcutDerivativeLimit
        (fun R hR => by
          rcases hderivFamily R hR with ⟨_, _, hdualValMem, _, _⟩
          exact hdualValMem.sub hd)
        (fun R hR => by
          rcases hderivFamily R hR with ⟨_, _, _, hderivMem, _⟩
          exact hderivMem)
    have hvalueFamilyLimit := cutoff_assembly_lp_family_tendsto
      v hv vR (fun R τ => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • v τ)
      hvR
      hcutValue
    have hdualProfileErrorLimit : Tendsto
        (fun R => eLpNorm
          (fun τ => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • d τ +
            deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) τ • j (v τ) - d τ)
          p.dual.q μR) atTop (𝓝 0) := by
      refine hExactDualLimit.congr' ?_
      filter_upwards [] with R
      apply eLpNorm_congr_ae
      filter_upwards [] with τ
      dsimp [fcut,gcut]
      abel
    have hdualFamilyLimit := cutoff_assembly_lp_family_tendsto
      d hd dR
      (fun R τ => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • d τ +
        deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) τ • j (v τ))
      (fun R hR => (hderivFamily R hR).1)
      hdualProfileErrorLimit
    have hdLp_eq : hd.toLp (fun τ : ℝ => (d : ℝ → StrongDual ℝ X) τ) = d := by
      rw [Lp.toLp_coeFn d hd]
    have hdualFamilyLimitDensity : Tendsto dR atTop (𝓝 d) := by
      convert hdualFamilyLimit using 1
      exact congrArg (fun x => 𝓝 x) hdLp_eq.symm
    have hη : 0 < (1 : ℝ) := by norm_num
    have hcutVsmall : ∀ᶠ R : ℝ in atTop,
        eLpNorm (fun τ => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • v τ - v τ)
          p.q μR < ENNReal.ofReal 1 :=
      hcutValue.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
    have hcutDsmall : ∀ᶠ R : ℝ in atTop,
        eLpNorm (fun τ => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • d τ - d τ)
          p.dual.q μR < ENNReal.ofReal (1 / 2) :=
      hcutDual.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by norm_num)))
    have hcutJsmall : ∀ᶠ R : ℝ in atTop,
        eLpNorm (fun τ => deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) τ • j (v τ))
          p.dual.q μR < ENNReal.ofReal (1 / 2) :=
      hcutDeriv.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by norm_num)))
    have hRbase : ∀ᶠ R : ℝ in atTop, (1 : ℝ) ≤ R :=
      Filter.eventually_atTop.2 ⟨1, fun _ h => h⟩
    obtain ⟨R, ⟨hRone, ⟨hcutV, ⟨hcutD, hcutJ⟩⟩⟩⟩ :=
      (hRbase.and (hcutVsmall.and (hcutDsmall.and hcutJsmall))).exists
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one hRone
    obtain ⟨T, htop, vT, dT, hvTray, hdTray, hvNorm, hdNorm,
      vB, dB, hvBdef, hdBdef, hvBmem, hdBmem, hnonnegB, hzeroB, hRayEq,
      hvBnorm, hdBnorm, hweakB⟩ := hterminal R hR
    have hterminalStrip : ∀ᵐ τ ∂(volume.restrict (Set.Ioo (b + 2 * R) T)),
        vT τ = 0 ∧ dT τ = 0 := by
      apply (ae_restrict_iff' measurableSet_Ioo).2
      filter_upwards [hzeroB] with τ hzero hτ
      have hnot : τ ∉ Set.Icc (b - 2 * R) (b + 2 * R) := by
        intro hτI
        linarith [hτ.1, hτI.2]
      have hzero' := hzero hnot
      have hbt : ¬ τ < b := not_lt_of_ge (le_of_lt (by linarith [hR, hτ.1]))
      have hV : vB τ = vT τ := by
        rw [hvBdef]
        simp [hbt]
      have hD : dB τ = dT τ := by
        rw [hdBdef]
        simp [hbt]
      simpa [hV, hD] using hzero'
    let a : ℝ := b - 2 * R
    let c : ℝ := b + 2 * R
    have hzeroWindow : ∀ᵐ τ ∂volume, τ ∉ Set.Icc a c → vB τ = 0 ∧ dB τ = 0 := by
      simpa [a,c] using hzeroB
    obtain ⟨ε,hε,f,hconv,hfsmooth,hfderiv,hfnonneg,hvalueLimit,hdualLimit,
      r,hrJoint,hrRepresent,hrIntegrable,hFubini⟩ :=
      PParabolic.FunctionSpaces.DirichletSpace.exists_nonneg_timeSmoothing_with_scalar_representative hn p hp2
        hDopen hDbounded a c vB dB hvBmem hdBmem
        hnonnegB hzeroWindow hweakB
    have hvalueRay := cutoff_assembly_psm_on_upper_ray a b
      (by dsimp [a]; linarith) p.q (fun k t => f k t - vB t) hvalueLimit
    have hdualRay := cutoff_assembly_psm_on_upper_ray a b
      (by dsimp [a]; linarith) p.dual.q
      (fun k t => j (deriv (f k) t) - dB t) hdualLimit
    have hvalueSmall : ∀ᶠ k : ℕ in atTop,
        eLpNorm (fun τ => f k τ - vB τ) p.q μR < ENNReal.ofReal 1 :=
      hvalueRay.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
    have hdualSmall : ∀ᶠ k : ℕ in atTop,
        eLpNorm (fun τ => j (deriv (f k) τ) - dB τ) p.dual.q μR < ENNReal.ofReal 1 :=
      hdualRay.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
    obtain ⟨k, ⟨hkvalue, hkdual⟩⟩ := (hvalueSmall.and hdualSmall).exists
    have hzeroPkg : Nonempty
        (ContinuationMajorantWitness (m := m)
          hn p hp2 D b K v hv L w A) := by
      refine ⟨{
        density := d
        density_pairing := hpair
        density_norm := hdnorm
        radius := R
        radius_pos := hR
        plateau_radius := 1
        plateau_radius_pos := by norm_num
        radius_after_plateau := hRone
        tolerance := 1
        tolerance_pos := hη
        value_family := vR
        dual_family := dR
        value_formula := hvR
        dual_formula := hderivFamily
        value_family_limit := hvalueFamilyLimit
        dual_family_limit := hdualFamilyLimitDensity
        compact_agreement := ?_
        selected_value_cutoff_error := ?_
        selected_dual_cutoff_error := ?_
        selected_derivative_cutoff_error := ?_
        value_ray_limit := hcutValue
        dual_value_ray_limit := hcutDualValueLimit
        exact_dual_ray_limit := hExactDualLimit
        derivative_strip_limit := hcutDeriv
        derivative_strip_bound := ⟨Cstrip,hCstrip,hstripBound⟩
        terminal := T
        terminal_after_cutoff := htop
        terminal_value := vT
        terminal_dual := dT
        terminal_value_agrees := hvTray
        terminal_dual_agrees := hdTray
        terminal_value_norm := hvNorm
        terminal_dual_norm := hdNorm
        terminal_zero_strip := hterminalStrip
        bottom_value := vB
        bottom_dual := dB
        bottom_value_reflection := hvBdef
        bottom_dual_reflection := hdBdef
        bottom_value_memLp := hvBmem
        bottom_dual_memLp := hdBmem
        bottom_value_nonnegative := hnonnegB
        bottom_zero_outside := hzeroB
        bottom_agrees_on_ray := hRayEq
        bottom_value_reflection_integral := hvBnorm
        bottom_dual_reflection_integral := hdBnorm
        bottom_weak_derivative := hweakB
        epsilon := ε
        epsilon_limit := hε
        convolution := f
        convolution_formula := hconv
        convolution_smooth := hfsmooth
        convolution_derivative := hfderiv
        convolution_nonnegative := hfnonneg
        convolution_value_limit := hvalueLimit
        convolution_dual_limit := hdualLimit
        selected_index := k
        selected_value_error := ?_
        selected_dual_error := ?_
        final_spatial_link := ?_ }⟩
      · intro R hRplateau z hz
        rw [hKempty] at hz
        exact (Set.notMem_empty z hz).elim
      · exact hcutV
      · exact hcutD
      · exact hcutJ
      · exact hkvalue
      · exact hkdual
      · refine Or.inl ⟨hm, ?_, ?_⟩
        · funext z
          simp [w]
        · exact norm_eq_zero.mp hAzero
    refine ⟨w,hw,hcw,hsw,?_,?_,⟨A,hAprof,hAnorm,?_,hzeroPkg⟩⟩
    · intro z
      simp [w]
    · intro z hz
      rw [hKempty] at hz
      exact (Set.notMem_empty z hz).elim
    · have hgrad : (∫ z in D.carrier ×ˢ Set.Ioi b,
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w z‖ ^ p.val
          ∂(volume.prod volume)) = 0 := by
        have hgrad0 (z : PParabolic.Space n × ℝ) :
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w z = 0 := by
          have hd := fderiv_of_notMem_tsupport ℝ (by simp [w] : z ∉ tsupport w)
          apply PiLp.ext
          intro i
          simp only [PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient,
            hd, zero_apply, PParabolic.HilbertVec.ofVec,
            PiLp.toLp_apply, PiLp.zero_apply]
        have hzero : (fun z : PParabolic.Space n × ℝ =>
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w z‖ ^ p.val) =
            (fun _ => (0 : ℝ)) := by
          funext z
          rw [hgrad0 z]
          rw [norm_zero]
          exact Real.zero_rpow (ne_of_gt p.pos)
        rw [hzero]
        simp
      have hcostzero :
          (∫ z in D.carrier ×ˢ Set.Ioi b,
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w z‖ ^ p.val
            ∂(volume.prod volume)) + ‖A‖ ^ p.dual.val = 0 := by
        rw [hgrad,hAzero]
        rw [Real.zero_rpow (ne_of_gt p.dual.pos)]
        simp
      rw [hcostzero]
      apply mul_nonneg
      · positivity
      · exact add_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (norm_nonneg _) _)
  · have hEpos : 0 < E := by
      by_contra hnot
      have hle : E ≤ 0 := le_of_not_gt hnot
      exact hEzero (le_antisymm hle hEnonneg)
    obtain ⟨d,hpair,hdnorm,vR,dR,hvR,hderivFamily,hterminal⟩ :=
      PParabolic.FunctionSpaces.DirichletSpace.exists_bottom_reflection_of_rayCutoff hn p hp2
        hDopen hDbounded b v hv L
        (by simpa [hp] using hweak) hnonneg
    have hd : MemLp (fun τ : ℝ => (d : ℝ → StrongDual ℝ X) τ)
        p.dual.q μR := Lp.memLp d
    have hcutValue :=
      PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_rayCutoff_smul_sub p b v hv
    have hcutDual :=
      PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_rayCutoff_smul_sub_dual p b
        (fun τ : ℝ => (d : ℝ → StrongDual ℝ X) τ) hd
    have hcutDeriv :=
      PParabolic.FunctionSpaces.Internal.Evolution.tendsto_eLpNorm_deriv_rayCutoff_smul_on_ray
        p hp2 j v b hv
    have hcutDualValueLimit : Tendsto
        (fun R => eLpNorm
          (fun τ => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • d τ - d τ)
          p.dual.q μR) atTop (𝓝 0) := by
      simpa [PParabolic.FunctionSpaces.Evolution.rayVolume] using hcutDual
    have hcutDerivativeLimit : Tendsto
        (fun R => eLpNorm
          (fun τ => deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) τ •
            j (v τ)) p.dual.q μR) atTop (𝓝 0) := by
      simpa [PParabolic.FunctionSpaces.Evolution.rayVolume] using hcutDeriv
    let fcut : ℝ → ℝ → StrongDual ℝ X := fun R τ =>
      PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • d τ - d τ
    let gcut : ℝ → ℝ → StrongDual ℝ X := fun R τ =>
      deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) τ • j (v τ)
    have hExactDualLimit : Tendsto
        (fun R => eLpNorm (fun τ => fcut R τ + gcut R τ) p.dual.q μR)
          atTop (𝓝 0) :=
      cutoff_assembly_eLpNorm_add_tendsto fcut gcut
        hcutDualValueLimit hcutDerivativeLimit
        (fun R hR => by
          rcases hderivFamily R hR with ⟨_, _, hdualValMem, _, _⟩
          exact hdualValMem.sub hd)
        (fun R hR => by
          rcases hderivFamily R hR with ⟨_, _, _, hderivMem, _⟩
          exact hderivMem)
    have hvalueFamilyLimit := cutoff_assembly_lp_family_tendsto
      v hv vR (fun R τ => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • v τ)
      hvR
      hcutValue
    have hdualProfileErrorLimit : Tendsto
        (fun R => eLpNorm
          (fun τ => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • d τ +
            deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) τ • j (v τ) - d τ)
          p.dual.q μR) atTop (𝓝 0) := by
      refine hExactDualLimit.congr' ?_
      filter_upwards [] with R
      apply eLpNorm_congr_ae
      filter_upwards [] with τ
      dsimp [fcut,gcut]
      abel
    have hdualFamilyLimit := cutoff_assembly_lp_family_tendsto
      d hd dR
      (fun R τ => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • d τ +
        deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) τ • j (v τ))
      (fun R hR => (hderivFamily R hR).1)
      hdualProfileErrorLimit
    have hdLp_eq : hd.toLp (fun τ : ℝ => (d : ℝ → StrongDual ℝ X) τ) = d := by
      rw [Lp.toLp_coeFn d hd]
    have hdualFamilyLimitDensity : Tendsto dR atTop (𝓝 d) := by
      convert hdualFamilyLimit using 1
      exact congrArg (fun x => 𝓝 x) hdLp_eq.symm
    let costAt : ℝ → ℝ := fun η =>
      (‖hv.toLp v‖ + 3 * η) ^ p.val +
        (‖L‖ + 3 * η) ^ p.dual.val
    have hcostCont : Continuous costAt := by
      dsimp [costAt]
      exact ((Real.continuous_rpow_const p.pos.le).comp
        (continuous_const.add (continuous_const.mul continuous_id))).add
        ((Real.continuous_rpow_const p.dual.pos.le).comp
          (continuous_const.add (continuous_const.mul continuous_id)))
    have hcostAtZero : costAt 0 < 2 * E := by
      have : E < 2 * E := by linarith
      simpa [costAt,E] using this
    have hcostOpen : IsOpen (costAt ⁻¹' Set.Iio (2 * E)) :=
      isOpen_Iio.preimage hcostCont
    obtain ⟨δ,hδ,hδball⟩ :=
      Metric.mem_nhds_iff.mp (hcostOpen.mem_nhds hcostAtZero)
    let η : ℝ := δ / 2
    have hη : 0 < η := by dsimp [η]; positivity
    have hηcost : costAt η < 2 * E := by
      apply hδball
      change dist η 0 < δ
      rw [Real.dist_eq, sub_zero, abs_of_pos hη]
      dsimp [η]
      linarith

    have htimeProj : IsCompact (Prod.snd '' K) := hKcompact.image continuous_snd
    obtain ⟨M,hM⟩ := htimeProj.bddAbove
    obtain ⟨Rplateau,hRplateau,hplateau⟩ :=
      PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff_eventually_eq_one_on_compact htimeProj b
    let Rmin : ℝ := max Rplateau (max 1 ((M - b + 1) / 2))
    have hRminpos : 0 < Rmin := by
      dsimp [Rmin]
      have hRone : 0 < max 1 ((M - b + 1) / 2) :=
        lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      exact lt_of_lt_of_le hRone (le_max_right _ _)
    have hRupper (R : ℝ) (hR : Rmin ≤ R) : M < b + 2 * R := by
      have hRlarge : (M - b + 1) / 2 ≤ R := by
        exact (le_max_right 1 ((M - b + 1) / 2)).trans
          ((le_max_right Rplateau (max 1 ((M - b + 1) / 2))).trans hR)
      linarith
    have hcutVsmall : ∀ᶠ R : ℝ in atTop,
        eLpNorm (fun τ => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • v τ - v τ)
          p.q μR < ENNReal.ofReal η :=
      hcutValue.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
    have hcutDsmall : ∀ᶠ R : ℝ in atTop,
        eLpNorm (fun τ => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • d τ - d τ)
          p.dual.q μR < ENNReal.ofReal (η / 2) := by
      apply hcutDual.eventually
      exact Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity))
    have hcutJsmall : ∀ᶠ R : ℝ in atTop,
        eLpNorm (fun τ => deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) τ • j (v τ))
          p.dual.q μR < ENNReal.ofReal (η / 2) := by
      apply hcutDeriv.eventually
      exact Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity))
    have hRbase : ∀ᶠ R : ℝ in atTop, Rmin ≤ R :=
      Filter.eventually_atTop.2 ⟨Rmin, fun _ h => h⟩
    have hRall := hRbase.and (hcutVsmall.and (hcutDsmall.and hcutJsmall))
    obtain ⟨R,hRall⟩ := hRall.exists
    rcases hRall with ⟨hRmin, hsmall⟩
    rcases hsmall with ⟨hcutV, hsmall⟩
    rcases hsmall with ⟨hcutD, hcutJ⟩
    have hR : 0 < R := lt_of_lt_of_le hRminpos hRmin
    have hRhigh : M < b + 2 * R := hRupper R hRmin
    have hRplateau' : Rplateau ≤ R := (le_max_left _ _).trans hRmin
    have htimeInside : ∀ i, Set.Icc (s i) (t i) ⊆ Set.Ioo (b - 2 * R) (b + 2 * R) := by
      intro i τ hτ
      have hlo : lo i ∈ Set.Icc (lo i) (hi i) :=
        ⟨le_rfl, fun k => (hbox i k).le⟩
      have hKmem : (lo i,τ) ∈ K := by
        rw [hK]
        exact Set.mem_iUnion.mpr ⟨i, ⟨hlo,hτ⟩⟩
      have hbτ : b < τ := (hKsub hKmem).2
      have hτM : τ ≤ M := hM ⟨(lo i,τ),hKmem,rfl⟩
      have hτhigh : τ < b + 2 * R := lt_of_le_of_lt hτM hRhigh
      exact ⟨by linarith, hτhigh⟩
    obtain ⟨T,htop,vT,dT,hvTray,hdTray,hvNorm,hdNorm,
      vB,dB,hvBdef,hdBdef,hvBmem,hdBmem,hnonnegB,hzeroB,hRayEq,
      hvBnorm,hdBnorm,hweakB⟩ := hterminal R hR
    have hdBmemFull : MemLp dB p.dual.q volume := hdBmem
    let a : ℝ := b - 2 * R
    let c : ℝ := b + 2 * R
    let aWide : ℝ := min a c - 1
    let cWide : ℝ := max a c + 1
    have haWide : aWide < a := by
      dsimp [aWide]
      exact lt_of_lt_of_le (by linarith : min a c - 1 < min a c) (min_le_left _ _)
    have hcWide : c < cWide := by
      dsimp [cWide]
      exact lt_of_le_of_lt (le_max_right _ _) (by linarith)
    have htimeInsideWide : ∀ i, Set.Icc (s i) (t i) ⊆ Set.Ioo aWide cWide := by
      intro i τ hτ
      rcases htimeInside i hτ with ⟨hl,hr⟩
      exact ⟨haWide.trans hl, hr.trans hcWide⟩
    have hzeroWindow : ∀ᵐ τ ∂volume, τ ∉ Set.Icc a c → vB τ = 0 ∧ dB τ = 0 := by
      simpa [a,c] using hzeroB
    obtain ⟨ε,hε,f,hconv,hfsmooth,hfderiv,hfnonneg,hvalueLimit,hdualLimit,
      r,hrJoint,hrRepresent,hrIntegrable,hFubini⟩ :=
      PParabolic.FunctionSpaces.DirichletSpace.exists_nonneg_timeSmoothing_with_scalar_representative hn p hp2
        hDopen hDbounded a c vB dB hvBmem hdBmem
        hnonnegB hzeroWindow hweakB
    have hrRepresentScalar : ∀ᵐ u ∂PParabolic.FunctionSpaces.Evolution.timeMeasure aWide cWide,
        r u =ᵐ[μD] ((vB u.val).scalarLp : PParabolic.Space n → ℝ) := by
      filter_upwards [hrRepresent] with u hu
      have hvalue := PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (vB u.val)
      filter_upwards [hu,hvalue] with x hx hvx
      exact hx.trans hvx
    have hFubiniScalar : ∀ k τ,
        ((f k τ).scalarLp : PParabolic.Space n → ℝ) =ᵐ[μD]
          (fun x => ∫ u : PParabolic.FunctionSpaces.Evolution.Time aWide cWide,
            PParabolic.FunctionSpaces.Internal.Evolution.timeKernel (ε k) (τ-u.val) *
              r u x ∂PParabolic.FunctionSpaces.Evolution.timeMeasure aWide cWide) := by
      intro k τ
      filter_upwards [hFubini k τ,
        PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (f k τ)] with x hx hvalue
      exact hvalue.symm.trans hx
    let cs : List ((PParabolic.Space n × PParabolic.Space n) × (ℝ × ℝ)) :=
      List.ofFn fun j : Fin m => ((lo j, hi j), (s j, t j))
    have hbox' : ∀ c ∈ cs, ∀ i, c.1.1 i < c.1.2 i := by
      intro c hc i
      simp only [cs, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩
      exact hbox j i
    have htime' : ∀ c ∈ cs, c.2.1 < c.2.2 := by
      intro c hc
      simp only [cs, List.mem_ofFn] at hc
      rcases hc with ⟨j, rfl⟩
      exact htime j
    obtain ⟨ε₀,δ₀,hε₀,hδ₀,hmass⟩ :=
      PParabolic.Analysis.Internal.SpatialLpMollification.exists_uniform_box_cylinder_kernel_mass_lower_bound
        hn cs hbox' htime'
    have hmassAll : ∀ ε δ : ℝ, (hε : 0 < ε) → ε < ε₀ →
        (hδ : 0 < δ) → δ < δ₀ → ∀ j : Fin m, ∀ x τ,
          x ∈ Set.Icc (lo j) (hi j) → τ ∈ Set.Icc (s j) (t j) →
          (8 : ℝ) ^ (-(n : ℤ)) / 2 ≤
            (∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
                ⟨ε, hε⟩ σ *
              (Set.Icc (s j) (t j)).indicator (fun _ : ℝ => (1 : ℝ)) (τ - σ)) *
            (∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n
                ⟨δ, hδ⟩ y *
              (Set.Icc (lo j) (hi j)).indicator
                (fun _ : PParabolic.Space n => (1 : ℝ)) (x - y)) := by
      intro ε δ hε hεsmall hδ hδsmall j x τ hx hτ
      let c : (PParabolic.Space n × PParabolic.Space n) × (ℝ × ℝ) :=
        ((lo j, hi j), (s j, t j))
      have hc : c ∈ cs := by
        simp only [cs, List.mem_ofFn]
        exact ⟨j, by simp [c]⟩
      have h := hmass ε δ hε hεsmall hδ hδsmall c hc x τ hx hτ
      simpa [c] using h
    have hεsmall : ∀ᶠ k : ℕ in atTop, (ε k).val < ε₀ :=
      hε.eventually (Iio_mem_nhds hε₀)
    have hvalueSmall : ∀ᶠ k : ℕ in atTop,
        eLpNorm (fun τ => f k τ - vB τ) p.q (volume.restrict (Set.Ioi a)) <
          ENNReal.ofReal η :=
      hvalueLimit.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
    have hdualSmall : ∀ᶠ k : ℕ in atTop,
        eLpNorm (fun τ => j (deriv (f k) τ) - dB τ) p.dual.q
          (volume.restrict (Set.Ioi a)) < ENNReal.ofReal η :=
      hdualLimit.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
    have hindexBase : ∀ᶠ k : ℕ in atTop, True :=
      Filter.Eventually.of_forall fun _ => trivial
    obtain ⟨k,hkall⟩ :=
      (hεsmall.and hvalueSmall).and (hdualSmall.and hindexBase) |>.exists
    rcases hkall with ⟨hεvalue,hdualBase⟩
    rcases hεvalue with ⟨hkε,hkvalue⟩
    rcases hdualBase with ⟨hkdual,_⟩
    have hBcut : (vB : ℝ → X) =ᵐ[μR]
        (fun τ => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • v τ) := by
      filter_upwards [hRayEq,hvTray,hvR R hR] with τ hB hT hcut
      exact hB.1.trans (hT.trans hcut)
    have hDcut : (dB : ℝ → StrongDual ℝ X) =ᵐ[μR]
        (fun τ => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • d τ +
          deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) τ • j (v τ)) := by
      filter_upwards [hRayEq,hdTray,(hderivFamily R hR).1] with τ hB hT hcut
      exact hB.2.trans (hT.trans hcut)
    have hnonnegBtime : ∀ᵐ τ ∂μR, ∀ᵐ x ∂μD,
        0 ≤ ((vB τ).scalarLp : PParabolic.Space n → ℝ) x := by
      have hnonnegRay : ∀ᵐ τ ∂μR,
          0 ≤ PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp
            (vB τ) :=
        Filter.Eventually.filter_mono (ae_mono Measure.restrict_le_self) hnonnegB
      filter_upwards [hnonnegRay] with τ hτ
      have hlegacy := (Lp.coeFn_nonneg _).2 hτ
      filter_upwards [hlegacy,
        PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (vB τ)] with x hx hEq
      rw [← hEq]
      exact hx
    have hmajorB : ∀ᵐ τ ∂μR, ∀ᵐ x ∂μD,
        (Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ)) (x,τ)) ≤
          ((vB τ).scalarLp : PParabolic.Space n → ℝ) x := by
      filter_upwards [hnonnegBtime,hmajor,hBcut] with τ hnonnegτ hmajorτ hBτ
      have hcutOne : ∀ x, (x,τ) ∈ K →
          PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ = 1 := by
        intro x hx
        exact hplateau R hRplateau' τ ⟨(x,τ),hx,rfl⟩
      filter_upwards [hnonnegτ,hmajorτ] with x hx hmaj
      by_cases hxK : (x,τ) ∈ K
      · have hval : (vB τ).scalarLp = (v τ).scalarLp := by
          calc
            (vB τ).scalarLp = (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • v τ).scalarLp := by
              rw [hBτ]
            _ = PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • (v τ).scalarLp :=
              PParabolic.FunctionSpaces.DirichletSpace.scalarLp_smul _ _
            _ = (v τ).scalarLp := by rw [hcutOne x hxK, one_smul]
        have hMaj' : (1 : ℝ) ≤ ((v τ).scalarLp : PParabolic.Space n → ℝ) x := by
          simpa [hxK] using hmaj
        simpa [Set.indicator_of_mem hxK,hval] using hMaj'
      · have hχzero : Set.indicator K (fun _ : PParabolic.Space n × ℝ => (1 : ℝ))
            (x,τ) = 0 := by simp [hxK]
        simpa [hχzero] using hx
    have hfloorAll :=
      PParabolic.Internal.TierC.ExistsVariationalCapacityComparison.continuation_box_slice_floor_le_time_smoothed_value hn p hp2 D b
        (min a c - 1) (max a c + 1)
        lo hi s t K vB ε f r hbox htime hK hKsub htimeInsideWide
        hmajorB hnonnegB hrJoint hrRepresentScalar hrIntegrable hFubiniScalar
    have hfloor : ∀ i τ, ∀ᵐ x ∂μD,
        (Set.Icc (lo i) (hi i)).indicator (fun _ => (1 : ℝ)) x *
          (∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
            (ε k) σ * (Set.Icc (s i) (t i)).indicator (fun _ => (1 : ℝ)) (τ-σ)) ≤
          ((f k τ).scalarLp : PParabolic.Space n → ℝ) x := by
      intro i τ
      simpa [μD] using hfloorAll k i τ
    have hmass : ∃ δ' > 0, ∀ (δ : {e : ℝ // 0 < e}), δ.val < δ' →
        ∀ i x τ, x ∈ Set.Icc (lo i) (hi i) → τ ∈ Set.Icc (s i) (t i) →
          (8 : ℝ) ^ (-(n : ℤ)) / 2 ≤
            (∫ σ, PParabolic.FunctionSpaces.Internal.Evolution.timeKernel
              (ε k) σ * (Set.Icc (s i) (t i)).indicator (fun _ => (1 : ℝ)) (τ-σ)) *
            (∫ y, PParabolic.Analysis.Internal.SpatialLpMollification.kernel n δ y *
              (Set.Icc (lo i) (hi i)).indicator (fun _ => (1 : ℝ)) (x-y)) := by
      refine ⟨δ₀,hδ₀,?_⟩
      intro δ hδ i x τ hx hτ
      exact hmassAll (ε k).val δ.val (ε k).property hkε δ.property hδ
        i x τ hx hτ
    obtain ⟨Q,Z,H,hQcd,hQc,hQsupport,hQnonneg,hQfloor,
      hZcont,hHcont,hZrep,hHrep,hZmem,hHmem,hclose⟩ :=
      PParabolic.Internal.TierC.ExistsVariationalCapacityComparison.exists_continuation_smooth_majorant_with_floor_and_ray_cost_bound hn p hp2 D b lo hi s t K
        hbox htime hK hKcompact hKsub (ε k) (f k) (hfsmooth k).1
        (hfsmooth k).2 (fun τ => hfnonneg k τ) hfloor hmass η hη

    let scale : ℝ := 2 * (8 : ℝ) ^ n
    let w : PParabolic.Space n × ℝ → ℝ := fun z => scale * Q z
    let Zscale : ℝ → X := fun τ => scale • Z τ
    let Hscale : ℝ → StrongDual ℝ X := fun τ => scale • H τ
    have hscalepos : 0 < scale := by dsimp [scale]; positivity
    have hscaleone : 1 ≤ scale := by
      dsimp [scale]
      have hpow : 1 ≤ (8 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      nlinarith
    have hwscale : w = scale • Q := by
      funext z
      simp [w, smul_eq_mul]
    have hw : ContDiff ℝ (∞ : ℕ∞ω) w := by
      change ContDiff ℝ (∞ : ℕ∞ω) (fun z => scale * Q z)
      exact hQcd.const_smul scale
    have hcw : HasCompactSupport w := by
      apply hQc.mono'
      intro z hz
      apply subset_tsupport Q
      apply Function.mem_support.mpr
      change scale * Q z ≠ 0 at hz
      intro hzero
      apply hz
      rw [hzero]
      ring
    have hwsupport : tsupport w ⊆ D.carrier ×ˢ (Set.univ : Set ℝ) := by
      have hts : tsupport w ⊆ tsupport Q := by
        change tsupport (fun z => scale * Q z) ⊆ tsupport Q
        exact tsupport_smul_subset_right (fun _ : PParabolic.Space n × ℝ => scale) Q
      exact hts.trans hQsupport
    have hscaleFloor : scale * ((8 : ℝ) ^ (-(n : ℤ)) / 2) = 1 := by
      have hpow : (8 : ℝ) ^ (-(n : ℤ)) = ((8 : ℝ) ^ n)⁻¹ := by
        norm_num [zpow_neg, zpow_natCast, one_div]
      rw [hpow]
      dsimp [scale]
      have hnonzero : (8 : ℝ) ^ n ≠ 0 := (pow_pos (by norm_num) _).ne'
      field_simp
    have hwNonneg : ∀ z, 0 ≤ w z := by
      intro z
      exact mul_nonneg hscalepos.le (hQnonneg z)
    have hwFloor : ∀ z ∈ K, 1 ≤ w z := by
      intro z hz
      have hmul := mul_le_mul_of_nonneg_left (hQfloor z hz) hscalepos.le
      change 1 ≤ scale * Q z
      rw [← hscaleFloor]
      exact hmul
    have hZscalecont : Continuous Zscale := by
      change Continuous (fun τ : ℝ => scale • Z τ)
      exact hZcont.const_smul scale
    have hHscalecont : Continuous Hscale := by
      change Continuous (fun τ : ℝ => scale • H τ)
      exact hHcont.const_smul scale
    have hZscalemem : MemLp Zscale p.q μR := by
      change MemLp (fun τ : ℝ => scale • Z τ) p.q μR
      exact hZmem.const_smul scale
    have hHscalemem : MemLp Hscale p.dual.q μR := by
      change MemLp (fun τ : ℝ => scale • H τ) p.dual.q μR
      exact hHmem.const_smul scale
    have hZscalerep : ∀ τ, (Zscale τ).scalarLp =ᵐ[μD] (fun x => w (x,τ)) := by
      intro τ
      rw [PParabolic.FunctionSpaces.DirichletSpace.scalarLp_smul]
      filter_upwards [Lp.coeFn_smul scale ((Z τ).scalarLp), hZrep τ] with x hsmul hx
      calc
        ((scale • (Z τ).scalarLp : Lp ℝ p.q μD) :
            PParabolic.Space n → ℝ) x = scale * ((Z τ).scalarLp :
              PParabolic.Space n → ℝ) x := by simpa [smul_eq_mul] using hsmul
        _ = scale * Q (x,τ) := by rw [hx]
        _ = w (x,τ) := rfl
    have htimeDerivScale (z : PParabolic.Space n × ℝ) :
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w z =
          scale * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Q z := by
      change (fderiv ℝ (fun y => scale * Q y) z) (0,1) =
        scale * (fderiv ℝ Q z) (0,1)
      have hfun : (fun y => scale * Q y) = scale • Q := by
        funext y
        simp [smul_eq_mul]
      rw [hfun, fderiv_const_smul_field]
      rfl
    have hHscalerep : ∀ τ (ξ : X), Hscale τ ξ =
        ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w (x,τ) *
          ((ξ.scalarLp : PParabolic.Space n → ℝ) x) ∂μD := by
      intro τ ξ
      calc
        Hscale τ ξ = scale * H τ ξ := by simp [Hscale]
        _ = scale * (∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Q
            (x,τ) * ((ξ.scalarLp : PParabolic.Space n → ℝ) x) ∂μD) := by
              rw [hHrep τ ξ]
        _ = ∫ x, scale * (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Q
              (x,τ) * ((ξ.scalarLp : PParabolic.Space n → ℝ) x)) ∂μD := by
              rw [← integral_const_mul]
        _ = ∫ x, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w
              (x,τ) * ((ξ.scalarLp : PParabolic.Space n → ℝ) x) ∂μD := by
              apply integral_congr_ae
              exact Filter.Eventually.of_forall fun x => by
                calc
                  scale * (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Q
                    (x,τ) * ((ξ.scalarLp : PParabolic.Space n → ℝ) x)) =
                      (scale * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative Q
                        (x,τ)) * ((ξ.scalarLp : PParabolic.Space n → ℝ) x) := by ring
                  _ = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative w
                        (x,τ) * ((ξ.scalarLp : PParabolic.Space n → ℝ) x) := by
                    rw [htimeDerivScale]
    obtain ⟨A,hAprofiles,hAnorm,hApower,hAsign,hAint⟩ :=
      PParabolic.Capacity.Internal.Capacity.exists_smooth_ray_source_action_with_dual_norm hn p hp2 D b w hw hcw hwsupport
    have hAnormRay : ENNReal.ofReal ‖A‖ =
        ⨆ ψ : {φ : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) φ ∧ HasCompactSupport φ ∧
          tsupport φ ⊆ D.carrier ×ˢ Set.Ioi b ∧
          (∫⁻ z in D.carrier ×ˢ Set.Ioi b,
            ENNReal.ofReal
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ z‖ ^ p.val
              ∂(volume.prod volume)) ≤ 1},
          ENNReal.ofReal |∫ z in D.carrier ×ˢ Set.Ioi b,
            w z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val z
            ∂(volume.prod volume)| := by
      simpa only [PParabolic.GeneralReference.continuation,
        Measure.volume_eq_prod] using hAnorm
    have hRayCost := PParabolic.FunctionSpaces.Evolution.continuation_dual_cost_le_of_smooth_slices
      hn p hp2 D b w Zscale Hscale hZscalemem hHscalemem A hw hcw hwsupport
      hZscalecont hHscalecont hZscalerep hHscalerep hAnormRay
    let μA := PParabolic.FunctionSpaces.Evolution.rayVolume b
    have hμA_le : μA ≤ volume.restrict (Set.Ioi a) := by
      change volume.restrict (Set.Ioi b) ≤ volume.restrict (Set.Ioi a)
      exact Measure.restrict_mono
        (Ioi_subset_Ioi (by dsimp [a]; linarith)) le_rfl
    have hFmem : MemLp (f k) p.q μA := by
      have hfull : MemLp (f k) p.q volume :=
        (hfsmooth k).1.continuous.memLp_of_hasCompactSupport (hfsmooth k).2
      exact hfull.mono_measure Measure.restrict_le_self
    have hVBmem : MemLp (vB : ℝ → X) p.q μA :=
      hvBmem.mono_measure Measure.restrict_le_self
    have hJderivMem : MemLp (fun τ : ℝ => j (deriv (f k) τ))
        p.dual.q μA := by
      have hfderivC : Continuous (deriv (f k)) :=
        (hfsmooth k).1.continuous_deriv (by simp)
      have hfderivCompact : HasCompactSupport (deriv (f k)) := by
        change HasCompactSupport (fun τ => fderiv ℝ (f k) τ (1 : ℝ))
        exact (hfsmooth k).2.fderiv_apply ℝ 1
      have hjderivC : Continuous (fun τ : ℝ => j (deriv (f k) τ)) :=
        j.continuous.comp hfderivC
      have hjderivCompact : HasCompactSupport (fun τ : ℝ => j (deriv (f k) τ)) := by
        apply hfderivCompact.mono'
        intro τ hτ
        apply subset_tsupport (deriv (f k))
        apply Function.mem_support.mpr
        intro hzero
        apply hτ
        simp [hzero]
      have hfull : MemLp (fun τ : ℝ => j (deriv (f k) τ)) p.dual.q volume :=
        hjderivC.memLp_of_hasCompactSupport hjderivCompact
      exact hfull.mono_measure Measure.restrict_le_self
    have hZclose : (eLpNorm (fun τ => Z τ - f k τ) p.q μA).toReal =
        ‖(hZmem.toLp Z) - (hFmem.toLp (f k))‖ := by
      exact cutoff_assembly_psm_norm_toLp_sub hZmem hFmem
    have hHclose : (eLpNorm (fun τ => H τ - j (deriv (f k) τ))
        p.dual.q μA).toReal =
          ‖hHmem.toLp H - hJderivMem.toLp (fun τ => j (deriv (f k) τ))‖ := by
      exact cutoff_assembly_psm_norm_toLp_sub hHmem hJderivMem
    have hZerr_lt : (eLpNorm (fun τ => Z τ - f k τ) p.q μA).toReal < η := by
      have hleft : 0 ≤ (eLpNorm (fun τ => Z τ - f k τ) p.q μA).toReal := ENNReal.toReal_nonneg
      exact lt_of_le_of_lt (le_add_of_nonneg_right ENNReal.toReal_nonneg) hclose
    have hHerr_lt : (eLpNorm (fun τ => H τ - j (deriv (f k) τ))
        p.dual.q μA).toReal < η := by
      have hclose' := add_comm
        ((eLpNorm (fun τ => Z τ - f k τ) p.q μA).toReal)
        ((eLpNorm (fun τ => H τ - j (deriv (f k) τ)) p.dual.q μA).toReal) ▸ hclose
      exact lt_of_le_of_lt (le_add_of_nonneg_right ENNReal.toReal_nonneg) hclose'

    let Zlp := hZmem.toLp Z
    let Flp := hFmem.toLp (f k)
    let VBlp := hVBmem.toLp (vB : ℝ → X)
    let Vlp := hv.toLp v
    have hvalueCutAE : (fun τ => vB τ - v τ) =ᵐ[μA]
        (fun τ => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • v τ - v τ) := by
      filter_upwards [hBcut] with τ hτ
      simp [hτ]
    have hvalueCutNorm : (eLpNorm (fun τ => vB τ - v τ) p.q μA).toReal < η := by
      rw [eLpNorm_congr_ae hvalueCutAE]
      exact cutoff_assembly_psm_toReal_lt hcutV hη.le
    have hvalueConvolutionMono :
        eLpNorm (fun τ => f k τ - vB τ) p.q μA ≤
          eLpNorm (fun τ => f k τ - vB τ) p.q (volume.restrict (Set.Ioi a)) :=
      eLpNorm_mono_measure _ hμA_le
    have hvalueConvolutionFinite :
        eLpNorm (fun τ => f k τ - vB τ) p.q μA < (⊤ : ℝ≥0∞) :=
      lt_of_le_of_lt hvalueConvolutionMono
        (lt_trans hkvalue ENNReal.ofReal_lt_top)
    have hvalueConvolutionUpperFinite :
        eLpNorm (fun τ => f k τ - vB τ) p.q
          (volume.restrict (Set.Ioi a)) < (⊤ : ℝ≥0∞) :=
      lt_trans hkvalue ENNReal.ofReal_lt_top
    have hvalueConvolutionNorm :
        (eLpNorm (fun τ => f k τ - vB τ) p.q μA).toReal < η := by
      calc
        _ ≤ (eLpNorm (fun τ => f k τ - vB τ) p.q
          (volume.restrict (Set.Ioi a))).toReal :=
            ENNReal.toReal_mono hvalueConvolutionUpperFinite.ne hvalueConvolutionMono
        _ < η := cutoff_assembly_psm_toReal_lt hkvalue hη.le
    have hconvValueNorm : ‖Flp - VBlp‖ < η := by
      rw [← cutoff_assembly_psm_norm_toLp_sub hFmem hVBmem]
      exact hvalueConvolutionNorm
    have hcutValueNorm : ‖VBlp - Vlp‖ < η := by
      rw [← cutoff_assembly_psm_norm_toLp_sub hVBmem hv]
      exact hvalueCutNorm
    have hspatialValueNorm : ‖Zlp - Flp‖ < η := by
      rw [← hZclose]
      exact hZerr_lt
    have hZnorm : ‖Zlp‖ ≤ ‖Vlp‖ + 3 * η := by
      calc
        ‖Zlp‖ = ‖(Zlp - Flp) + (Flp - VBlp) + (VBlp - Vlp) + Vlp‖ := by
          congr 1; abel
        _ ≤ ‖Zlp - Flp‖ + ‖Flp - VBlp‖ +
              ‖VBlp - Vlp‖ + ‖Vlp‖ :=
          cutoff_assembly_psm_norm_four_add_le (Zlp - Flp) (Flp - VBlp) (VBlp - Vlp) Vlp
        _ ≤ ‖Vlp‖ + 3 * η := by
          linarith only [hspatialValueNorm, hconvValueNorm, hcutValueNorm]

    have hcutFamily := hderivFamily R hR
    rcases hcutFamily with ⟨hcutFamilyEq,hcutVmem,hcutDmem,hcutJmem,_⟩
    let dBfun : ℝ → StrongDual ℝ X := dB
    let dfun : ℝ → StrongDual ℝ X := d
    let dCutValue : ℝ → StrongDual ℝ X := fun τ =>
      PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • d τ
    let dCutDeriv : ℝ → StrongDual ℝ X := fun τ =>
      deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) τ • j (v τ)
    have hdualCutAE : (fun τ => dBfun τ - dfun τ) =ᵐ[μA]
        (fun τ => (dCutValue τ - dfun τ) + dCutDeriv τ) := by
      filter_upwards [hDcut] with τ hτ
      dsimp [dBfun,dfun,dCutValue,dCutDeriv] at *
      rw [hτ]
      abel
    have hcutDmemSub : MemLp (fun τ : ℝ => dCutValue τ - dfun τ)
        p.dual.q μA := hcutDmem.sub hd
    have hcutDmeas : AEStronglyMeasurable
        (fun τ : ℝ => dCutValue τ - dfun τ) μA := hcutDmemSub.aestronglyMeasurable
    have hcutJmeas : AEStronglyMeasurable dCutDeriv μA :=
      hcutJmem.aestronglyMeasurable
    have hdualSumBound : eLpNorm
        (fun τ => (dCutValue τ - dfun τ) + dCutDeriv τ) p.dual.q μA ≤
          eLpNorm (fun τ => dCutValue τ - dfun τ) p.dual.q μA +
            eLpNorm dCutDeriv p.dual.q μA := by
      change eLpNorm ((fun τ : ℝ => dCutValue τ - dfun τ) + dCutDeriv)
        p.dual.q μA ≤ _
      exact eLpNorm_add_le (f := fun τ : ℝ => dCutValue τ - dfun τ)
        (g := dCutDeriv) hcutDmeas hcutJmeas p.dual.q_one_lt.le
    have hdualSumFinite :
        eLpNorm (fun τ => dCutValue τ - dfun τ) p.dual.q μA +
          eLpNorm dCutDeriv p.dual.q μA ≠ (⊤ : ℝ≥0∞) :=
      ENNReal.add_ne_top.mpr
        ⟨hcutDmemSub.eLpNorm_ne_top,hcutJmem.eLpNorm_ne_top⟩
    have hcutDetaEq : (fun τ => dCutValue τ - dfun τ) =ᵐ[μA]
        (fun τ => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R τ • d τ - d τ) := by
      filter_upwards [] with τ
      simp [dCutValue, dfun]
    have hcutDeta : eLpNorm (fun τ => dCutValue τ - dfun τ) p.dual.q μA <
        ENNReal.ofReal (η / 2) := by
      rw [eLpNorm_congr_ae hcutDetaEq]
      exact hcutD
    have hcutJetaEq : dCutDeriv =ᵐ[μA]
        (fun τ => deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) τ • j (v τ)) := by
      filter_upwards [] with τ
      simp [dCutDeriv]
    have hcutJeta : eLpNorm dCutDeriv p.dual.q μA < ENNReal.ofReal (η / 2) := by
      rw [eLpNorm_congr_ae hcutJetaEq]
      exact hcutJ
    have hdualSumReal :
        (eLpNorm (fun τ => dCutValue τ - dfun τ) p.dual.q μA +
          eLpNorm dCutDeriv p.dual.q μA).toReal < η := by
      rw [ENNReal.toReal_add hcutDmemSub.eLpNorm_ne_top
        hcutJmem.eLpNorm_ne_top]
      have hfirst := cutoff_assembly_psm_toReal_lt hcutDeta (by positivity : 0 ≤ η / 2)
      have hsecond := cutoff_assembly_psm_toReal_lt hcutJeta (by positivity : 0 ≤ η / 2)
      linarith
    have hdualCutReal :
        (eLpNorm (fun τ => dBfun τ - dfun τ) p.dual.q μA).toReal < η := by
      have hsumTop :
          eLpNorm (fun τ => dCutValue τ - dfun τ) p.dual.q μA +
            eLpNorm dCutDeriv p.dual.q μA < (⊤ : ℝ≥0∞) :=
        lt_top_iff_ne_top.mpr hdualSumFinite
      have hfinite : eLpNorm (fun τ => dBfun τ - dfun τ) p.dual.q μA <
          (⊤ : ℝ≥0∞) := by
        calc
          _ = eLpNorm (fun τ => (dCutValue τ - dfun τ) + dCutDeriv τ)
              p.dual.q μA := eLpNorm_congr_ae hdualCutAE
          _ ≤ eLpNorm (fun τ => dCutValue τ - dfun τ) p.dual.q μA +
              eLpNorm dCutDeriv p.dual.q μA := hdualSumBound
          _ < (⊤ : ℝ≥0∞) := hsumTop
      calc
        _ = (eLpNorm (fun τ => (dCutValue τ - dfun τ) + dCutDeriv τ)
          p.dual.q μA).toReal :=
            congrArg ENNReal.toReal (eLpNorm_congr_ae hdualCutAE)
        _ ≤ (eLpNorm (fun τ => dCutValue τ - dfun τ) p.dual.q μA +
            eLpNorm dCutDeriv p.dual.q μA).toReal :=
              ENNReal.toReal_mono hdualSumFinite hdualSumBound
        _ < η := hdualSumReal
    have hdBmem : MemLp dBfun p.dual.q μA :=
      hdBmem.mono_measure Measure.restrict_le_self
    have hdualCutMemSub : MemLp (fun τ : ℝ => dBfun τ - dfun τ)
        p.dual.q μA := hdBmem.sub hd
    have hdualCutNorm : ‖hdBmem.toLp dBfun - hd.toLp dfun‖ < η := by
      rw [← cutoff_assembly_psm_norm_toLp_sub hdBmem hd]
      exact hdualCutReal
    have hdualConvolutionMono :
        eLpNorm (fun τ => j (deriv (f k) τ) - dBfun τ) p.dual.q μA ≤
          eLpNorm (fun τ => j (deriv (f k) τ) - dBfun τ) p.dual.q
            (volume.restrict (Set.Ioi a)) :=
      eLpNorm_mono_measure _ hμA_le
    have hdualConvolutionReal :
        (eLpNorm (fun τ => j (deriv (f k) τ) - dBfun τ) p.dual.q μA).toReal < η := by
      have hdualConvolutionUpperFinite :
          eLpNorm (fun τ => j (deriv (f k) τ) - dBfun τ) p.dual.q
            (volume.restrict (Set.Ioi a)) < (⊤ : ℝ≥0∞) :=
        lt_trans hkdual ENNReal.ofReal_lt_top
      calc
        _ ≤ (eLpNorm (fun τ => j (deriv (f k) τ) - dBfun τ) p.dual.q
          (volume.restrict (Set.Ioi a))).toReal :=
            ENNReal.toReal_mono hdualConvolutionUpperFinite.ne hdualConvolutionMono
        _ < η := cutoff_assembly_psm_toReal_lt hkdual hη.le
    have hdualConvolutionNorm :
        ‖hJderivMem.toLp (fun τ => j (deriv (f k) τ)) - hdBmem.toLp dBfun‖ < η := by
      rw [← cutoff_assembly_psm_norm_toLp_sub hJderivMem hdBmem]
      exact hdualConvolutionReal
    have hspatialDualNorm :
        ‖hHmem.toLp H - hJderivMem.toLp (fun τ => j (deriv (f k) τ))‖ < η := by
      rw [← hHclose]
      exact hHerr_lt
    have hdLp_eq : hd.toLp dfun = d := by
      rw [Lp.toLp_coeFn d hd]
    have hHnorm : ‖hHmem.toLp H‖ ≤ ‖L‖ + 3 * η := by
      calc
        ‖hHmem.toLp H‖ =
            ‖(hHmem.toLp H - hJderivMem.toLp (fun τ => j (deriv (f k) τ))) +
              (hJderivMem.toLp (fun τ => j (deriv (f k) τ)) - hdBmem.toLp dBfun) +
              (hdBmem.toLp dBfun - hd.toLp dfun) + hd.toLp dfun‖ := by
          congr 1; abel
        _ ≤ ‖hHmem.toLp H - hJderivMem.toLp (fun τ => j (deriv (f k) τ))‖ +
              ‖hJderivMem.toLp (fun τ => j (deriv (f k) τ)) - hdBmem.toLp dBfun‖ +
              ‖hdBmem.toLp dBfun - hd.toLp dfun‖ + ‖hd.toLp dfun‖ := by
          calc
            _ ≤ ‖(hHmem.toLp H - hJderivMem.toLp (fun τ => j (deriv (f k) τ))) +
                  (hJderivMem.toLp (fun τ => j (deriv (f k) τ)) - hdBmem.toLp dBfun) +
                  (hdBmem.toLp dBfun - hd.toLp dfun)‖ + ‖hd.toLp dfun‖ := norm_add_le _ _
            _ ≤ (‖hHmem.toLp H - hJderivMem.toLp (fun τ => j (deriv (f k) τ))‖ +
                  ‖hJderivMem.toLp (fun τ => j (deriv (f k) τ)) - hdBmem.toLp dBfun‖ +
                  ‖hdBmem.toLp dBfun - hd.toLp dfun‖) + ‖hd.toLp dfun‖ :=
              add_le_add_left
                (cutoff_assembly_psm_norm_three_add_le
                  (hHmem.toLp H - hJderivMem.toLp (fun τ => j (deriv (f k) τ)))
                  (hJderivMem.toLp (fun τ => j (deriv (f k) τ)) - hdBmem.toLp dBfun)
                  (hdBmem.toLp dBfun - hd.toLp dfun)) ‖hd.toLp dfun‖
            _ = _ := by ring
        _ ≤ ‖L‖ + 3 * η := by
          have hthree :
              ‖hHmem.toLp H - hJderivMem.toLp (fun τ => j (deriv (f k) τ))‖ +
                ‖hJderivMem.toLp (fun τ => j (deriv (f k) τ)) - hdBmem.toLp dBfun‖ +
                ‖hdBmem.toLp dBfun - hd.toLp dfun‖ ≤ 3 * η := by
            linarith only [hspatialDualNorm,hdualConvolutionNorm,hdualCutNorm]
          calc
            _ = (‖hHmem.toLp H - hJderivMem.toLp (fun τ => j (deriv (f k) τ))‖ +
                  ‖hJderivMem.toLp (fun τ => j (deriv (f k) τ)) - hdBmem.toLp dBfun‖ +
                  ‖hdBmem.toLp dBfun - hd.toLp dfun‖) + ‖L‖ := by
                rw [hdLp_eq,hdnorm]
            _ ≤ 3 * η + ‖L‖ := add_le_add_left hthree _
            _ = ‖L‖ + 3 * η := by ring
    have hbaseCost : ‖Zlp‖ ^ p.val + ‖hHmem.toLp H‖ ^ p.dual.val ≤ 2 * E := by
      have hzpow : ‖Zlp‖ ^ p.val ≤ (‖hv.toLp v‖ + 3 * η) ^ p.val :=
        Real.rpow_le_rpow (norm_nonneg Zlp) hZnorm p.pos.le
      have hHpow : ‖hHmem.toLp H‖ ^ p.dual.val ≤
          (‖L‖ + 3 * η) ^ p.dual.val :=
        Real.rpow_le_rpow (norm_nonneg _) hHnorm p.dual.pos.le
      have hupper : ‖Zlp‖ ^ p.val + ‖hHmem.toLp H‖ ^ p.dual.val ≤ costAt η := by
        dsimp [costAt]
        exact add_le_add hzpow hHpow
      exact hupper.trans hηcost.le
    have hscaledCost := cutoff_assembly_psm_scaled_cost p hp2 scale ‖Zlp‖
      ‖hHmem.toLp H‖ E hscaleone (norm_nonneg _) (norm_nonneg _) hbaseCost
    have hZscaleclass : hZscalemem.toLp Zscale = scale • Zlp := by
      change hZscalemem.toLp (fun τ => scale • Z τ) = scale • hZmem.toLp Z
      exact MemLp.toLp_const_smul scale hZmem
    have hHscaleclass : hHscalemem.toLp Hscale = scale • hHmem.toLp H := by
      change hHscalemem.toLp (fun τ => scale • H τ) = scale • hHmem.toLp H
      exact MemLp.toLp_const_smul scale hHmem
    have hZscalenorm : ‖hZscalemem.toLp Zscale‖ = scale * ‖Zlp‖ := by
      rw [hZscaleclass,norm_smul,Real.norm_eq_abs,abs_of_pos hscalepos]
    have hHscalenorm : ‖hHscalemem.toLp Hscale‖ = scale * ‖hHmem.toLp H‖ := by
      rw [hHscaleclass,norm_smul,Real.norm_eq_abs,abs_of_pos hscalepos]
    have hcostFinal :
        (∫ z in D.carrier ×ˢ Set.Ioi b,
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient w z‖ ^ p.val
          ∂(volume.prod volume)) + ‖A‖ ^ p.dual.val ≤ 2 * scale ^ p.val * E := by
      calc
        _ = ‖hZscalemem.toLp Zscale‖ ^ p.val + ‖A‖ ^ p.dual.val := by
          exact congrArg (fun x : ℝ => x + ‖A‖ ^ p.dual.val) hRayCost.2.1
        _ ≤ ‖hZscalemem.toLp Zscale‖ ^ p.val +
            ‖hHscalemem.toLp Hscale‖ ^ p.dual.val := by
          apply add_le_add_right
          exact Real.rpow_le_rpow (norm_nonneg A) hRayCost.2.2 p.dual.pos.le
        _ = (scale * ‖Zlp‖) ^ p.val +
            (scale * ‖hHmem.toLp H‖) ^ p.dual.val := by rw [hZscalenorm,hHscalenorm]
        _ ≤ 2 * scale ^ p.val * E := hscaledCost
    have hterminalStrip : ∀ᵐ τ ∂(volume.restrict (Set.Ioo (b + 2 * R) T)),
        vT τ = 0 ∧ dT τ = 0 := by
      apply (ae_restrict_iff' measurableSet_Ioo).2
      filter_upwards [hzeroB] with τ hzero hτ
      have hnot : τ ∉ Set.Icc (b - 2 * R) (b + 2 * R) := by
        intro hτI
        linarith [hτ.1, hτI.2]
      have hzero' := hzero hnot
      have hbt : ¬ τ < b := not_lt_of_ge (le_of_lt (by linarith [hR, hτ.1]))
      have hV : vB τ = vT τ := by
        rw [hvBdef]
        simp [hbt]
      have hD : dB τ = dT τ := by
        rw [hdBdef]
        simp [hbt]
      simpa [hV, hD] using hzero'
    have hvalueRayError : eLpNorm (fun τ => f k τ - vB τ) p.q μA <
        ENNReal.ofReal η := lt_of_le_of_lt hvalueConvolutionMono hkvalue
    have hdualRayError : eLpNorm (fun τ => j (deriv (f k) τ) - dB τ)
        p.dual.q μA < ENNReal.ofReal η := lt_of_le_of_lt hdualConvolutionMono hkdual
    have hPipeline : Nonempty
        (ContinuationMajorantWitness (m := m)
          hn p hp2 D b K v hv L w A) := by
      refine ⟨{
        density := d
        density_pairing := hpair
        density_norm := hdnorm
        radius := R
        radius_pos := hR
        plateau_radius := Rplateau
        plateau_radius_pos := hRplateau
        radius_after_plateau := hRplateau'
        tolerance := η
        tolerance_pos := hη
        value_family := vR
        dual_family := dR
        value_formula := hvR
        dual_formula := hderivFamily
        value_family_limit := hvalueFamilyLimit
        dual_family_limit := hdualFamilyLimitDensity
        compact_agreement := ?_
        selected_value_cutoff_error := hcutV
        selected_dual_cutoff_error := hcutD
        selected_derivative_cutoff_error := hcutJ
        value_ray_limit := hcutValue
        dual_value_ray_limit := hcutDualValueLimit
        exact_dual_ray_limit := hExactDualLimit
        derivative_strip_limit := hcutDeriv
        derivative_strip_bound := ⟨Cstrip,hCstrip,hstripBound⟩
        terminal := T
        terminal_after_cutoff := htop
        terminal_value := vT
        terminal_dual := dT
        terminal_value_agrees := hvTray
        terminal_dual_agrees := hdTray
        terminal_value_norm := hvNorm
        terminal_dual_norm := hdNorm
        terminal_zero_strip := hterminalStrip
        bottom_value := vB
        bottom_dual := dB
        bottom_value_reflection := hvBdef
        bottom_dual_reflection := hdBdef
        bottom_value_memLp := hvBmem
        bottom_dual_memLp := hdBmemFull
        bottom_value_nonnegative := hnonnegB
        bottom_zero_outside := hzeroB
        bottom_agrees_on_ray := hRayEq
        bottom_value_reflection_integral := hvBnorm
        bottom_dual_reflection_integral := hdBnorm
        bottom_weak_derivative := hweakB
        epsilon := ε
        epsilon_limit := hε
        convolution := f
        convolution_formula := hconv
        convolution_smooth := hfsmooth
        convolution_derivative := hfderiv
        convolution_nonnegative := hfnonneg
        convolution_value_limit := hvalueLimit
        convolution_dual_limit := hdualLimit
        selected_index := k
        selected_value_error := hvalueRayError
        selected_dual_error := hdualRayError
        final_spatial_link := ?_ }⟩
      · intro R' hR' z hz
        exact hplateau R' hR' z.2 ⟨z,hz,rfl⟩
      · right
        refine ⟨Q,Z,H,hQcd,hQc,hQsupport,hQnonneg,?_,?_,hZcont,hHcont,
          hZrep,hHrep,hZmem,hHmem,hclose,Zscale,Hscale,hZscalemem,
          hHscalemem,hZscalerep,hHscalerep,hRayCost.1,hRayCost.2.1,hRayCost.2.2⟩
        · intro z hz
          simpa [w,scale] using hwFloor z hz
        · calc
            w = scale • Q := hwscale
            _ = (fun z => (2 * (8 : ℝ) ^ n) * Q z) := by
              funext z
              simp [scale, smul_eq_mul]
    refine ⟨w,hw,hcw,hwsupport,hwNonneg,hwFloor,
      ⟨A,hAprofiles,hAnorm,?_,hPipeline⟩⟩
    exact hcostFinal


end PParabolic.Internal.TierC.ExistsVariationalCapacityComparison

end
