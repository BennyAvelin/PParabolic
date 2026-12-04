/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.FunctionSpaces.Sobolev.Periodic.Periodization
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section

open MeasureTheory
open scoped ENNReal Topology

noncomputable section

namespace PParabolic.FunctionSpaces.Internal.Periodic

abbrev ValueLp (n : ℕ) (ℓ : ℝ) [Fact (0 < ℓ)] (p : Exponent) :=
  Lp ℝ p.q (torusVolume n ℓ)

abbrev GradientLp (n : ℕ) (ℓ : ℝ) [Fact (0 < ℓ)] (p : Exponent) :=
  Lp (HilbertVec n) p.q (torusVolume n ℓ)

abbrev ValueL2 (n : ℕ) (ℓ : ℝ) [Fact (0 < ℓ)] :=
  Lp ℝ 2 (torusVolume n ℓ)

abbrev GraphProduct (n : ℕ) (ℓ : ℝ) [Fact (0 < ℓ)] (p : Exponent) :=
  WithLp 1 (ValueLp n ℓ p × WithLp 1 (GradientLp n ℓ p × ValueL2 n ℓ))

def IsPeriodicWeakGradient {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (u : FlatTorus n ℓ → ℝ)
    (du : FlatTorus n ℓ → HilbertVec n) : Prop :=
  ∀ φ : FlatTorus n ℓ → ℝ, ContDiff ℝ (⊤ : ℕ∞) (φ ∘ quotient ℓ) → ∀ i : Fin n,
    (∫ z, u z * periodicGradient ℓ φ z i ∂torusVolume n ℓ) =
      -(∫ z, du z i * φ z ∂torusVolume n ℓ)

def GraphConditions {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent}
    (u : GraphProduct n ℓ p) : Prop :=
  (u.fst : FlatTorus n ℓ → ℝ) =ᵐ[torusVolume n ℓ] (u.snd.snd : FlatTorus n ℓ → ℝ) ∧
    IsPeriodicWeakGradient u.fst u.snd.fst

private theorem integrable_mul_continuous_of_memLp {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] [CompactSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {q : ℝ≥0∞} {f g : α → ℝ}
    (hq : 1 ≤ q) (hf : MemLp f q μ) (hg : Continuous g) :
    Integrable (fun x => f x * g x) μ := by
  have hf1 : MemLp f 1 μ := hf.mono_exponent hq
  have hfi : Integrable f μ := hf1.integrable le_rfl
  obtain ⟨C, hC⟩ := (isCompact_univ.image hg).isBounded.exists_norm_le
  have hbound : ∀ᵐ x ∂μ, ‖g x‖ ≤ C :=
    ae_of_all _ fun x => hC (g x) ⟨x, ⟨Set.mem_univ _, rfl⟩⟩
  simpa only [mul_comm] using hfi.bdd_mul hg.aestronglyMeasurable hbound

private theorem memLp_gradient_coordinate {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {p : Exponent} (g : GradientLp n ℓ p) (i : Fin n) :
    MemLp (fun z => g z i) p.q (torusVolume n ℓ) := by
  have hg : MemLp g p.q (torusVolume n ℓ) := Lp.memLp g
  have hmeas : AEStronglyMeasurable (fun z => g z i) (torusVolume n ℓ) := by
    fun_prop
  refine hg.norm.of_le hmeas ?_
  filter_upwards with z
  calc
    ‖g z i‖ ≤ ‖g z‖ := PiLp.norm_apply_le (g z) i
    _ = ‖‖g z‖‖ := by simp

private theorem integrable_periodic_test_pairings {n : ℕ} {ℓ : ℝ}
    [Fact (0 < ℓ)] {p : Exponent} (u : ValueLp n ℓ p) (du : GradientLp n ℓ p)
    (φ : FlatTorus n ℓ → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) (φ ∘ quotient ℓ))
    (i : Fin n) :
    Integrable (fun z => u z * periodicGradient ℓ φ z i) (torusVolume n ℓ) ∧
      Integrable (fun z => du z i * φ z) (torusVolume n ℓ) := by
  have hφcont : Continuous φ :=
    continuous_of_continuous_quotient_lift hφ.continuous
  have hgradVec : Continuous (periodicGradient ℓ φ) := continuous_periodicGradient hφ
  have hgradCoord : Continuous (fun z => periodicGradient ℓ φ z i) := by
    have heval : Continuous (fun v : HilbertVec n => v i) := by fun_prop
    exact heval.comp hgradVec
  exact ⟨integrable_mul_continuous_of_memLp Fact.out (Lp.memLp u) hgradCoord,
    integrable_mul_continuous_of_memLp Fact.out (memLp_gradient_coordinate du i) hφcont⟩

private theorem periodicWeakGradient_congr_ae {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {u v : FlatTorus n ℓ → ℝ} {du dv : FlatTorus n ℓ → HilbertVec n}
    (huv : u =ᵐ[torusVolume n ℓ] v) (hdu : du =ᵐ[torusVolume n ℓ] dv)
    (hu : IsPeriodicWeakGradient u du) : IsPeriodicWeakGradient v dv := by
  intro φ hφ i
  calc
    (∫ z, v z * periodicGradient ℓ φ z i ∂torusVolume n ℓ) =
        ∫ z, u z * periodicGradient ℓ φ z i ∂torusVolume n ℓ := by
      apply integral_congr_ae
      filter_upwards [huv] with z hz
      rw [hz]
    _ = -(∫ z, du z i * φ z ∂torusVolume n ℓ) := hu φ hφ i
    _ = -(∫ z, dv z i * φ z ∂torusVolume n ℓ) := by
      congr 1
      apply integral_congr_ae
      filter_upwards [hdu] with z hz
      have hz' := congrArg (fun w : HilbertVec n => w i) hz
      rw [hz']

private theorem periodicWeakGradient_add {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {p : Exponent} (u v : ValueLp n ℓ p) (du dv : GradientLp n ℓ p)
    (hu : IsPeriodicWeakGradient u du) (hv : IsPeriodicWeakGradient v dv) :
    IsPeriodicWeakGradient (fun z => u z + v z) (fun z => du z + dv z) := by
  intro φ hφ i
  let μ := torusVolume n ℓ
  have hpairU := integrable_periodic_test_pairings u du φ hφ i
  have hpairV := integrable_periodic_test_pairings v dv φ hφ i
  calc
    (∫ z, (u z + v z) * periodicGradient ℓ φ z i ∂μ) =
        (∫ z, u z * periodicGradient ℓ φ z i ∂μ) +
        ∫ z, v z * periodicGradient ℓ φ z i ∂μ := by
      calc
        _ = ∫ z, (u z * periodicGradient ℓ φ z i) +
            v z * periodicGradient ℓ φ z i ∂μ := by
          apply integral_congr_ae
          filter_upwards with z
          ring
        _ = _ := integral_add hpairU.1 hpairV.1
    _ = -(∫ z, du z i * φ z ∂μ) - (∫ z, dv z i * φ z ∂μ) := by
      rw [hu φ hφ i, hv φ hφ i]
      ring
    _ = -(∫ z, (du z i + dv z i) * φ z ∂μ) := by
      have hsum :
          (∫ z, (du z i + dv z i) * φ z ∂μ) =
            (∫ z, du z i * φ z ∂μ) + ∫ z, dv z i * φ z ∂μ := by
        calc
          _ = ∫ z, (du z i * φ z) + (dv z i * φ z) ∂μ := by
            apply integral_congr_ae
            filter_upwards with z
            ring
          _ = _ := integral_add hpairU.2 hpairV.2
      rw [hsum]
      ring

private theorem periodicWeakGradient_smul {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)]
    {p : Exponent} (a : ℝ) (u : ValueLp n ℓ p) (du : GradientLp n ℓ p)
    (hu : IsPeriodicWeakGradient u du) :
    IsPeriodicWeakGradient (fun z => a * u z) (fun z => a • du z) := by
  intro φ hφ i
  let μ := torusVolume n ℓ
  have hpair := integrable_periodic_test_pairings u du φ hφ i
  calc
    (∫ z, (a * u z) * periodicGradient ℓ φ z i ∂μ) =
        a * ∫ z, u z * periodicGradient ℓ φ z i ∂μ := by
      calc
        _ = ∫ z, a * (u z * periodicGradient ℓ φ z i) ∂μ := by
          apply integral_congr_ae
          filter_upwards with z
          ring
        _ = a * ∫ z, u z * periodicGradient ℓ φ z i ∂μ := integral_const_mul a _
    _ = -(∫ z, (a • du z) i * φ z ∂μ) := by
      rw [hu φ hφ i]
      have hcoord (z : FlatTorus n ℓ) : (a • du z) i = a * du z i := by
        simp [PiLp.smul_apply, smul_eq_mul]
      have hmul :
          (∫ z, (a • du z) i * φ z ∂μ) = a * ∫ z, du z i * φ z ∂μ := by
        calc
          _ = ∫ z, a * (du z i * φ z) ∂μ := by
            apply integral_congr_ae
            filter_upwards with z
            rw [hcoord]
            ring
          _ = _ := integral_const_mul a _
      rw [hmul]
      ring

theorem graphConditions_linear {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] (p : Exponent) :
    GraphConditions (0 : GraphProduct n ℓ p) ∧
    (∀ u v : GraphProduct n ℓ p, GraphConditions u → GraphConditions v → GraphConditions (u + v)) ∧
    (∀ (a : ℝ) (u : GraphProduct n ℓ p), GraphConditions u → GraphConditions (a • u)) := by
  let μ := torusVolume n ℓ
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · filter_upwards with z
      simp
    · intro φ hφ i
      simp
  · intro u v hu hv
    dsimp only [GraphConditions, WithLp.add_fst, WithLp.add_snd]
    refine ⟨?_, ?_⟩
    · calc
        (u.fst + v.fst : ValueLp n ℓ p) =ᵐ[μ]
            fun z => u.fst z + v.fst z := Lp.coeFn_add _ _
        _ =ᵐ[μ] fun z => u.snd.snd z + v.snd.snd z := hu.1.add hv.1
        _ =ᵐ[μ] (u.snd.snd + v.snd.snd : ValueL2 n ℓ) := (Lp.coeFn_add _ _).symm
    ·
      have hweak := periodicWeakGradient_add u.fst v.fst u.snd.fst v.snd.fst hu.2 hv.2
      have hsumU :
          (fun z => u.fst z + v.fst z) =ᵐ[μ] (u.fst + v.fst : ValueLp n ℓ p) :=
        (Lp.coeFn_add u.fst v.fst).symm
      have hsumDu :
          (fun z => u.snd.fst z + v.snd.fst z) =ᵐ[μ]
            (u.snd.fst + v.snd.fst : GradientLp n ℓ p) :=
        (Lp.coeFn_add u.snd.fst v.snd.fst).symm
      apply periodicWeakGradient_congr_ae
        hsumU hsumDu hweak
  · intro a u hu
    dsimp only [GraphConditions, WithLp.smul_fst, WithLp.smul_snd]
    refine ⟨?_, ?_⟩
    · calc
        (a • u.fst : ValueLp n ℓ p) =ᵐ[μ] fun z => a * u.fst z := Lp.coeFn_smul _ _
        _ =ᵐ[μ] fun z => a * u.snd.snd z := by
          filter_upwards [hu.1] with z hz
          rw [hz]
        _ =ᵐ[μ] (a • u.snd.snd : ValueL2 n ℓ) := by
          filter_upwards [Lp.coeFn_smul a u.snd.snd] with z hz
          rw [hz]
          simp [smul_eq_mul]
    ·
      have hweak := periodicWeakGradient_smul a u.fst u.snd.fst hu.2
      have hsmulU : (fun z => a * u.fst z) =ᵐ[μ] (a • u.fst : ValueLp n ℓ p) := by
        filter_upwards [Lp.coeFn_smul a u.fst] with z hz
        rw [hz]
        simp [smul_eq_mul]
      have hsmulDu : (fun z => a • u.snd.fst z) =ᵐ[μ]
          (a • u.snd.fst : GradientLp n ℓ p) := by
        filter_upwards [Lp.coeFn_smul a u.snd.fst] with z hz
        rw [hz]
        rfl
      apply periodicWeakGradient_congr_ae
        hsmulU hsmulDu hweak

def graphSubmodule (n : ℕ) (ℓ : ℝ) [Fact (0 < ℓ)] (p : Exponent) :
    Submodule ℝ (GraphProduct n ℓ p) where
  carrier := {u | GraphConditions u}
  zero_mem' := (graphConditions_linear p).1
  add_mem' hu hv := (graphConditions_linear p).2.1 _ _ hu hv
  smul_mem' a _ hu := (graphConditions_linear p).2.2 a _ hu

abbrev Graph (n : ℕ) (ℓ : ℝ) [Fact (0 < ℓ)] (p : Exponent) :=
  graphSubmodule n ℓ p

abbrev value {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent} (u : Graph n ℓ p) :
    ValueLp n ℓ p := u.val.fst

abbrev gradient {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent} (u : Graph n ℓ p) :
    GradientLp n ℓ p := u.val.snd.fst

abbrev value2 {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent} (u : Graph n ℓ p) :
    ValueL2 n ℓ := u.val.snd.snd

theorem graph_norm_eq {n : ℕ} {ℓ : ℝ} [Fact (0 < ℓ)] {p : Exponent} (u : Graph n ℓ p) :
    ‖u‖ = ‖value u‖ + ‖gradient u‖ + ‖value2 u‖ := by
  change ‖u.val‖ = _
  rw [WithLp.prod_norm_eq_add (p := 1) (by norm_num),
    WithLp.prod_norm_eq_add (p := 1) (by norm_num)]
  simp [value, gradient, value2]
  ring

end PParabolic.FunctionSpaces.Internal.Periodic
