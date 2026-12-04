/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Elliptic.Explicit.SquaredRadialDatum
public import PParabolic.Elliptic.Dirichlet.AffineLoad

import PParabolic.Elliptic.Dirichlet.AffineSolutions
import PParabolic.Elliptic.Comparison.AffineLoadBounds
import PParabolic.Analysis.MeasureTheory.ContinuousAEOrder
import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.Poisson
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Positive-load and harmonic solutions for the squared datum on one component. -/

public section

noncomputable section

open MeasureTheory
open Filter
open scoped ContDiff Topology

namespace PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

/-- On a
bounded connected Lipschitz component, the squared datum has one positive
constant-load affine Sobolev solution and a matching representative continuous
on the closure with the prescribed boundary values. -/
theorem exists_positive_load_squared_datum_on_component {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (_hpn : p.val < n)
    (V : Set (PParabolic.Space n)) (hVopen : IsOpen V)
    (hVconnected : IsConnected V) (hVbounded : Bornology.IsBounded V)
    (hVlipschitz : PParabolic.Analysis.HasLipschitzBoundary V)
    (f : ℝ) (hf : 0 < f) :
    ∃ b : PParabolic.FunctionSpaces.W1pFunction V p.q,
      ∃ v : PParabolic.Space n → ℝ,
        PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p V (PParabolic.Elliptic.squaredRadialDatum (n := n)) f b ∧
        v =ᵐ[volume.restrict V] b.toFun ∧
        ContinuousOn v (closure V) ∧
        ∀ x ∈ frontier V, v x = PParabolic.Elliptic.squaredRadialDatum x := by
  rcases PParabolic.Elliptic.squared_radial_datum_spec (n := n) with ⟨_, _, _, hdatumSmooth, _, _⟩
  let c : ℝ := f ^ (1 / (p.val - 1))
  let gu : PParabolic.Space n → ℝ := fun x => PParabolic.Elliptic.squaredRadialDatum x / c
  have hc : 0 < c := by
    dsimp [c]
    exact Real.rpow_pos_of_pos hf _
  have hpminus : 0 < p.val - 1 := by linarith
  have hexp : (1 / (p.val - 1)) * (p.val - 1) = 1 := by
    field_simp [ne_of_gt hpminus]
  have hc_pow : c ^ (p.val - 1) = f := by
    dsimp [c]
    rw [← Real.rpow_mul hf.le, hexp, Real.rpow_one]
  have hconst : ContDiff ℝ (⊤ : ℕ∞) (fun _ : PParabolic.Space n => c⁻¹) :=
    contDiff_const
  have hgu_smooth : ContDiff ℝ (⊤ : ℕ∞) gu := by
    simpa [gu, div_eq_mul_inv, mul_comm] using hconst.mul hdatumSmooth
  have hthreshold : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val := by
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hn)
    have hden : 0 < (n : ℝ) + 1 := by positivity
    have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 := by
      rw [div_lt_iff₀ hden]
      linarith
    exact lt_trans hfrac hp
  have hp2 : p.val ≠ 2 := ne_of_gt hp
  obtain ⟨b₀, v₀, htrace₀, hpoisson₀, hvae₀, hcont₀, hboundary₀, _, _⟩ :=
    PParabolic.Dirichlet.Internal.Comparison.exists_continuous_poisson_solution
      hn p hthreshold hp2 V hVopen hVconnected hVbounded hVlipschitz gu hgu_smooth
  have hload₀ : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p V gu 1 b₀ := by
    refine ⟨htrace₀, ?_⟩
    intro φ
    simpa [PParabolic.Elliptic.Internal.Comparison.PoissonEquation] using
      hpoisson₀ φ
  have hdatum_scaled : (fun x => c * gu x) = PParabolic.Elliptic.squaredRadialDatum (n := n) := by
    funext x
    dsimp [gu]
    field_simp [ne_of_gt hc]
  obtain ⟨b, hb, hbval, _hbgrad⟩ :=
    PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad.exists_smul p V gu 1 b₀ hload₀ c hc
  have hb' : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p V (fun x => c * gu x) f b := by
    simpa [smul_eq_mul, hc_pow] using hb
  have hload : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p V (PParabolic.Elliptic.squaredRadialDatum (n := n)) f b := by
    rw [← hdatum_scaled]
    exact hb'
  refine ⟨b, fun x => c * v₀ x, hload, ?_, ?_, ?_⟩
  · filter_upwards [hvae₀] with x hx
    rw [hbval]
    change c * v₀ x = c * b₀.toFun x
    rw [hx]
  · exact continuousOn_const.mul hcont₀
  · intro x hx
    calc
      c * v₀ x = c * gu x := by rw [hboundary₀ x hx]
      _ = PParabolic.Elliptic.squaredRadialDatum x := by
        exact congrFun hdatum_scaled x

set_option autoImplicit false

/-- The
zero-load squared-datum solution on one bounded connected Lipschitz component
has one representative continuous on its closure with the datum on the
frontier. -/
theorem exists_squared_datum_harmonic_on_component {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    (V : Set (PParabolic.Space n)) (hVopen : IsOpen V)
    (hVconnected : IsConnected V) (hVbounded : Bornology.IsBounded V)
    (hVlipschitz : PParabolic.Analysis.HasLipschitzBoundary V) :
    ∃ b : PParabolic.FunctionSpaces.W1pFunction V p.q,
      ∃ v : PParabolic.Space n → ℝ,
        PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p V (PParabolic.Elliptic.squaredRadialDatum (n := n)) 0 b ∧
        v =ᵐ[volume.restrict V] b.toFun ∧
        ContinuousOn v (closure V) ∧
        ∀ x ∈ frontier V, v x = PParabolic.Elliptic.squaredRadialDatum x := by
  classical
  let g : PParabolic.Space n → ℝ := PParabolic.Elliptic.squaredRadialDatum
  obtain ⟨hgSum, hgNonneg, hgZero, hgSmooth, _, _⟩ := PParabolic.Elliptic.squared_radial_datum_spec (n := n)
  have hg : ContDiff ℝ ∞ g := by
    simpa [g] using hgSmooth
  obtain ⟨b₀, hb₀⟩ := PParabolic.Elliptic.Internal.Comparison.exists_has_affine_constant_load hn p hp hpn hVopen hVbounded g hg 0
  obtain ⟨C, hC, _, hequal⟩ := PParabolic.Elliptic.Internal.Comparison.exists_affine_load_difference_le hn p hp hpn
  let a : ℝ := p.val - 1
  have ha : 0 < a := by
    dsimp [a]
    linarith [p.one_lt]
  let α : ℝ := 1 / a
  let β : ℝ := p.val / ((n : ℝ) * a)
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hrlt : r < 1 := by norm_num [r]
  let f : ℕ → ℝ := fun k => r ^ ((k : ℝ) * a)
  have hfpos (k : ℕ) : 0 < f k := by
    dsimp [f]
    exact Real.rpow_pos_of_pos hr _
  have hfanti : Antitone f := by
    intro k l hkl
    dsimp [f]
    apply Real.rpow_le_rpow_of_exponent_ge hr (le_of_lt hrlt)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl) ha.le
  have hf_tendsto : Tendsto f atTop (𝓝 0) := by
    let c : ℝ := r ^ a
    have hc_nonneg : 0 ≤ c := by
      dsimp [c]
      positivity
    have hc_lt : c < 1 := by
      dsimp [c]
      exact Real.rpow_lt_one hr.le hrlt ha
    have hrewrite : f = fun k : ℕ => c ^ k := by
      funext k
      dsimp [f, c]
      rw [mul_comm, Real.rpow_mul_natCast hr.le a k]
    rw [hrewrite]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt
  have hroot (k : ℕ) : f k ^ α = r ^ k := by
    change (r ^ ((k : ℝ) * a)) ^ (1 / a) = r ^ k
    have hexp : ((k : ℝ) * a) * (1 / a) = (k : ℝ) := by
      field_simp [ne_of_gt ha]
    calc
      (r ^ ((k : ℝ) * a)) ^ (1 / a) = r ^ (((k : ℝ) * a) * (1 / a)) := by
        rw [← Real.rpow_mul hr.le]
      _ = r ^ (k : ℝ) := by rw [hexp]
      _ = r ^ k := by rw [Real.rpow_natCast]
  let M : ℝ := (volume V).toReal
  let A : ℝ := C * M ^ β
  let δ : ℕ → ℝ := fun k => A * r ^ k
  have hM : 0 ≤ M := by
    dsimp [M]
    exact ENNReal.toReal_nonneg
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg hC.le (Real.rpow_nonneg hM β)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hrlt
    simpa [δ] using hgeom.const_mul A
  have herror (k : ℕ) :
      C * |f k - 0| ^ α * M ^ β = δ k := by
    rw [sub_zero, abs_of_pos (hfpos k), hroot k]
    dsimp [δ, A]
    ring
  have herror' (k : ℕ) :
      C * |f k| ^ (1 / (p.val - 1)) *
        (volume V).toReal ^ (p.val / ((n : ℝ) * (p.val - 1))) = δ k := by
    simpa only [α, β, a, M, sub_zero, abs_of_pos (hfpos k)] using herror k
  have hsol : ∀ k : ℕ, ∃ b : PParabolic.FunctionSpaces.W1pFunction V p.q,
      ∃ v : PParabolic.Space n → ℝ,
        PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p V g (f k) b ∧
        v =ᵐ[volume.restrict V] b.toFun ∧
        ContinuousOn v (closure V) ∧
        ∀ x ∈ frontier V, v x = g x := by
    intro k
    exact exists_positive_load_squared_datum_on_component hn p hp hpn V hVopen hVconnected hVbounded
      hVlipschitz (f k) (hfpos k)
  choose b v hb hv hcont hboundary using hsol
  have hplus (k : ℕ) :
      ∀ᵐ x ∂volume.restrict V,
        (b k).toFun x - b₀.toFun x ≤ δ k := by
    have h := hequal hVopen hVbounded g hg (f k) 0 (b k) b₀ (hb k) hb₀
    have h' : ∀ᵐ x ∂volume.restrict V,
        (b k).toFun x - b₀.toFun x ≤
          C * |f k| ^ (1 / (p.val - 1)) *
            (volume V).toReal ^ (p.val / ((n : ℝ) * (p.val - 1))) := by
      simpa only [sub_zero, abs_of_pos (hfpos k)] using h.1
    rw [herror' k] at h'
    exact h'
  have hminus (k : ℕ) :
      ∀ᵐ x ∂volume.restrict V,
        b₀.toFun x - (b k).toFun x ≤ δ k := by
    have h := hequal hVopen hVbounded g hg (f k) 0 (b k) b₀ (hb k) hb₀
    have h' : ∀ᵐ x ∂volume.restrict V,
        b₀.toFun x - (b k).toFun x ≤
          C * |f k| ^ (1 / (p.val - 1)) *
            (volume V).toReal ^ (p.val / ((n : ℝ) * (p.val - 1))) := by
      simpa only [sub_zero, abs_of_pos (hfpos k)] using h.2
    rw [herror' k] at h'
    exact h'
  let w : ℕ → PParabolic.Space n → ℝ := v
  have hwcont (k : ℕ) : ContinuousOn (w k) (closure V) := hcont k
  have hwboundary (k : ℕ) (x : PParabolic.Space n) (hx : x ∈ frontier V) :
      w k x = g x := hboundary k x hx
  have hplusRep (k : ℕ) :
      ∀ᵐ x ∂volume.restrict V, w k x - b₀.toFun x ≤ δ k := by
    filter_upwards [hv k, hplus k] with x hx₁ hx₂
    calc
      w k x - b₀.toFun x = (b k).toFun x - b₀.toFun x := by
        dsimp [w]
        rw [hx₁]
      _ ≤ δ k := hx₂
  have hminusRep (k : ℕ) :
      ∀ᵐ x ∂volume.restrict V, b₀.toFun x - w k x ≤ δ k := by
    filter_upwards [hv k, hminus k] with x hx₁ hx₂
    calc
      b₀.toFun x - w k x = b₀.toFun x - (b k).toFun x := by
        dsimp [w]
        rw [hx₁]
      _ ≤ δ k := hx₂
  have hpairAE (m n' : ℕ) :
      (∀ᵐ x ∂volume.restrict V, w m x - w n' x ≤ δ m + δ n') ∧
      (∀ᵐ x ∂volume.restrict V, w n' x - w m x ≤ δ n' + δ m) := by
    constructor
    · filter_upwards [hplusRep m, hminusRep n'] with x hm hn
      linarith
    · filter_upwards [hplusRep n', hminusRep m] with x hn hm
      linarith
  have hpairV (m n' : ℕ) :
      (∀ x ∈ V, w m x - w n' x ≤ δ m + δ n') ∧
      (∀ x ∈ V, w n' x - w m x ≤ δ n' + δ m) := by
    constructor
    · exact PParabolic.Analysis.continuousOn_le_of_ae_le_space hVopen
        (fun x => w m x - w n' x) (fun _ => δ m + δ n')
        (ContinuousOn.sub ((hwcont m).mono subset_closure)
          ((hwcont n').mono subset_closure))
        continuousOn_const (hpairAE m n').1
    · exact PParabolic.Analysis.continuousOn_le_of_ae_le_space hVopen
        (fun x => w n' x - w m x) (fun _ => δ n' + δ m)
        (ContinuousOn.sub ((hwcont n').mono subset_closure)
          ((hwcont m).mono subset_closure))
        continuousOn_const (hpairAE m n').2
  have hpairClosure (m n' : ℕ) (x : PParabolic.Space n) (hx : x ∈ closure V) :
      (w m x - w n' x ≤ δ m + δ n') ∧
      (w n' x - w m x ≤ δ n' + δ m) := by
    constructor
    · exact le_on_closure (hpairV m n').1
        (ContinuousOn.sub (hwcont m) (hwcont n')) continuousOn_const hx
    · exact le_on_closure (hpairV m n').2
        (ContinuousOn.sub (hwcont n') (hwcont m)) continuousOn_const hx
  have hdist (m n' : ℕ) (x : PParabolic.Space n) (hx : x ∈ closure V) :
      dist (w m x) (w n' x) ≤ δ m + δ n' := by
    rw [Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [(hpairClosure m n' x hx).2],
      by linarith [(hpairClosure m n' x hx).1]⟩)
  have hUC : UniformCauchySeqOn w atTop (closure V) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hsmall : ∀ᶠ k : ℕ in atTop, δ k < ε / 2 :=
      hδ.eventually (Iio_mem_nhds (half_pos hε))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
    refine ⟨N, ?_⟩
    intro m hm n' hn' x hx
    calc
      dist (w m x) (w n' x) ≤ δ m + δ n' := hdist m n' x hx
      _ < ε := by linarith [hN m hm, hN n' hn']
  have hseqCauchy (x : PParabolic.Space n) (hx : x ∈ closure V) :
      CauchySeq (fun k : ℕ => w k x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hsmall : ∀ᶠ k : ℕ in atTop, δ k < ε / 2 :=
      hδ.eventually (Iio_mem_nhds (half_pos hε))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
    refine ⟨N, ?_⟩
    intro m hm n' hn'
    calc
      dist (w m x) (w n' x) ≤ δ m + δ n' := hdist m n' x hx
      _ < ε := by linarith [hN m hm, hN n' hn']
  have hpointLimit : ∀ x : PParabolic.Space n, x ∈ closure V →
      ∃ y : ℝ, Tendsto (fun k : ℕ => w k x) atTop (𝓝 y) := by
    intro x hx
    exact cauchySeq_tendsto_of_complete (hseqCauchy x hx)
  choose u hu using hpointLimit
  let uGlobal : PParabolic.Space n → ℝ := fun x =>
    if hx : x ∈ closure V then u x hx else 0
  have huGlobal (x : PParabolic.Space n) (hx : x ∈ closure V) :
      Tendsto (fun k : ℕ => w k x) atTop (𝓝 (uGlobal x)) := by
    simpa [uGlobal, hx] using hu x hx
  have huniform : TendstoUniformlyOn w uGlobal atTop (closure V) :=
    hUC.tendstoUniformlyOn_of_tendsto huGlobal
  have hucont : ContinuousOn uGlobal (closure V) :=
    huniform.continuousOn (Frequently.of_forall hwcont)
  have huBoundary (x : PParabolic.Space n) (hx : x ∈ frontier V) :
      uGlobal x = g x := by
    have hcl : x ∈ closure V := frontier_subset_closure hx
    have hlim := huGlobal x hcl
    have hseq : (fun k : ℕ => w k x) = fun _ => g x := by
      funext k
      exact hwboundary k x hx
    rw [hseq] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hplusAll : ∀ᵐ x ∂volume.restrict V,
      ∀ k : ℕ, w k x - b₀.toFun x ≤ δ k :=
    ae_all_iff.mpr hplusRep
  have hminusAll : ∀ᵐ x ∂volume.restrict V,
      ∀ k : ℕ, b₀.toFun x - w k x ≤ δ k :=
    ae_all_iff.mpr hminusRep
  have huAe : uGlobal =ᵐ[volume.restrict V] b₀.toFun := by
    filter_upwards [hplusAll, hminusAll, ae_restrict_mem hVopen.measurableSet]
      with x hxplus hxminus hxV
    have hlim := huGlobal x (subset_closure hxV)
    have hlimplus : Tendsto (fun k : ℕ => w k x - b₀.toFun x) atTop
        (𝓝 (uGlobal x - b₀.toFun x)) := by
      exact hlim.sub tendsto_const_nhds
    have hlimminus : Tendsto (fun k : ℕ => b₀.toFun x - w k x) atTop
        (𝓝 (b₀.toFun x - uGlobal x)) := by
      exact tendsto_const_nhds.sub hlim
    have hplusLimit : uGlobal x - b₀.toFun x ≤ 0 :=
      le_of_tendsto_of_tendsto hlimplus hδ (Eventually.of_forall hxplus)
    have hminusLimit : b₀.toFun x - uGlobal x ≤ 0 :=
      le_of_tendsto_of_tendsto hlimminus hδ (Eventually.of_forall hxminus)
    linarith
  refine ⟨b₀, uGlobal, hb₀, huAe, hucont, ?_⟩
  intro x hx
  simpa [g] using huBoundary x hx

end PParabolic.Internal.TierE.IsRegularBoundaryPointStationaryCylinderOfElliptic

end
