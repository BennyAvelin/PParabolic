/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
import PParabolic.Analysis.Euclidean
import PParabolic.Analysis.Exponent
import PParabolic.Equation.Operator.Euler.Equation
import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
import PParabolic.Analysis.TestFunctions.SmoothTest
import PParabolic.Regularity.Continuity.PiecewiseRawEnergyCarrier
import PParabolic.Regularity.Continuity.TranslatedLowerTruncationEnergy
import PParabolic.Equation.Scaling.Tests
import PParabolic.Regularity.WeakConvergence.BoundedSupersolutionLimit
import PParabolic.Analysis.SmoothCompactCutoff
import PParabolic.Regularity.Degenerate.ExponentialSupersolutionTransport
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Regularity
end Wiener.Resolutivity.Regularity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped ENNReal ContDiff Topology
namespace Wiener.Resolutivity.Regularity

private def dr85Time (s T τ : ℝ) : ℝ := s + T * (1 - Real.exp (-τ))
private def dr85Inv (s T t : ℝ) : ℝ := Real.log (T / (s + T - t))
private def dr85Dt (T τ : ℝ) : ℝ := T * Real.exp (-τ)
private def dr85Dg (s T t : ℝ) : ℝ := (s + T - t)⁻¹
private def dr85Amplitude (M a τ : ℝ) : ℝ := M⁻¹ * Real.exp (τ / a)
private def dr85Cube {n : ℕ} (r : ℝ) (y : PParabolic.Space n) : Set (PParabolic.Space n) :=
  {x | ∀ i, |x i - y i| < r}

private theorem dr85_spatial_jacobian {n : ℕ} (y : PParabolic.Space n) (ρ : ℝ)
    (z : PParabolic.Space n) :
    (fderiv ℝ (fun w : PParabolic.Space n => y + ρ • w) z).det = ρ ^ n := by
  have hderiv : HasFDerivAt (fun w : PParabolic.Space n => y + ρ • w)
      (ρ • ContinuousLinearMap.id ℝ (PParabolic.Space n)) z :=
    ((hasFDerivAt_id z).const_smul ρ).const_add y
  rw [hderiv.fderiv]
  change LinearMap.det ((ρ • ContinuousLinearMap.id ℝ (PParabolic.Space n)).toLinearMap) = ρ ^ n
  have hlin : (ρ • ContinuousLinearMap.id ℝ (PParabolic.Space n)).toLinearMap =
      ρ • (LinearMap.id : PParabolic.Space n →ₗ[ℝ] PParabolic.Space n) := rfl
  rw [hlin, LinearMap.det_smul, LinearMap.det_id]
  simp [PParabolic.Space]

private theorem dr85_affine_cube_image {n : ℕ} (y : PParabolic.Space n) {ρ : ℝ}
    (hρ : 0 < ρ) :
    (fun z : PParabolic.Space n => y + ρ • z) '' dr85Cube 16 0 = dr85Cube (16 * ρ) y := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    have hi : |z i| < 16 := by simpa [dr85Cube] using hz i
    change |y i + ρ * z i - y i| < 16 * ρ
    rw [show y i + ρ * z i - y i = ρ * z i by ring, abs_mul,
      abs_of_pos hρ]
    exact (mul_lt_mul_of_pos_left hi hρ).trans_eq (by ring)
  · intro hx
    let z : PParabolic.Space n := ρ⁻¹ • (x - y)
    have hz : z ∈ dr85Cube 16 0 := by
      intro i
      simp only [Pi.zero_apply, sub_zero]
      dsimp only [z, Pi.smul_apply, Pi.sub_apply]
      change |ρ⁻¹ * (x i - y i)| < 16
      have hi := hx i
      have hdiv : |x i - y i| / ρ < 16 := (div_lt_iff₀ hρ).2 hi
      rw [div_eq_mul_inv] at hdiv
      simpa [abs_mul, abs_of_pos (inv_pos.mpr hρ), mul_comm] using hdiv
    have hEq : y + ρ • z = x := by
      ext i
      change y i + ρ * (ρ⁻¹ * (x i - y i)) = x i
      field_simp [ne_of_gt hρ]
      ring
    exact ⟨z, hz, hEq⟩

private theorem dr85_raw_carrier_restrict {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hVU : V ⊆ U)
    (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u G := by
  refine ⟨hu.1.mono_measure (Measure.restrict_mono hVU le_rfl),
    hu.2.1.mono_measure (Measure.restrict_mono hVU le_rfl), ?_⟩
  intro D hD hDc a b hab hbox
  exact hu.2.2 D hD hDc a b hab (hbox.trans hVU)

private theorem dr85_log_time_deriv {s T τ : ℝ} :
    HasDerivAt (dr85Time s T) (dr85Dt T τ) τ := by
  have h := (Real.hasDerivAt_exp (-τ)).comp τ (hasDerivAt_neg τ)
  change HasDerivAt (fun r : ℝ => s + T * (1 - Real.exp (-r)))
    (T * Real.exp (-τ)) τ
  have hmul : HasDerivAt (fun r : ℝ => T * (1 - Real.exp (-r)))
      (T * Real.exp (-τ)) τ := by
    simpa only [Function.comp_def, mul_comm, one_mul, neg_neg, mul_neg, neg_mul] using
      (h.const_sub 1).const_mul T
  simpa only [add_comm] using hmul.const_add s

private theorem dr85_time_coherence {s T : ℝ} (hT : 0 < T) :
    (∀ τ ∈ Ioi (0 : ℝ), dr85Time s T τ ∈ Ioo s (s + T)) ∧
    (∀ t ∈ Ioo s (s + T), dr85Inv s T t ∈ Ioi (0 : ℝ)) ∧
    (∀ τ ∈ Ioi (0 : ℝ), dr85Inv s T (dr85Time s T τ) = τ) ∧
    (∀ t ∈ Ioo s (s + T), dr85Time s T (dr85Inv s T t) = t) := by
  constructor
  · intro τ hτ
    change 0 < τ at hτ
    have hexp : 0 < Real.exp (-τ) := Real.exp_pos _
    have hexplt : Real.exp (-τ) < 1 := (Real.exp_lt_one_iff).2 (by linarith)
    constructor
    · dsimp [dr85Time]
      nlinarith [mul_pos hT (sub_pos.mpr hexplt)]
    · dsimp [dr85Time]
      nlinarith
  constructor
  · intro t ht
    have hden : 0 < s + T - t := by linarith [ht.2]
    have hratio : 1 < T / (s + T - t) := (one_lt_div hden).2 (by linarith [ht.1])
    exact Real.log_pos hratio
  constructor
  · intro τ hτ
    change 0 < τ at hτ
    have hden : s + T - dr85Time s T τ = T * Real.exp (-τ) := by
      dsimp [dr85Time]
      ring
    have hratio : T / (s + T - dr85Time s T τ) = Real.exp τ := by
      rw [hden]
      calc
        _ = (Real.exp (-τ))⁻¹ := by field_simp [ne_of_gt hT, (Real.exp_pos (-τ)).ne']
        _ = Real.exp τ := by rw [Real.exp_neg, inv_inv]
    dsimp [dr85Inv]
    rw [hratio, Real.log_exp]
  · intro t ht
    have hden : 0 < s + T - t := by linarith [ht.2]
    have hratio : 0 < T / (s + T - t) := div_pos hT hden
    have hexp : Real.exp (Real.log (T / (s + T - t))) = T / (s + T - t) :=
      Real.exp_log hratio
    dsimp [dr85Time, dr85Inv]
    rw [Real.exp_neg, hexp]
    field_simp [ne_of_gt hden]
    ring

private theorem dr85_time_strictMono {s T : ℝ} (hT : 0 < T) :
    StrictMono (dr85Time s T) := by
  intro x y hxy
  have hexp : Real.exp (-y) < Real.exp (-x) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hinner : 1 - Real.exp (-x) < 1 - Real.exp (-y) := by linarith
  dsimp [dr85Time]
  simpa [add_comm] using add_lt_add_left
    (mul_lt_mul_of_pos_left hinner hT) s

private theorem dr85_time_finite_image {s T B : ℝ}
    (hT : 0 < T) (hB : 0 < B) :
    dr85Time s T '' Ioo (0 : ℝ) B = Ioo s (dr85Time s T B) := by
  ext r
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    constructor
    · exact ((dr85_time_coherence (s := s) hT).1 τ
        (Set.mem_Ioi.mpr hτ.1)).1
    · exact dr85_time_strictMono hT hτ.2
  · intro hr
    have hBimage : dr85Time s T B ∈ Ioo s (s + T) :=
      (dr85_time_coherence (s := s) hT).1 B (Set.mem_Ioi.mpr hB)
    have hrJ : r ∈ Ioo s (s + T) := ⟨hr.1, lt_trans hr.2 hBimage.2⟩
    let τ := dr85Inv s T r
    have hτpos : τ ∈ Ioi (0 : ℝ) :=
      (dr85_time_coherence (s := s) hT).2.1 r hrJ
    have hτB : τ < B := by
      by_contra hnot
      have hBτ : B ≤ τ := le_of_not_gt hnot
      have hmono := (dr85_time_strictMono (s := s) hT).monotone hBτ
      have hright := (dr85_time_coherence (s := s) hT).2.2.2 r hrJ
      have hright' : dr85Time s T τ = r := by simpa [τ] using hright
      exact (not_le_of_gt hr.2) (by simpa [hright'] using hmono)
    refine ⟨τ, ⟨hτpos, hτB⟩, ?_⟩
    exact (dr85_time_coherence (s := s) hT).2.2.2 r hrJ


private theorem dr85_inverse_deriv {s T t : ℝ}
    (hT : 0 < T) (ht : t ∈ Ioo s (s + T)) :
    HasDerivAt (dr85Inv s T) (dr85Dg s T t) t := by
  have htime := dr85_log_time_deriv (s := s) (T := T)
    (τ := dr85Inv s T t)
  have hnonzero : dr85Dt T (dr85Inv s T t) ≠ 0 := by
    simp [dr85Dt]
    positivity
  have hcont : ContinuousAt (dr85Inv s T) t := by
    change ContinuousAt (fun r : ℝ => Real.log (T / (s + T - r))) t
    have hden : s + T - t ≠ 0 := ne_of_gt (by linarith [ht.2])
    have hratio : 0 < T / (s + T - t) := div_pos hT (by linarith [ht.2])
    have hcontDen : ContinuousAt (fun r : ℝ => s + T - r) t :=
      (continuousAt_const : ContinuousAt (fun _ : ℝ => s + T) t).sub continuousAt_id
    have hcontRatio : ContinuousAt (fun r : ℝ => T / (s + T - r)) t :=
      continuousAt_const.div hcontDen hden
    exact hcontRatio.log hratio.ne'
  have hinv : ∀ᶠ r in 𝓝 t,
      dr85Time s T (dr85Inv s T r) = r := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
    exact (dr85_time_coherence hT).2.2.2 r hr
  have hder := htime.of_local_left_inverse hcont hnonzero hinv
  change HasDerivAt (dr85Inv s T) (dr85Dt T (dr85Inv s T t))⁻¹ t at hder
  have hvalue : dr85Dt T (dr85Inv s T t) = s + T - t := by
    dsimp [dr85Dt, dr85Inv]
    have hratio : T / (s + T - t) > 0 := div_pos hT (by linarith [ht.2])
    rw [Real.exp_neg, Real.exp_log hratio]
    field_simp [ne_of_gt hT, ne_of_gt (show 0 < s + T - t by linarith [ht.2])]
  rw [hvalue] at hder
  simpa [dr85Dg] using hder

private theorem dr85_time_image {s T : ℝ} (hT : 0 < T) :
    dr85Time s T '' Ioi (0 : ℝ) = Ioo s (s + T) := by
  ext t
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact (dr85_time_coherence hT).1 τ hτ
  · intro ht
    refine ⟨dr85Inv s T t, (dr85_time_coherence hT).2.1 t ht, ?_⟩
    exact (dr85_time_coherence hT).2.2.2 t ht

private theorem dr85_space_time_image {n : ℕ} (y : PParabolic.Space n) {ρ T : ℝ}
    (hρ : 0 < ρ) (hT : 0 < T) (s : ℝ) :
    (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, dr85Time s T z.2)) ''
        (dr85Cube 16 0 ×ˢ Ioi (0 : ℝ)) =
      dr85Cube (16 * ρ) y ×ˢ Ioo s (s + T) := by
  rw [← dr85_affine_cube_image y hρ, ← dr85_time_image hT]
  ext z
  constructor
  · rintro ⟨w, ⟨hwx, hwt⟩, rfl⟩
    exact ⟨⟨w.1, hwx, rfl⟩, ⟨w.2, hwt, rfl⟩⟩
  · rintro ⟨⟨x, hx, hxEq⟩, ⟨τ, hτ, hτEq⟩⟩
    refine ⟨(x, τ), ⟨hx, hτ⟩, ?_⟩
    exact Prod.ext hxEq hτEq

private theorem dr85_cube_isOpen {n : ℕ} (r : ℝ) (y : PParabolic.Space n) :
    IsOpen (dr85Cube r y) := by
  have heq : dr85Cube r y = ⋂ i : Fin n,
      (fun x : PParabolic.Space n => x i - y i) ⁻¹' Ioo (-r) r := by
    ext x
    simp [dr85Cube, abs_lt]
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage ((continuous_apply i).sub continuous_const)

open Classical

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr85_step2_claim2 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (_hp1 : 1 < p.val) (hp2 : p.val < 2) (M ρ δ : ℝ)
    (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ) (y : PParabolic.Space n) (s : ℝ)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) :
    ({x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ
      Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val) ⊆ U) →
    let a : ℝ := 2 - p.val
    let T : ℝ := δ * M ^ a * ρ ^ p.val
    let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
    let I : Set ℝ := Ioi (0 : ℝ)
    let J : Set ℝ := Ioo s (s + T)
    let t : ℝ → ℝ := fun τ => s + T * (1 - Real.exp (-τ))
    let g : ℝ → ℝ := fun r => Real.log (T / (s + T - r))
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      fun z => (y + ρ • z.1, t z.2)
    let FInv : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      fun z => (ρ⁻¹ • (z.1 - y), g z.2)
    let Fext : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      fun z => (y + ρ • z.1, (I.piecewise t 0) z.2)
    let FInvExt : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      fun z => (ρ⁻¹ • (z.1 - y),
        (@Set.piecewise ℝ (fun _ : ℝ => ℝ) J g 0
          (fun r => Classical.propDecidable (r ∈ J))) z.2)
    (((∀ z ∈ Ω ×ˢ I, Fext z = F z) ∧
      (∀ z ∈ {x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ J,
        FInvExt z = FInv z) ∧
      Measure.QuasiMeasurePreserving Fext (volume.restrict (Ω ×ˢ I))
        (volume.restrict ({x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ J)) ∧
      Measure.QuasiMeasurePreserving FInvExt
        (volume.restrict ({x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ J))
        (volume.restrict (Ω ×ˢ I))) ∧
      ((∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ
            Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val)),
          0 ≤ u z) →
        ∀ᵐ z ∂volume.restrict (Ω ×ˢ I),
          0 ≤ M⁻¹ * Real.exp (z.2 / a) * u (y + ρ • z.1, t z.2))) := by
  intro hVU a T Ω I J t g F FInv Fext FInvExt
  let dt : ℝ → ℝ := Wiener.Resolutivity.Regularity.dr85Dt T
  let A : ℝ → ℝ := Wiener.Resolutivity.Regularity.dr85Amplitude M a
  let dg : ℝ → ℝ := Wiener.Resolutivity.Regularity.dr85Dg s T
  let V : Set (PParabolic.Space n × ℝ) := Wiener.Resolutivity.Regularity.dr85Cube (16 * ρ) y ×ˢ J
  have ha : 0 < a := by dsimp [a]; linarith
  have hT : 0 < T := by
    dsimp [T]
    exact mul_pos (mul_pos hδ (Real.rpow_pos_of_pos hM _))
      (Real.rpow_pos_of_pos hρ _)
  have hΩopen : IsOpen Ω := by
    simpa [Ω, Wiener.Resolutivity.Regularity.dr85Cube] using Wiener.Resolutivity.Regularity.dr85_cube_isOpen 16 0
  have hI : IsOpen I := by dsimp [I]; exact isOpen_Ioi
  have hJopen : IsOpen J := by dsimp [J]; exact isOpen_Ioo
  have hVopen : IsOpen V := by
    dsimp [V, J]
    exact (Wiener.Resolutivity.Regularity.dr85_cube_isOpen _ _).prod isOpen_Ioo
  have hVsubset : V ⊆ U := by
    simpa [V, J, T, Wiener.Resolutivity.Regularity.dr85Cube] using hVU
  obtain ⟨G, hraw⟩ :=
    PParabolic.Regularity.Internal.dr1_1_raw_witness_of_weak_supersolution p U hU u hu
  have hrawV : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u G :=
    Wiener.Resolutivity.Regularity.dr85_raw_carrier_restrict hVsubset hraw.1
  have hIbetween : ∀ x z y' : ℝ, x ∈ I → y' ∈ I → x ≤ z → z ≤ y' → z ∈ I := by
    intro x z y' hx hy' hxz hzy'
    exact Set.mem_Ioi.mpr (lt_of_lt_of_le hx hxz)
  have hJbetween : ∀ x z y' : ℝ, x ∈ J → y' ∈ J → x ≤ z → z ≤ y' → z ∈ J := by
    intro x z y' hx hy' hxz hzy'
    exact ⟨lt_of_lt_of_le hx.1 hxz, lt_of_le_of_lt hzy' hy'.2⟩
  have htC1 : ContDiffOn ℝ 1 t I := by
    change ContDiffOn ℝ 1
      (fun τ : ℝ => s + T * (1 - Real.exp (-τ))) (Ioi 0)
    fun_prop
  have hgC1 : ContDiffOn ℝ 1 g J := by
    have hden : ContDiffOn ℝ 1 (fun r : ℝ => s + T - r) J := by
      fun_prop
    have hden_ne : ∀ r ∈ J, (s + T - r) ≠ 0 := by
      intro r hr
      exact ne_of_gt (by linarith [hr.2])
    have hdenInv := hden.inv hden_ne
    have hratio : ContDiffOn ℝ 1 (fun r : ℝ => T / (s + T - r)) J := by
      simpa [div_eq_mul_inv] using
        (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => T) J).mul hdenInv
    have hratio_pos : ∀ r ∈ J, 0 < T / (s + T - r) := by
      intro r hr
      exact div_pos hT (by linarith [hr.2])
    have hlog := hratio.log (fun r hr => ne_of_gt (hratio_pos r hr))
    change ContDiffOn ℝ 1 (fun r : ℝ => Real.log (T / (s + T - r))) J
    exact hlog
  have hgt : ∀ τ ∈ I, g (t τ) = τ := by
    intro τ hτ
    exact (Wiener.Resolutivity.Regularity.dr85_time_coherence (s := s) hT).2.2.1 τ hτ
  have htg : ∀ r ∈ J, t (g r) = r := by
    intro r hr
    exact (Wiener.Resolutivity.Regularity.dr85_time_coherence (s := s) hT).2.2.2 r hr
  have hgder : ∀ r ∈ J, HasDerivAt g (dg r) r := by
    intro r hr
    exact Wiener.Resolutivity.Regularity.dr85_inverse_deriv hT hr
  have hdgcont : ContinuousOn dg J := by
    have hden : ContinuousOn (fun r : ℝ => s + T - r) J := by
      fun_prop
    have hden_ne : ∀ r ∈ J, (s + T - r) ≠ 0 := by
      intro r hr
      exact ne_of_gt (by linarith [hr.2])
    change ContinuousOn (fun r : ℝ => (s + T - r)⁻¹) J
    exact hden.inv₀ hden_ne
  have hdtcont : ContinuousOn dt I := by
    change ContinuousOn (fun τ : ℝ => T * Real.exp (-τ)) (Ioi 0)
    fun_prop
  have hAcont : ContinuousOn A I := by
    change ContinuousOn (fun τ : ℝ => M⁻¹ * Real.exp (τ / a)) (Ioi 0)
    fun_prop
  have htmono : StrictMonoOn t I := by
    intro τ₁ hτ₁ τ₂ hτ₂ hτ
    have hexp : Real.exp (-τ₂) < Real.exp (-τ₁) :=
      Real.exp_lt_exp.mpr (by linarith)
    dsimp [t, Wiener.Resolutivity.Regularity.dr85Time]
    nlinarith [mul_pos hT (sub_pos.mpr hexp)]
  have htimage : t '' I = J := by
    dsimp [t, I, J]
    exact Wiener.Resolutivity.Regularity.dr85_time_image hT
  have htder : ∀ τ ∈ I, HasDerivAt t (dt τ) τ := by
    intro τ hτ
    exact Wiener.Resolutivity.Regularity.dr85_log_time_deriv
  have hdtpos : ∀ τ ∈ I, 0 < dt τ := by
    intro τ hτ
    exact mul_pos hT (Real.exp_pos _)
  have hApos : ∀ τ ∈ I, 0 < A τ := by
    intro τ hτ
    exact mul_pos (inv_pos.mpr hM) (Real.exp_pos _)
  have hmap : V = (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, t z.2)) ''
      (Ω ×ˢ I) := by
    simpa [V, Ω, I, J, t, Wiener.Resolutivity.Regularity.dr85Cube, Wiener.Resolutivity.Regularity.dr85Time] using
      (Wiener.Resolutivity.Regularity.dr85_space_time_image y hρ hT s).symm
  have htransport := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr813_raw_carrier p Ω V hΩopen y hρ I J hI hJbetween
    t dt A g dg htC1 hgC1 hgt htg hgder hdgcont hJopen hdtcont hAcont
    htmono htimage htder hdtpos hApos hmap u G hrawV hn hIbetween
  have hqmpData := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr813_step1_claim1 p Ω V hΩopen y hρ I J hI hJbetween
    t dt A g dg htC1 hgC1 hgt htg hgder hdgcont hJopen hdtcont hAcont
    htmono htimage htder hdtpos hApos hmap u G hrawV hn hIbetween
  rcases hqmpData with ⟨_, hfext, hinvext, hqmp, hqmpInv, _, _, _, _⟩
  refine ⟨⟨hfext, ?_, hqmp, ?_⟩, ?_⟩
  · change ∀ z ∈ V, FInvExt z = FInv z
    exact hinvext
  · change Measure.QuasiMeasurePreserving FInvExt
      (volume.restrict V) (volume.restrict (Ω ×ˢ I))
    exact hqmpInv
  · intro hu0
    have hnonneg := htransport.2.2 hu0
    change ∀ᵐ z ∂volume.restrict (Ω ×ˢ I),
      0 ≤ A z.2 * u (y + ρ • z.1, t z.2) at hnonneg
    simpa [Ω, I, A, Wiener.Resolutivity.Regularity.dr85Amplitude, a, t, Wiener.Resolutivity.Regularity.dr85Time, T, Wiener.Resolutivity.Regularity.dr85Cube] using hnonneg

private theorem dr85_step1_claim1 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (_hp1 : 1 < p.val) (hp2 : p.val < 2) (M ρ δ : ℝ)
    (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ) (y : PParabolic.Space n) (s : ℝ)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) :
    ({x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ
      Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val) ⊆ U) →
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U u G ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p
        ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0 : ℝ))
        (fun z => M⁻¹ * Real.exp (z.2 / (2 - p.val)) *
          u (y + ρ • z.1,
            s + (δ * M ^ (2 - p.val) * ρ ^ p.val) *
              (1 - Real.exp (-z.2))))
        (fun z => (ρ * (M⁻¹ * Real.exp (z.2 / (2 - p.val)))) •
          G (y + ρ • z.1,
            s + (δ * M ^ (2 - p.val) * ρ ^ p.val) *
              (1 - Real.exp (-z.2)))) ∧
      ((fun z : PParabolic.Space n × ℝ => (ρ * (M⁻¹ * Real.exp (z.2 / (2 - p.val)))) •
        G (y + ρ • z.1,
          s + (δ * M ^ (2 - p.val) * ρ ^ p.val) *
            (1 - Real.exp (-z.2)))) =
       (fun z : PParabolic.Space n × ℝ => ((M⁻¹ * ρ) * Real.exp (z.2 / (2 - p.val))) •
        G (y + ρ • z.1,
          s + (δ * M ^ (2 - p.val) * ρ ^ p.val) *
            (1 - Real.exp (-z.2))))) := by
  let a : ℝ := 2 - p.val
  let T : ℝ := δ * M ^ a * ρ ^ p.val
  let Ω : Set (PParabolic.Space n) := dr85Cube 16 0
  let I : Set ℝ := Ioi (0 : ℝ)
  let J : Set ℝ := Ioo s (s + T)
  let t : ℝ → ℝ := dr85Time s T
  let dt : ℝ → ℝ := dr85Dt T
  let A : ℝ → ℝ := dr85Amplitude M a
  let g : ℝ → ℝ := dr85Inv s T
  let dg : ℝ → ℝ := dr85Dg s T
  let V : Set (PParabolic.Space n × ℝ) := dr85Cube (16 * ρ) y ×ˢ J
  have ha : 0 < a := by dsimp [a]; linarith
  have hT : 0 < T := by
    dsimp [T]
    exact mul_pos (mul_pos hδ (Real.rpow_pos_of_pos hM _))
      (Real.rpow_pos_of_pos hρ _)
  intro hVU
  have hΩopen : IsOpen Ω := by
    simpa [Ω, dr85Cube] using dr85_cube_isOpen 16 0
  have hI : IsOpen I := by dsimp [I]; exact isOpen_Ioi
  have hJopen : IsOpen J := by dsimp [J]; exact isOpen_Ioo
  have hVsubset : V ⊆ U := by
    simpa [V, J, T, dr85Cube] using hVU
  obtain ⟨G, hraw⟩ :=
    PParabolic.Regularity.Internal.dr1_1_raw_witness_of_weak_supersolution p U hU u hu
  have hrawV : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u G :=
    dr85_raw_carrier_restrict hVsubset hraw.1
  have hIbetween : ∀ x z y' : ℝ, x ∈ I → y' ∈ I → x ≤ z → z ≤ y' → z ∈ I := by
    intro x z y' hx hy' hxz hzy'
    exact Set.mem_Ioi.mpr (lt_of_lt_of_le hx hxz)
  have hJbetween : ∀ x z y' : ℝ, x ∈ J → y' ∈ J → x ≤ z → z ≤ y' → z ∈ J := by
    intro x z y' hx hy' hxz hzy'
    exact ⟨lt_of_lt_of_le hx.1 hxz, lt_of_le_of_lt hzy' hy'.2⟩
  have htC1 : ContDiffOn ℝ 1 t I := by
    change ContDiffOn ℝ 1
      (fun τ : ℝ => s + T * (1 - Real.exp (-τ))) (Ioi 0)
    fun_prop
  have hgC1 : ContDiffOn ℝ 1 g J := by
    have hden : ContDiffOn ℝ 1 (fun r : ℝ => s + T - r) J := by
      fun_prop
    have hden_ne : ∀ r ∈ J, (s + T - r) ≠ 0 := by
      intro r hr
      exact ne_of_gt (by linarith [hr.2])
    have hdenInv := hden.inv hden_ne
    have hratio : ContDiffOn ℝ 1 (fun r : ℝ => T / (s + T - r)) J := by
      simpa [div_eq_mul_inv] using
        (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => T) J).mul hdenInv
    have hratio_pos : ∀ r ∈ J, 0 < T / (s + T - r) := by
      intro r hr
      exact div_pos hT (by linarith [hr.2])
    have hlog := hratio.log (fun r hr => ne_of_gt (hratio_pos r hr))
    change ContDiffOn ℝ 1 (fun r : ℝ => Real.log (T / (s + T - r))) J
    exact hlog
  have hgt : ∀ τ ∈ I, g (t τ) = τ := by
    intro τ hτ
    exact (dr85_time_coherence (s := s) hT).2.2.1 τ hτ
  have htg : ∀ r ∈ J, t (g r) = r := by
    intro r hr
    exact (dr85_time_coherence (s := s) hT).2.2.2 r hr
  have hgder : ∀ r ∈ J, HasDerivAt g (dg r) r := by
    intro r hr
    exact dr85_inverse_deriv hT hr
  have hdgcont : ContinuousOn dg J := by
    have hden : ContinuousOn (fun r : ℝ => s + T - r) J := by
      fun_prop
    have hden_ne : ∀ r ∈ J, (s + T - r) ≠ 0 := by
      intro r hr
      exact ne_of_gt (by linarith [hr.2])
    change ContinuousOn (fun r : ℝ => (s + T - r)⁻¹) J
    exact hden.inv₀ hden_ne
  have hdtcont : ContinuousOn dt I := by
    change ContinuousOn (fun τ : ℝ => T * Real.exp (-τ)) (Ioi 0)
    fun_prop
  have hAcont : ContinuousOn A I := by
    change ContinuousOn (fun τ : ℝ => M⁻¹ * Real.exp (τ / a)) (Ioi 0)
    fun_prop
  have htmono : StrictMonoOn t I := by
    intro τ₁ hτ₁ τ₂ hτ₂ hτ
    have hexp : Real.exp (-τ₂) < Real.exp (-τ₁) :=
      Real.exp_lt_exp.mpr (by linarith)
    dsimp [t, dr85Time]
    nlinarith [mul_pos hT (sub_pos.mpr hexp)]
  have htimage : t '' I = J := by
    dsimp [t, I, J]
    exact dr85_time_image hT
  have htder : ∀ τ ∈ I, HasDerivAt t (dt τ) τ := by
    intro τ hτ
    exact dr85_log_time_deriv
  have hdtpos : ∀ τ ∈ I, 0 < dt τ := by
    intro τ hτ
    exact mul_pos hT (Real.exp_pos _)
  have hApos : ∀ τ ∈ I, 0 < A τ := by
    intro τ hτ
    exact mul_pos (inv_pos.mpr hM) (Real.exp_pos _)
  have hmap : V = (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, t z.2)) ''
      (Ω ×ˢ I) := by
    simpa [V, Ω, I, J, t, dr85Cube, dr85Time] using
      (dr85_space_time_image y hρ hT s).symm
  have htransport := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr813_raw_carrier p Ω V hΩopen y hρ I J hI hJbetween
    t dt A g dg htC1 hgC1 hgt htg hgder hdgcont hJopen hdtcont hAcont
    htmono htimage htder hdtpos hApos hmap u G hrawV hn hIbetween
  rcases htransport with ⟨_, hcarrier, _⟩
  have hgradient : (fun z : PParabolic.Space n × ℝ => (ρ * A z.2) •
      G (y + ρ • z.1, t z.2)) = (fun z => ((M⁻¹ * ρ) *
        Real.exp (z.2 / (2 - p.val))) •
          G (y + ρ • z.1, t z.2)) := by
    funext z
    congr 1
    dsimp [A, dr85Amplitude, a]
    ring
  refine ⟨G, hraw, ?_, ?_⟩
  · simpa [Ω, I, A, dr85Amplitude, a, t, dr85Time, T, dr85Cube] using hcarrier
  · simpa [A, dr85Amplitude, a, t, dr85Time, T] using hgradient

private theorem dr85_step1 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (_hp1 : 1 < p.val) (hp2 : p.val < 2) (M ρ δ : ℝ)
    (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ) (y : PParabolic.Space n) (s : ℝ)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) :
    ({x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ
      Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val) ⊆ U) →
    let a : ℝ := 2 - p.val
    let T : ℝ := δ * M ^ a * ρ ^ p.val
    let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
    let I : Set ℝ := Ioi (0 : ℝ)
    let J : Set ℝ := Ioo s (s + T)
    let t : ℝ → ℝ := fun τ => s + T * (1 - Real.exp (-τ))
    let dt : ℝ → ℝ := fun τ => T * Real.exp (-τ)
    let A : ℝ → ℝ := fun τ => M⁻¹ * Real.exp (τ / a)
    let g : ℝ → ℝ := fun r => Real.log (T / (s + T - r))
    let V : Set (PParabolic.Space n × ℝ) :=
      {x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ J
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (y + ρ • z.1, t z.2)
    let FInv : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      fun z => (ρ⁻¹ • (z.1 - y), g z.2)
    let Fext : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      fun z => (y + ρ • z.1, (I.piecewise t 0) z.2)
    let FInvExt : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
      fun z => (ρ⁻¹ • (z.1 - y),
        (@Set.piecewise ℝ (fun _ : ℝ => ℝ) J g 0
          (fun r => Classical.propDecidable (r ∈ J))) z.2)
    let Vf : PParabolic.Space n × ℝ → ℝ := fun z => A z.2 * u (y + ρ • z.1, t z.2)
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U u G ∧
      (ContDiffOn ℝ ∞ F (Ω ×ˢ I) ∧ ContDiffOn ℝ ∞ FInv V) ∧
      (((MapsTo F (Ω ×ˢ I) V ∧ MapsTo FInv V (Ω ×ˢ I) ∧
        (∀ z ∈ Ω ×ˢ I, FInv (F z) = z) ∧ (∀ z ∈ V, F (FInv z) = z) ∧
        ContDiffOn ℝ 1 F (Ω ×ˢ I) ∧ ContDiffOn ℝ 1 FInv V ∧
        (∀ z ∈ Ω ×ˢ I, (fderiv ℝ F z).det = ρ ^ n * dt z.2) ∧
        (∀ z ∈ Ω ×ˢ I, 0 < (fderiv ℝ F z).det)) ∧
       (∀ z ∈ Ω ×ˢ I, Fext z = F z) ∧ (∀ z ∈ V, FInvExt z = FInv z) ∧
       Measure.QuasiMeasurePreserving Fext (volume.restrict (Ω ×ˢ I))
         (volume.restrict V) ∧
       Measure.QuasiMeasurePreserving FInvExt (volume.restrict V)
         (volume.restrict (Ω ×ˢ I)) ∧
       (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω ×ˢ I →
        ∃ m dstar Astar : ℝ, 0 < m ∧ 0 < dstar ∧ 0 < Astar ∧
          ∀ z ∈ K, m ≤ dt z.2 ∧ dt z.2 ≤ dstar ∧ A z.2 ≤ Astar ∧
            0 < ρ ^ n * dt z.2 ∧ ρ ^ n * dt z.2 ≤ ρ ^ n * dstar ∧
              (ρ ^ n * dt z.2)⁻¹ ≤ (ρ ^ n * m)⁻¹ ∧ ρ * A z.2 ≤ ρ * Astar) ∧
       (∀ τ ∈ I, (I.piecewise t 0) τ = t τ) ∧
       AEStronglyMeasurable Vf (volume.restrict (Ω ×ˢ I)) ∧
       AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ =>
         (ρ * A z.2) • G (y + ρ • z.1, t z.2))
         (volume.restrict (Ω ×ˢ I))) ∧
      (∀ z ∈ Ω ×ˢ I,
        (fderiv ℝ (fun w : PParabolic.Space n => y + ρ • w) z.1).det = ρ ^ n) ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ I) Vf
        (fun z : PParabolic.Space n × ℝ => (ρ * A z.2) • G (y + ρ • z.1, t z.2)) ∧
      (∀ τ ∈ I, HasDerivAt t (dt τ) τ) ∧ (∀ τ ∈ I, 0 < dt τ) ∧
      (fun z : PParabolic.Space n × ℝ => (ρ * A z.2) • G (y + ρ • z.1, t z.2)) =
        (fun z : PParabolic.Space n × ℝ => ((M⁻¹ * ρ) * Real.exp (z.2 / a)) •
          G (y + ρ • z.1, t z.2))) := by
  intro hVU a T Ω I J t dt A g V F FInv Fext FInvExt Vf
  let dg : ℝ → ℝ := dr85Dg s T
  have ha : 0 < a := by dsimp [a]; linarith
  have hT : 0 < T := by
    dsimp [T]
    exact mul_pos (mul_pos hδ (Real.rpow_pos_of_pos hM _))
      (Real.rpow_pos_of_pos hρ _)
  have hΩopen : IsOpen Ω := by
    simpa [Ω, dr85Cube] using dr85_cube_isOpen 16 0
  have hI : IsOpen I := by dsimp [I]; exact isOpen_Ioi
  have hJopen : IsOpen J := by dsimp [J]; exact isOpen_Ioo
  have hVsubset : V ⊆ U := by
    simpa [V, J, T, dr85Cube] using hVU
  obtain ⟨G, hraw⟩ :=
    PParabolic.Regularity.Internal.dr1_1_raw_witness_of_weak_supersolution p U hU u hu
  have hrawV : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u G :=
    dr85_raw_carrier_restrict hVsubset hraw.1
  have hIbetween : ∀ x z y' : ℝ, x ∈ I → y' ∈ I → x ≤ z → z ≤ y' → z ∈ I := by
    intro x z y' hx hy' hxz hzy'
    exact Set.mem_Ioi.mpr (lt_of_lt_of_le hx hxz)
  have hJbetween : ∀ x z y' : ℝ, x ∈ J → y' ∈ J → x ≤ z → z ≤ y' → z ∈ J := by
    intro x z y' hx hy' hxz hzy'
    exact ⟨lt_of_lt_of_le hx.1 hxz, lt_of_le_of_lt hzy' hy'.2⟩
  have htC1 : ContDiffOn ℝ 1 t I := by
    change ContDiffOn ℝ 1
      (fun τ : ℝ => s + T * (1 - Real.exp (-τ))) (Ioi 0)
    fun_prop
  have hgC1 : ContDiffOn ℝ 1 g J := by
    have hden : ContDiffOn ℝ 1 (fun r : ℝ => s + T - r) J := by fun_prop
    have hden_ne : ∀ r ∈ J, (s + T - r) ≠ 0 := by
      intro r hr
      exact ne_of_gt (by linarith [hr.2])
    have hdenInv := hden.inv hden_ne
    have hratio : ContDiffOn ℝ 1 (fun r : ℝ => T / (s + T - r)) J := by
      simpa [div_eq_mul_inv] using
        (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => T) J).mul hdenInv
    have hratio_pos : ∀ r ∈ J, 0 < T / (s + T - r) := by
      intro r hr
      exact div_pos hT (by linarith [hr.2])
    have hlog := hratio.log (fun r hr => ne_of_gt (hratio_pos r hr))
    change ContDiffOn ℝ 1 (fun r : ℝ => Real.log (T / (s + T - r))) J
    exact hlog
  have hgt : ∀ τ ∈ I, g (t τ) = τ := by
    intro τ hτ
    exact (dr85_time_coherence (s := s) hT).2.2.1 τ hτ
  have htg : ∀ r ∈ J, t (g r) = r := by
    intro r hr
    exact (dr85_time_coherence (s := s) hT).2.2.2 r hr
  have hgder : ∀ r ∈ J, HasDerivAt g (dg r) r := by
    intro r hr
    exact dr85_inverse_deriv hT hr
  have hdgcont : ContinuousOn dg J := by
    have hden : ContinuousOn (fun r : ℝ => s + T - r) J := by fun_prop
    have hden_ne : ∀ r ∈ J, (s + T - r) ≠ 0 := by
      intro r hr
      exact ne_of_gt (by linarith [hr.2])
    change ContinuousOn (fun r : ℝ => (s + T - r)⁻¹) J
    exact hden.inv₀ hden_ne
  have hdtcont : ContinuousOn dt I := by
    change ContinuousOn (fun τ : ℝ => T * Real.exp (-τ)) (Ioi 0)
    fun_prop
  have hAcont : ContinuousOn A I := by
    change ContinuousOn (fun τ : ℝ => M⁻¹ * Real.exp (τ / a)) (Ioi 0)
    fun_prop
  have htmono : StrictMonoOn t I := by
    intro τ₁ hτ₁ τ₂ hτ₂ hτ
    have hexp : Real.exp (-τ₂) < Real.exp (-τ₁) :=
      Real.exp_lt_exp.mpr (by linarith)
    dsimp [t]
    nlinarith [mul_pos hT (sub_pos.mpr hexp)]
  have htimage : t '' I = J := by
    dsimp [t, I, J]
    exact dr85_time_image hT
  have htder : ∀ τ ∈ I, HasDerivAt t (dt τ) τ := by
    intro τ hτ
    exact dr85_log_time_deriv
  have hdtpos : ∀ τ ∈ I, 0 < dt τ := by
    intro τ hτ
    exact mul_pos hT (Real.exp_pos _)
  have hApos : ∀ τ ∈ I, 0 < A τ := by
    intro τ hτ
    exact mul_pos (inv_pos.mpr hM) (Real.exp_pos _)
  have htSmooth : ContDiffOn ℝ ∞ t I := by
    change ContDiffOn ℝ ∞
      (fun τ : ℝ => s + T * (1 - Real.exp (-τ))) (Ioi 0)
    fun_prop
  have hgSmooth : ContDiffOn ℝ ∞ g J := by
    have hden : ContDiffOn ℝ ∞ (fun r : ℝ => s + T - r) J := by fun_prop
    have hden_ne : ∀ r ∈ J, (s + T - r) ≠ 0 := by
      intro r hr
      exact ne_of_gt (by linarith [hr.2])
    have hdenInv := hden.inv hden_ne
    have hratio : ContDiffOn ℝ ∞ (fun r : ℝ => T / (s + T - r)) J := by
      simpa [div_eq_mul_inv] using
        (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ => T) J).mul hdenInv
    have hratio_pos : ∀ r ∈ J, 0 < T / (s + T - r) := by
      intro r hr
      exact div_pos hT (by linarith [hr.2])
    have hlog := hratio.log (fun r hr => ne_of_gt (hratio_pos r hr))
    change ContDiffOn ℝ ∞ (fun r : ℝ => Real.log (T / (s + T - r))) J
    exact hlog
  have hFsmooth : ContDiffOn ℝ ∞ F (Ω ×ˢ I) := by
    change ContDiffOn ℝ ∞
      (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, t z.2)) (Ω ×ˢ I)
    have hspace : ContDiffOn ℝ ∞
        (fun z : PParabolic.Space n × ℝ => y + ρ • z.1) (Ω ×ˢ I) := by fun_prop
    exact hspace.prodMk
      (htSmooth.comp contDiffOn_snd (by intro z hz; exact hz.2))
  have hFinvSmooth : ContDiffOn ℝ ∞ FInv V := by
    change ContDiffOn ℝ ∞
      (fun z : PParabolic.Space n × ℝ => (ρ⁻¹ • (z.1 - y), g z.2)) V
    have hspace : ContDiffOn ℝ ∞
        (fun z : PParabolic.Space n × ℝ => ρ⁻¹ • (z.1 - y)) V := by fun_prop
    exact hspace.prodMk
      (hgSmooth.comp contDiffOn_snd (by intro z hz; exact hz.2))
  have hmap : V = (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, t z.2)) ''
      (Ω ×ˢ I) := by
    simpa [V, Ω, I, J, t, dr85Cube, dr85Time] using
      (dr85_space_time_image y hρ hT s).symm
  have hchart := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr813_step1_claim1 p Ω V hΩopen y hρ I J hI hJbetween
    t dt A g dg htC1 hgC1 hgt htg hgder hdgcont hJopen hdtcont hAcont
    htmono htimage htder hdtpos hApos hmap u G hrawV hn hIbetween
  have hgradient : (fun z : PParabolic.Space n × ℝ => (ρ * A z.2) •
      G (y + ρ • z.1, t z.2)) = (fun z => ((M⁻¹ * ρ) *
        Real.exp (z.2 / (2 - p.val))) •
          G (y + ρ • z.1, t z.2)) := by
    funext z
    congr 1
    dsimp [A]
    ring
  have hcarrier := (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr813_raw_carrier p Ω V hΩopen y hρ I J hI hJbetween
    t dt A g dg htC1 hgC1 hgt htg hgder hdgcont hJopen hdtcont hAcont
    htmono htimage htder hdtpos hApos hmap u G hrawV hn hIbetween).2.1
  have hspatial : ∀ z ∈ Ω ×ˢ I,
      (fderiv ℝ (fun w : PParabolic.Space n => y + ρ • w) z.1).det = ρ ^ n := by
    intro z hz
    exact dr85_spatial_jacobian y ρ z.1
  refine ⟨G, hraw, ⟨⟨hFsmooth, hFinvSmooth⟩, ?_⟩⟩
  rcases hchart with ⟨hgeom, hfext, hinvext, hqmp, hqmpInv, hcompact,
    hpiece, hVmeas, hHmeas⟩
  refine ⟨?_, hspatial, hcarrier, htder, hdtpos, ?_⟩
  · exact ⟨hgeom, hfext, hinvext, hqmp, hqmpInv, hcompact, hpiece,
      hVmeas, hHmeas⟩
  · simpa [a] using hgradient

private theorem dr85_make_test {n : ℕ} (p : PParabolic.Exponent)
    (M ρ δ : ℝ) (hp2 : p.val < 2) (hM : 0 < M)
    (hρ : 0 < ρ) (hδ : 0 < δ)
    (y : PParabolic.Space n) (s : ℝ) {U : Set (PParabolic.Space n × ℝ)} (_hU : IsOpen U)
    (hVU : (dr85Cube (16 * ρ) y ×ˢ
      Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val)) ⊆ U)
    (φ : PParabolic.Analysis.smoothTestSubmodule (dr85Cube 16 0 ×ˢ Ioi (0 : ℝ)))
    (hφnonneg : ∀ z, 0 ≤ φ.val z) :
    ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ w, 0 ≤ ψ.val w) ∧
      tsupport ψ.val ⊆ dr85Cube (16 * ρ) y ×ˢ
        Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val) ∧
      tsupport ψ.val ⊆
        (fun z : PParabolic.Space n × ℝ =>
          (y + ρ • z.1, dr85Time s
            (δ * M ^ (2 - p.val) * ρ ^ p.val) z.2)) '' tsupport φ.val ∧
      (∀ w, w.2 ∈ Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val) →
        ψ.val w = Real.exp
          (dr85Inv s (δ * M ^ (2 - p.val) * ρ ^ p.val) w.2 /
            (2 - p.val)) *
          φ.val (ρ⁻¹ • (w.1 - y),
            dr85Inv s (δ * M ^ (2 - p.val) * ρ ^ p.val) w.2)) ∧
      (∀ z ∈ dr85Cube 16 0 ×ˢ Ioi (0 : ℝ),
        ψ.val (y + ρ • z.1,
          dr85Time s (δ * M ^ (2 - p.val) * ρ ^ p.val) z.2) =
            Real.exp (z.2 / (2 - p.val)) * φ.val z) := by
  let a : ℝ := 2 - p.val
  let T : ℝ := δ * M ^ a * ρ ^ p.val
  let Ω : Set (PParabolic.Space n) := dr85Cube 16 0
  let I : Set ℝ := Ioi (0 : ℝ)
  let J : Set ℝ := Ioo s (s + T)
  let t : ℝ → ℝ := dr85Time s T
  let g : ℝ → ℝ := dr85Inv s T
  let V : Set (PParabolic.Space n × ℝ) := dr85Cube (16 * ρ) y ×ˢ J
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (y + ρ • z.1, t z.2)
  let FInv : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun w =>
    (ρ⁻¹ • (w.1 - y), g w.2)
  have ha : 0 < a := by dsimp [a]; linarith
  have hT : 0 < T := by
    dsimp [T]
    exact mul_pos (mul_pos hδ (Real.rpow_pos_of_pos hM _))
      (Real.rpow_pos_of_pos hρ _)
  have hVsubset : V ⊆ U := by
    simpa [V, J, T, a] using hVU
  let K : Set (PParabolic.Space n × ℝ) := tsupport φ.val
  have hK : IsCompact K := φ.property.2.1
  have hKΩI : K ⊆ Ω ×ˢ I := φ.property.2.2
  have hFcont : Continuous F := by
    change Continuous (fun z : PParabolic.Space n × ℝ =>
      (y + ρ • z.1, s + T * (1 - Real.exp (-z.2))))
    fun_prop
  let Ksource : Set (PParabolic.Space n × ℝ) := F '' K
  have hKsource : IsCompact Ksource := hK.image hFcont
  have hImage : F '' (Ω ×ˢ I) = V := by
    simpa [F, t, Ω, I, V, J, T, a, dr85Time] using
      (dr85_space_time_image y hρ hT s)
  have hKsourceV : Ksource ⊆ V := by
    dsimp [Ksource]
    exact (Set.image_mono hKΩI).trans_eq hImage
  have hKsourceU : Ksource ⊆ U := hKsourceV.trans hVsubset
  let Ktime : Set ℝ := Prod.snd '' Ksource
  have hKtime : IsCompact Ktime := hKsource.image continuous_snd
  have hKtimeJ : Ktime ⊆ J := by
    rintro r ⟨w, hw, rfl⟩
    exact (hKsourceV hw).2
  obtain ⟨χ, hχsmooth, hχcompact, hχsupport, hχrange, hχone⟩ :=
    PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hKtime isOpen_Ioo hKtimeJ
  have hχone' : ∀ r ∈ Ktime, χ r = 1 := hχone.self_of_nhdsSet
  have hden : ContDiffOn ℝ ∞ (fun r : ℝ => s + T - r) J := by fun_prop
  have hden_ne : ∀ r ∈ J, (s + T - r) ≠ 0 := by
    intro r hr
    exact ne_of_gt (by linarith [hr.2])
  have hdenInv := hden.inv hden_ne
  have hratio : ContDiffOn ℝ ∞ (fun r : ℝ => T / (s + T - r)) J := by
    simpa [div_eq_mul_inv] using
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ => T) J).mul hdenInv
  have hratio_pos : ∀ r ∈ J, 0 < T / (s + T - r) := by
    intro r hr
    exact div_pos hT (by linarith [hr.2])
  have hgSmooth : ContDiffOn ℝ ∞ g J := by
    have hlog := hratio.log (fun r hr => ne_of_gt (hratio_pos r hr))
    change ContDiffOn ℝ ∞ (fun r : ℝ => Real.log (T / (s + T - r))) J
    exact hlog
  have hgt : ∀ τ ∈ I, g (t τ) = τ := by
    intro τ hτ
    exact (dr85_time_coherence (s := s) hT).2.2.1 τ hτ
  have htg : ∀ r ∈ J, t (g r) = r := by
    intro r hr
    exact (dr85_time_coherence (s := s) hT).2.2.2 r hr
  have hFInvSmooth : ContDiffOn ℝ ∞ FInv V := by
    change ContDiffOn ℝ ∞
      (fun w : PParabolic.Space n × ℝ => (ρ⁻¹ • (w.1 - y), g w.2)) V
    have hspace : ContDiffOn ℝ ∞
        (fun w : PParabolic.Space n × ℝ => ρ⁻¹ • (w.1 - y)) V := by fun_prop
    exact hspace.prodMk
      (hgSmooth.comp contDiffOn_snd (by intro w hw; exact hw.2))
  have hFInvF (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω ×ˢ I) :
      FInv (F z) = z := by
    rcases hz with ⟨_hzx, hzt⟩
    have hsp : ρ⁻¹ • ((y + ρ • z.1) - y) = z.1 := by
      ext i
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply]
      change ρ⁻¹ * (y i + ρ * z.1 i - y i) = z.1 i
      rw [show y i + ρ * z.1 i - y i = ρ * z.1 i by ring]
      rw [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
    have htime := hgt z.2 hzt
    exact Prod.ext hsp htime
  have hFFInv (w : PParabolic.Space n × ℝ) (hw : w ∈ V) : F (FInv w) = w := by
    rcases hw with ⟨_hwx, hwt⟩
    have hsp : y + ρ • (ρ⁻¹ • (w.1 - y)) = w.1 := by
      ext i
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply]
      change y i + ρ * (ρ⁻¹ * (w.1 i - y i)) = w.1 i
      rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
      ring
    have htime := htg w.2 hwt
    exact Prod.ext hsp htime
  let phiSpace : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.pushedTest y 0 ρ 1 φ.val
  have hphiSpace : ContDiff ℝ ∞ phiSpace := φ.property.1.comp (by fun_prop)
  let amp : ℝ → ℝ := fun r => Real.exp (g r / a)
  let body : PParabolic.Space n × ℝ → ℝ := fun w => amp w.2 * phiSpace (w.1, g w.2)
  let St : Set (PParabolic.Space n × ℝ) := Set.univ ×ˢ J
  have hStopen : IsOpen St := isOpen_univ.prod isOpen_Ioo
  have hampBase : ContDiff ℝ ∞ (fun q : ℝ => Real.exp (q / a)) := by fun_prop
  have hamp : ContDiffOn ℝ ∞ amp J := by
    change ContDiffOn ℝ ∞ ((fun q : ℝ => Real.exp (q / a)) ∘ g) J
    exact hampBase.comp_contDiffOn hgSmooth
  have htheta : ContDiffOn ℝ ∞ (fun w : PParabolic.Space n × ℝ => g w.2) St :=
    hgSmooth.comp contDiffOn_snd (by intro w hw; exact hw.2)
  have hmap : ContDiffOn ℝ ∞ (fun w : PParabolic.Space n × ℝ => (w.1, g w.2)) St :=
    contDiffOn_fst.prodMk htheta
  have hphiComp : ContDiffOn ℝ ∞
      (fun w : PParabolic.Space n × ℝ => phiSpace (w.1, g w.2)) St :=
    hphiSpace.contDiffOn.comp hmap (by intro w hw; exact Set.mem_univ _)
  have hampComp : ContDiffOn ℝ ∞ (fun w : PParabolic.Space n × ℝ => amp w.2) St :=
    hamp.comp contDiffOn_snd (by intro w hw; exact hw.2)
  have hbody : ContDiffOn ℝ ∞ body St := by
    change ContDiffOn ℝ ∞
      (fun w : PParabolic.Space n × ℝ => amp w.2 * phiSpace (w.1, g w.2)) St
    exact hampComp.mul hphiComp
  let χlift : PParabolic.Space n × ℝ → ℝ := fun w => χ w.2
  have hχlift : ContDiff ℝ ∞ χlift := hχsmooth.snd'
  have hχliftSupport : tsupport χlift ⊆ St := by
    have hpre : tsupport χlift ⊆
        (fun w : PParabolic.Space n × ℝ => w.2) ⁻¹' tsupport χ :=
      tsupport_comp_subset_preimage χ
        (continuous_snd : Continuous (fun w : PParabolic.Space n × ℝ => w.2))
    intro w hw
    exact ⟨Set.mem_univ _, hχsupport (hpre hw)⟩
  let ψfun : PParabolic.Space n × ℝ → ℝ := fun w => χlift w * body w
  have hψsmooth : ContDiff ℝ ∞ ψfun := by
    simpa only [ψfun, χlift] using
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiff_mul_of_supported_factor_all
        (S := St) hStopen hbody hχlift hχliftSupport
  have hsupport : Function.support ψfun ⊆ Ksource := by
    intro w hw
    by_contra hnot
    by_cases hχzero : χ w.2 = 0
    · simp [ψfun, χlift, hχzero] at hw
    · have hwt : w.2 ∈ J := hχsupport (subset_tsupport χ hχzero)
      have hbodyne : body w ≠ 0 := by
        intro hbodyzero
        apply hw
        simp [ψfun, χlift, hbodyzero]
      have hφne : φ.val (ρ⁻¹ • (w.1 - y), g w.2) ≠ 0 := by
        intro hzero
        apply hbodyne
        simp [body, amp, phiSpace,
          PParabolic.Equation.LocalEnergy.Scaling.pushedTest, hzero]
      let z : PParabolic.Space n × ℝ := (ρ⁻¹ • (w.1 - y), g w.2)
      have hzK : z ∈ K := subset_tsupport _ hφne
      have hzΩI : z ∈ Ω ×ˢ I := hKΩI hzK
      have hsp : y + ρ • (ρ⁻¹ • (w.1 - y)) = w.1 := by
        ext i
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply]
        change y i + ρ * (ρ⁻¹ * (w.1 i - y i)) = w.1 i
        rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
        ring
      have hFz : F z = w := by
        have htime := htg w.2 hwt
        dsimp [z, F, t]
        exact Prod.ext hsp htime
      have : w ∈ Ksource := ⟨z, hzK, hFz⟩
      exact (hnot this).elim
  have htsupport : tsupport ψfun ⊆ Ksource :=
    hKsource.isClosed.closure_subset_iff.mpr hsupport
  have hψcompact : HasCompactSupport ψfun :=
    hKsource.of_isClosed_subset (isClosed_tsupport ψfun) htsupport
  have hψU : tsupport ψfun ⊆ U := htsupport.trans hKsourceU
  have hψmem : ψfun ∈ PParabolic.Analysis.smoothTestSubmodule U := by
    change ContDiff ℝ ∞ ψfun ∧ HasCompactSupport ψfun ∧ tsupport ψfun ⊆ U
    exact ⟨hψsmooth, hψcompact, hψU⟩
  have hformula (w : PParabolic.Space n × ℝ) (hw : w ∈ St) : ψfun w = body w := by
    by_cases hφzero : φ.val (ρ⁻¹ • (w.1 - y), g w.2) = 0
    · have hbodyzero : body w = 0 := by
        simp [body, amp, phiSpace,
          PParabolic.Equation.LocalEnergy.Scaling.pushedTest, hφzero]
      simp [ψfun, χlift, hbodyzero]
    · have hwt : w.2 ∈ J := hw.2
      let z : PParabolic.Space n × ℝ := (ρ⁻¹ • (w.1 - y), g w.2)
      have hzK : z ∈ K := subset_tsupport _ hφzero
      have hsp : y + ρ • (ρ⁻¹ • (w.1 - y)) = w.1 := by
        ext i
        simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply]
        change y i + ρ * (ρ⁻¹ * (w.1 i - y i)) = w.1 i
        rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
        ring
      have hFz : F z = w := by
        have htime := htg w.2 hwt
        dsimp [z, F, t]
        exact Prod.ext hsp htime
      have htimeK : w.2 ∈ Ktime := ⟨w, ⟨z, hzK, hFz⟩, rfl⟩
      have hχw : χ w.2 = 1 := hχone' w.2 htimeK
      simp [ψfun, χlift, hχw]
  have hformulaF (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω ×ˢ I) :
      ψfun (F z) = Real.exp (z.2 / a) * φ.val z := by
    have hV : F z ∈ V := by
      rw [← hImage]
      exact ⟨z, hz, rfl⟩
    have hcancel := hFInvF z hz
    have hspaceCancel : (FInv (F z)).1 = z.1 := congrArg Prod.fst hcancel
    have htimeCancel : (FInv (F z)).2 = z.2 := congrArg Prod.snd hcancel
    have hspaceCancel' : ρ⁻¹ • ((y + ρ • z.1) - y) = z.1 := by
      simpa [FInv, F] using hspaceCancel
    have htimeCancel' : g (t z.2) = z.2 := by
      simpa [FInv, F, t] using htimeCancel
    have hbodyExpand : body (F z) =
        Real.exp (g (t z.2) / a) *
          φ.val (ρ⁻¹ • ((y + ρ • z.1) - y), g (t z.2)) := by
      simp [body, amp, phiSpace,
        PParabolic.Equation.LocalEnergy.Scaling.pushedTest, F, t]
    have hw : F z ∈ St := ⟨Set.mem_univ _, hV.2⟩
    by_cases hφzero : φ.val z = 0
    · have hbodyzero : body (F z) = 0 := by
        rw [hbodyExpand, htimeCancel', hspaceCancel']
        simp [hφzero]
      simp [hformula (F z) hw, hbodyzero, hφzero]
    · have hzK : z ∈ K := subset_tsupport _ hφzero
      rw [hformula (F z) hw, hbodyExpand, htimeCancel', hspaceCancel']
  refine ⟨⟨ψfun, hψmem⟩, ?_, ?_, ?_, ?_, hformulaF⟩
  · intro w
    have hχw : 0 ≤ χ w.2 := (hχrange w.2).1
    have hφw : 0 ≤ φ.val
        (ρ⁻¹ • (w.1 - y), g w.2) := hφnonneg _
    have hphiSpaceNonneg : 0 ≤ phiSpace (w.1, g w.2) := by
      simpa [phiSpace, PParabolic.Equation.LocalEnergy.Scaling.pushedTest] using hφw
    change 0 ≤ ψfun w
    change 0 ≤ χlift w * body w
    exact mul_nonneg hχw
      (mul_nonneg (le_of_lt (Real.exp_pos _)) hphiSpaceNonneg)
  · exact htsupport.trans hKsourceV
  · simpa [K, Ksource, F, t, dr85Time, a, T] using htsupport
  · intro w hw
    have h := hformula w ⟨Set.mem_univ _, by simpa [J, T, a] using hw⟩
    simpa [body, amp, phiSpace,
      PParabolic.Equation.LocalEnergy.Scaling.pushedTest, g, a, T] using h

private theorem dr85_test_derivatives {n : ℕ} (p : PParabolic.Exponent)
    (M ρ δ : ℝ) (hp2 : p.val < 2) (hM : 0 < M)
    (hρ : 0 < ρ) (hδ : 0 < δ) (y : PParabolic.Space n) (s : ℝ)
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (hVU : (dr85Cube (16 * ρ) y ×ˢ
      Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val)) ⊆ U)
    (φ : PParabolic.Analysis.smoothTestSubmodule (dr85Cube 16 0 ×ˢ Ioi (0 : ℝ)))
    (hφnonneg : ∀ z, 0 ≤ φ.val z) :
    ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
      (∀ w, 0 ≤ ψ.val w) ∧
      tsupport ψ.val ⊆ dr85Cube (16 * ρ) y ×ˢ
        Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val) ∧
      tsupport ψ.val ⊆
        (fun z : PParabolic.Space n × ℝ =>
          (y + ρ • z.1, dr85Time s
            (δ * M ^ (2 - p.val) * ρ ^ p.val) z.2)) '' tsupport φ.val ∧
      (∀ z ∈ dr85Cube 16 0 ×ˢ Ioi (0 : ℝ),
        ψ.val (y + ρ • z.1,
          dr85Time s (δ * M ^ (2 - p.val) * ρ ^ p.val) z.2) =
            Real.exp (z.2 / (2 - p.val)) * φ.val z) ∧
      (∀ z ∈ dr85Cube 16 0 ×ˢ Ioi (0 : ℝ),
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val
          (y + ρ • z.1,
            dr85Time s (δ * M ^ (2 - p.val) * ρ ^ p.val) z.2) =
          Real.exp (z.2 / (2 - p.val)) /
            (δ * M ^ (2 - p.val) * ρ ^ p.val * Real.exp (-z.2)) *
              (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
                (2 - p.val)⁻¹ * φ.val z)) ∧
      (∀ z ∈ dr85Cube 16 0 ×ˢ Ioi (0 : ℝ),
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val
          (y + ρ • z.1,
            dr85Time s (δ * M ^ (2 - p.val) * ρ ^ p.val) z.2) =
          (ρ⁻¹ * Real.exp (z.2 / (2 - p.val))) •
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) := by
  obtain ⟨ψ, hψnonneg, hψsupport, hψsupportImage, hψbody, hψvalue⟩ :=
    dr85_make_test p M ρ δ hp2 hM hρ hδ y s hU hVU φ hφnonneg
  let a : ℝ := 2 - p.val
  let T : ℝ := δ * M ^ a * ρ ^ p.val
  let Ω : Set (PParabolic.Space n) := dr85Cube 16 0
  let I : Set ℝ := Ioi (0 : ℝ)
  let J : Set ℝ := Ioo s (s + T)
  let t : ℝ → ℝ := dr85Time s T
  let g : ℝ → ℝ := dr85Inv s T
  let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (y + ρ • z.1, t z.2)
  let phiSpace : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.pushedTest y 0 ρ 1 φ.val
  let amp : ℝ → ℝ := fun r => Real.exp (g r / a)
  let body : PParabolic.Space n × ℝ → ℝ := fun w => amp w.2 * phiSpace (w.1, g w.2)
  let St : Set (PParabolic.Space n × ℝ) := Set.univ ×ˢ J
  have ha : 0 < a := by dsimp [a]; linarith
  have hT : 0 < T := by
    dsimp [T]
    exact mul_pos (mul_pos hδ (Real.rpow_pos_of_pos hM _))
      (Real.rpow_pos_of_pos hρ _)
  have hImage : F '' (Ω ×ˢ I) = dr85Cube (16 * ρ) y ×ˢ J := by
    simpa [F, t, Ω, I, J, T, a, dr85Time] using
      (dr85_space_time_image y hρ hT s)
  have hStopen : IsOpen St := isOpen_univ.prod isOpen_Ioo
  have hden : ContDiffOn ℝ ∞ (fun r : ℝ => s + T - r) J := by fun_prop
  have hden_ne : ∀ r ∈ J, (s + T - r) ≠ 0 := by
    intro r hr
    exact ne_of_gt (by linarith [hr.2])
  have hdenInv := hden.inv hden_ne
  have hratio : ContDiffOn ℝ ∞ (fun r : ℝ => T / (s + T - r)) J := by
    simpa [div_eq_mul_inv] using
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ => T) J).mul hdenInv
  have hratio_pos : ∀ r ∈ J, 0 < T / (s + T - r) := by
    intro r hr
    exact div_pos hT (by linarith [hr.2])
  have hgSmooth : ContDiffOn ℝ ∞ g J := by
    have hlog := hratio.log (fun r hr => ne_of_gt (hratio_pos r hr))
    change ContDiffOn ℝ ∞ (fun r : ℝ => Real.log (T / (s + T - r))) J
    exact hlog
  have hbodyJ : ∀ w, w.2 ∈ J → ψ.val w = body w := by
    intro w hw
    have h := hψbody w (by simpa [J, T, a] using hw)
    simpa [body, amp, phiSpace,
      PParabolic.Equation.LocalEnergy.Scaling.pushedTest, g, a, T] using h
  have hampBase : ContDiff ℝ ∞ (fun q : ℝ => Real.exp (q / a)) := by fun_prop
  have hamp : ContDiffOn ℝ ∞ amp J := by
    change ContDiffOn ℝ ∞ ((fun q : ℝ => Real.exp (q / a)) ∘ g) J
    exact hampBase.comp_contDiffOn hgSmooth
  have hphiSpace : ContDiff ℝ ∞ phiSpace := φ.property.1.comp (by fun_prop)
  have htheta : ContDiffOn ℝ ∞ (fun w : PParabolic.Space n × ℝ => g w.2) St :=
    hgSmooth.comp contDiffOn_snd (by intro w hw; exact hw.2)
  have hmap : ContDiffOn ℝ ∞ (fun w : PParabolic.Space n × ℝ => (w.1, g w.2)) St :=
    contDiffOn_fst.prodMk htheta
  have hphiComp : ContDiffOn ℝ ∞
      (fun w : PParabolic.Space n × ℝ => phiSpace (w.1, g w.2)) St :=
    hphiSpace.contDiffOn.comp hmap (by intro w hw; exact Set.mem_univ _)
  have hampComp : ContDiffOn ℝ ∞ (fun w : PParabolic.Space n × ℝ => amp w.2) St :=
    hamp.comp contDiffOn_snd (by intro w hw; exact hw.2)
  have hbodySmooth : ContDiffOn ℝ ∞ body St := by
    change ContDiffOn ℝ ∞
      (fun w : PParabolic.Space n × ℝ => amp w.2 * phiSpace (w.1, g w.2)) St
    exact hampComp.mul hphiComp
  refine ⟨ψ, hψnonneg, hψsupport, hψsupportImage,
    hψvalue, ?_, ?_⟩
  · intro z hz
    let w := F z
    have hwJ : w.2 ∈ J := by
      change dr85Time s T z.2 ∈ Ioo s (s + T)
      exact (dr85_time_coherence (s := s) hT).1 z.2 hz.2
    have hwSt : w ∈ St := ⟨Set.mem_univ _, hwJ⟩
    have hevent : (ψ.val) =ᶠ[𝓝 w] body := by
      filter_upwards [hStopen.mem_nhds hwSt] with q hq
      exact hbodyJ q hq.2
    have hbodyAt : ContDiffWithinAt ℝ ∞ body St w := hbodySmooth w hwSt
    have hbodyDiff : DifferentiableAt ℝ body w :=
      (hbodyAt.contDiffAt (hStopen.mem_nhds hwSt)).differentiableAt (by simp)
    have hfd : HasFDerivAt ψ.val (fderiv ℝ body w) w :=
      hbodyDiff.hasFDerivAt.congr_of_eventuallyEq hevent
    have htimeDer : HasDerivAt g (dr85Dg s T w.2) w.2 :=
      dr85_inverse_deriv hT hwJ
    have hampDer : HasDerivAt amp (amp w.2 * (dr85Dg s T w.2) / a) w.2 := by
      have h := (Real.hasDerivAt_exp (g w.2 / a)).comp w.2
        (htimeDer.div_const a)
      simpa [amp, Function.comp_def, div_eq_mul_inv, mul_assoc,
        mul_left_comm, mul_comm] using h
    have hscalar := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.scalar_time_chart_product_fderiv
      amp g phiSpace w.1 w.2 hampDer.differentiableAt htimeDer.differentiableAt
      (hphiSpace.differentiable (by simp) (w.1, g w.2))
    have hspaceCancel : ρ⁻¹ • (w.1 - y) = z.1 := by
      change ρ⁻¹ • ((y + ρ • z.1) - y) = z.1
      ext i
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply]
      change ρ⁻¹ * (y i + ρ * z.1 i - y i) = z.1 i
      rw [show y i + ρ * z.1 i - y i = ρ * z.1 i by ring]
      rw [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
    have htimeCancel : g (t z.2) = z.2 :=
      (dr85_time_coherence (s := s) hT).2.2.1 z.2 hz.2
    have htimeAtW : g w.2 = z.2 := by
      change g (t z.2) = z.2
      exact htimeCancel
    have hprepoint : (ρ⁻¹ • (w.1 - y), g w.2) = z :=
      Prod.ext hspaceCancel htimeCancel
    have hphiValue : phiSpace (w.1, g w.2) = φ.val z := by
      simpa [phiSpace, PParabolic.Equation.LocalEnergy.Scaling.pushedTest] using
        congrArg φ.val hprepoint
    have hphiTime :
        fderiv ℝ phiSpace (w.1, g w.2) (0, 1) =
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
      have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.testTimeDerivative_pushedTest
        y 0 ρ 1 φ.property.1 (w.1, g w.2)
      change PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phiSpace (w.1, g w.2) = _ at h
      simpa [phiSpace, PParabolic.Equation.LocalEnergy.Scaling.pushedTest,
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hspaceCancel, htimeAtW] using h
    have hdenEq : s + T - t z.2 = T * Real.exp (-z.2) := by
      dsimp [t, dr85Time]
      ring
    have hJpos : 0 < T * Real.exp (-z.2) := mul_pos hT (Real.exp_pos _)
    have hdgEq : dr85Dg s T (t z.2) = (T * Real.exp (-z.2))⁻¹ := by
      dsimp [dr85Dg]
      rw [hdenEq]
    have hampVal : amp w.2 = Real.exp (z.2 / a) := by
      change Real.exp (g (t z.2) / a) = _
      rw [htimeCancel]
    have htimeFormula :
        PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val w =
          Real.exp (z.2 / a) / (T * Real.exp (-z.2)) *
            (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z + a⁻¹ * φ.val z) := by
      calc
        _ = fderiv ℝ body w (0, 1) := by
          change fderiv ℝ ψ.val w (0, 1) = _
          rw [hfd.fderiv]
        _ = deriv amp w.2 * phiSpace (w.1, g w.2) +
              amp w.2 * (deriv g w.2 *
                fderiv ℝ phiSpace (w.1, g w.2) (0, 1)) := hscalar.1
        _ = _ := by
          rw [hampDer.deriv, htimeDer.deriv, hphiValue, hphiTime,
            hampVal, hdgEq]
          field_simp [ne_of_gt hJpos, ne_of_gt ha]
          ring
    simpa [w, a, T] using htimeFormula
  · intro z hz
    let w := F z
    have hwJ : w.2 ∈ J := by
      change dr85Time s T z.2 ∈ Ioo s (s + T)
      exact (dr85_time_coherence (s := s) hT).1 z.2 hz.2
    have hwSt : w ∈ St := ⟨Set.mem_univ _, hwJ⟩
    have hevent : (ψ.val) =ᶠ[𝓝 w] body := by
      filter_upwards [hStopen.mem_nhds hwSt] with q hq
      exact hbodyJ q hq.2
    have hbodyAt : ContDiffWithinAt ℝ ∞ body St w := hbodySmooth w hwSt
    have hbodyDiff : DifferentiableAt ℝ body w :=
      (hbodyAt.contDiffAt (hStopen.mem_nhds hwSt)).differentiableAt (by simp)
    have hfd : HasFDerivAt ψ.val (fderiv ℝ body w) w :=
      hbodyDiff.hasFDerivAt.congr_of_eventuallyEq hevent
    have htimeDer : HasDerivAt g (dr85Dg s T w.2) w.2 :=
      dr85_inverse_deriv hT hwJ
    have hampDer : HasDerivAt amp (amp w.2 * (dr85Dg s T w.2) / a) w.2 := by
      have h := (Real.hasDerivAt_exp (g w.2 / a)).comp w.2
        (htimeDer.div_const a)
      simpa [amp, Function.comp_def, div_eq_mul_inv, mul_assoc,
        mul_left_comm, mul_comm] using h
    have hscalar := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.scalar_time_chart_product_fderiv
      amp g phiSpace w.1 w.2 hampDer.differentiableAt htimeDer.differentiableAt
      (hphiSpace.differentiable (by simp) (w.1, g w.2))
    have hspaceCancel : ρ⁻¹ • (w.1 - y) = z.1 := by
      change ρ⁻¹ • ((y + ρ • z.1) - y) = z.1
      ext i
      simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply]
      change ρ⁻¹ * (y i + ρ * z.1 i - y i) = z.1 i
      rw [show y i + ρ * z.1 i - y i = ρ * z.1 i by ring]
      rw [← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
    have htimeCancel : g (t z.2) = z.2 :=
      (dr85_time_coherence (s := s) hT).2.2.1 z.2 hz.2
    have htimeAtW : g w.2 = z.2 := by
      change g (t z.2) = z.2
      exact htimeCancel
    have hprepoint : (ρ⁻¹ • (w.1 - y), g w.2) = z :=
      Prod.ext hspaceCancel htimeCancel
    have hphiGrad :
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phiSpace (w.1, g w.2) =
          ρ⁻¹ • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z := by
      have h := PParabolic.Equation.Internal.LocalEnergy.Scaling.testSpatialGradient_pushedTest
        y 0 ρ 1 φ.property.1 (w.1, g w.2)
      simpa [phiSpace, PParabolic.Equation.LocalEnergy.Scaling.pushedTest,
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient, hspaceCancel, htimeAtW] using h
    have hampVal : amp w.2 = Real.exp (z.2 / a) := by
      change Real.exp (g (t z.2) / a) = _
      rw [htimeCancel]
    unfold PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
    apply PiLp.ext
    intro i
    change fderiv ℝ ψ.val w (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
      (ρ⁻¹ * Real.exp (z.2 / a)) *
        fderiv ℝ φ.val z (PParabolic.FunctionSpaces.Internal.basisVec i, 0)
    rw [hfd.fderiv, hscalar.2 i]
    have hi := congrArg (fun v : PParabolic.HilbertVec n => v i) hphiGrad
    change fderiv ℝ phiSpace (w.1, g w.2) (PParabolic.FunctionSpaces.Internal.basisVec i, 0) =
      ρ⁻¹ * fderiv ℝ φ.val z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) at hi
    rw [hampVal, hi]
    ring

private theorem dr85_chart_integral_change_finite {n : ℕ} (y : PParabolic.Space n)
    {s T ρ B : ℝ} (hT : 0 < T) (hρ : 0 < ρ) (_hB : 0 < B)
    (himage : dr85Time s T '' Ioo 0 B =
      Ioo s (dr85Time s T B)) (f : PParabolic.Space n × ℝ → ℝ)
    (hsource : Integrable f (volume.restrict
      (dr85Cube (16 * ρ) y ×ˢ Ioo s (dr85Time s T B))))
    (htransformed : Integrable
      (fun z : PParabolic.Space n × ℝ => ρ ^ n * (dr85Dt T z.2 *
        f (y + ρ • z.1, dr85Time s T z.2)))
      (volume.restrict (dr85Cube 16 0 ×ˢ Ioo 0 B))) :
    (∫ z in dr85Cube (16 * ρ) y ×ˢ Ioo s (dr85Time s T B), f z) =
      ∫ z in dr85Cube 16 0 ×ˢ Ioo 0 B, ρ ^ n *
        (dr85Dt T z.2 * f (y + ρ • z.1, dr85Time s T z.2)) := by
  let D : Set (PParabolic.Space n) := dr85Cube (16 * ρ) y
  let Ω : Set (PParabolic.Space n) := dr85Cube 16 0
  let I : Set ℝ := Ioo 0 B
  let J : Set ℝ := Ioo s (dr85Time s T B)
  have hmeasureD : volume.restrict (D ×ˢ J) =
      (volume.restrict D).prod (volume.restrict J) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeasureΩ : volume.restrict (Ω ×ˢ I) =
      (volume.restrict Ω).prod (volume.restrict I) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hsourceProd : Integrable f ((volume.restrict D).prod
      (volume.restrict J)) := by
    rw [hmeasureD] at hsource
    exact hsource
  have htransProd : Integrable
      (fun z : PParabolic.Space n × ℝ => ρ ^ n * (dr85Dt T z.2 *
        f (y + ρ • z.1, dr85Time s T z.2)))
      ((volume.restrict Ω).prod (volume.restrict I)) := by
    rw [hmeasureΩ] at htransformed
    exact htransformed
  have htime (x : PParabolic.Space n) :
      (∫ r in J, f (x,r)) =
        ∫ τ in I, dr85Dt T τ * f (x,dr85Time s T τ) := by
    have hderiv (τ : ℝ) (hτ : τ ∈ I) :
        HasDerivWithinAt (dr85Time s T) (dr85Dt T τ) I τ := by
      exact (dr85_log_time_deriv (s := s) (T := T)).hasDerivWithinAt
    have hinj : Set.InjOn (dr85Time s T) I := by
      intro τ hτ σ hσ heq
      have hleft := (dr85_time_coherence (s := s) hT).2.2.1 τ
        (Set.mem_Ioi.mpr hτ.1)
      have hright := (dr85_time_coherence (s := s) hT).2.2.1 σ
        (Set.mem_Ioi.mpr hσ.1)
      rw [heq] at hleft
      exact hleft.symm.trans hright
    have hpos (τ : ℝ) (hτ : τ ∈ I) : 0 < dr85Dt T τ :=
      mul_pos hT (Real.exp_pos _)
    simpa [I, J] using
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.integral_nonlinear_time_change
        (a := 0) (b := B) (c := s) (d := dr85Time s T B)
        (f := dr85Time s T) (f' := dr85Dt T) (g := fun r => f (x,r))
        himage hderiv hinj hpos
  have hpre : (fun x : PParabolic.Space n => y + ρ • x) ⁻¹' D = Ω := by
    ext x
    simp only [D, Ω, Set.mem_preimage, dr85Cube]
    constructor
    · intro hx i
      have hxi : |y i + ρ * x i - y i| < 16 * ρ := by
        simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hx i
      have hlinear : y i + ρ * x i - y i = ρ * x i := by ring
      rw [hlinear] at hxi
      rw [abs_mul, abs_of_pos hρ] at hxi
      have hdiv := (div_lt_iff₀ hρ).2 hxi
      have hbound : |x i| < 16 := calc
        |x i| = ρ * |x i| / ρ := by field_simp [hρ.ne']
        _ < 16 := hdiv
      simpa only [Pi.zero_apply, sub_zero] using hbound
    · intro hx i
      have hi : |x i| < 16 := by simpa using hx i
      have hmul := mul_lt_mul_of_pos_left hi hρ
      change |y i + ρ * x i - y i| < 16 * ρ
      rw [show y i + ρ * x i - y i = ρ * x i by ring,
        abs_mul, abs_of_pos hρ]
      calc
        ρ * |x i| < ρ * 16 := hmul
        _ = 16 * ρ := by ring
  have hiter :
      (∫ z in D ×ˢ J, f z) = ∫ x in D, ∫ r in J, f (x,r) := by
    rw [hmeasureD]
    exact integral_prod f hsourceProd
  rw [hiter]
  calc
    _ = ∫ x in D, ∫ τ in I,
          dr85Dt T τ * f (x, dr85Time s T τ) := by
      congr 1
      ext x
      exact htime x
    _ = ρ ^ n * ∫ z in Ω, ∫ τ in I,
          dr85Dt T τ * f (y + ρ • z, dr85Time s T τ) := by
      have hspace := PParabolic.Equation.Internal.LocalEnergy.Scaling.integral_affineSpace
        y hρ D (fun x => ∫ τ in I,
          dr85Dt T τ * f (x, dr85Time s T τ))
      have hpre' : PParabolic.Equation.LocalEnergy.Scaling.affineSpace y ρ ⁻¹' D = Ω := by
        change (fun x : PParabolic.Space n => y + ρ • x) ⁻¹' D = Ω
        exact hpre
      rw [hpre'] at hspace
      have hpownz : ρ ^ n ≠ 0 := (pow_pos hρ n).ne'
      have hspace' :
          (∫ z in Ω, ∫ τ in I,
            dr85Dt T τ * f (y + ρ • z, dr85Time s T τ)) =
            (ρ ^ n)⁻¹ * ∫ x in D, ∫ τ in I,
              dr85Dt T τ * f (x, dr85Time s T τ) := by
        simpa [PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hspace
      calc
        _ = ρ ^ n * ((ρ ^ n)⁻¹ *
            ∫ x in D, ∫ τ in I,
              dr85Dt T τ * f (x, dr85Time s T τ)) := by field_simp
        _ = _ := by rw [← hspace']
    _ = ∫ z in Ω ×ˢ I,
          ρ ^ n * (dr85Dt T z.2 *
            f (y + ρ • z.1, dr85Time s T z.2)) := by
      rw [hmeasureΩ, integral_prod _ htransProd]
      simp only [integral_const_mul]

private theorem dr85_flux_coefficient {p M ρ δ T τ : ℝ}
    (_hp : 1 < p) (hp2 : p < 2) (hM : 0 < M) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hT : T = δ * M ^ (2 - p) * ρ ^ p) :
    δ * (ρ * Real.exp (τ / (2 - p)) / M) ^ (p - 1) =
      T * Real.exp (-τ) * Real.exp (τ / (2 - p)) / (M * ρ) := by
  have ha : 0 < 2 - p := by linarith
  have hρpow : ρ ^ p / ρ = ρ ^ (p - 1) := by
    calc
      ρ ^ p / ρ = ρ ^ p / ρ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ρ ^ (p - 1) := by rw [← Real.rpow_sub hρ p 1]
  have hMdiv : M ^ (2 - p) / M = M ^ (1 - p) := by
    calc
      M ^ (2 - p) / M = M ^ (2 - p) / M ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = M ^ ((2 - p) - 1) := by rw [← Real.rpow_sub hM (2 - p) 1]
      _ = M ^ (1 - p) := by rw [show (2 - p) - 1 = 1 - p by ring]
  have hMpow : M ^ (1 - p) = (M ^ (p - 1))⁻¹ := by
    rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg hM.le]
  have hEpow : (Real.exp (τ / (2 - p))) ^ (p - 1) =
      Real.exp ((τ / (2 - p)) * (p - 1)) := by
    rw [← Real.exp_mul]
  have hEalg : Real.exp ((τ / (2 - p)) * (p - 1)) =
      Real.exp (-τ) * Real.exp (τ / (2 - p)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hscale : (ρ * Real.exp (τ / (2 - p)) / M) ^ (p - 1) =
      ρ ^ (p - 1) * (Real.exp (τ / (2 - p))) ^ (p - 1) / M ^ (p - 1) := by
    rw [Real.div_rpow (le_of_lt (mul_pos hρ (Real.exp_pos _))) hM.le,
      Real.mul_rpow hρ.le (Real.exp_pos _).le]
  calc
    _ = δ * (ρ ^ (p - 1) * (Real.exp (τ / (2 - p))) ^ (p - 1) /
        M ^ (p - 1)) := by rw [hscale]
    _ = δ * ρ ^ (p - 1) * (Real.exp (-τ) * Real.exp (τ / (2 - p))) *
        (M ^ (p - 1))⁻¹ := by rw [hEpow, hEalg]; ring
    _ = T * Real.exp (-τ) * Real.exp (τ / (2 - p)) / (M * ρ) := by
      rw [hT]
      calc
        _ = δ * ρ ^ (p - 1) * (Real.exp (-τ) * Real.exp (τ / (2 - p))) *
            M ^ (1 - p) := by rw [← hMpow]
        _ = δ * (M ^ (2 - p) / M) * (ρ ^ p / ρ) *
            (Real.exp (-τ) * Real.exp (τ / (2 - p))) := by
              rw [← hMdiv, ← hρpow]
              ring
        _ = _ := by field_simp [ne_of_gt hM, ne_of_gt hρ]

private theorem dr85_source_flux_delta {p M ρ δ T τ : ℝ}
    (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ)
    (hT : T = δ * M ^ (2 - p) * ρ ^ p) (hp : p < 2) :
    T * M ^ (p - 2) * ρ ^ (-p) * Real.exp (-τ) *
      Real.exp ((2 - p) * τ / (2 - p)) = δ := by
  have ha : 0 < 2 - p := by linarith
  have hMpow : M ^ (p - 2) = (M ^ (2 - p))⁻¹ := by
    rw [show p - 2 = -(2 - p) by ring, Real.rpow_neg hM.le]
  have hρpow : ρ ^ (-p) = (ρ ^ p)⁻¹ := by
    rw [show -p = -p by rfl, Real.rpow_neg hρ.le]
  have hexp : Real.exp (-τ) * Real.exp ((2 - p) * τ / (2 - p)) = 1 := by
    have harg : (2 - p) * τ / (2 - p) = τ := by
      field_simp [ne_of_gt ha]
    rw [harg, ← Real.exp_add]
    simp
  rw [hT, hMpow, hρpow]
  calc
    _ = δ * M ^ (2 - p) * ρ ^ p * (M ^ (2 - p))⁻¹ *
        (ρ ^ p)⁻¹ * (Real.exp (-τ) *
          Real.exp ((2 - p) * τ / (2 - p))) := by ring
    _ = δ * M ^ (2 - p) * ρ ^ p * (M ^ (2 - p))⁻¹ *
        (ρ ^ p)⁻¹ := by rw [hexp, mul_one]
    _ = δ := by
      field_simp [ne_of_gt hM, ne_of_gt hρ,
        (Real.rpow_pos_of_pos hM (2 - p)).ne',
        (Real.rpow_pos_of_pos hρ p).ne']

private theorem dr85_weak_integrand_balance_pointwise {n : ℕ}
    (p : PParabolic.Exponent) (M ρ δ T τ : ℝ) (hM : 0 < M) (hρ : 0 < ρ)
    (hδ : 0 < δ) (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (hT : T = δ * M ^ (2 - p.val) * ρ ^ p.val)
    (u : ℝ) (G : PParabolic.HilbertVec n) (φ φτ : ℝ) (gradφ : PParabolic.HilbertVec n)
    (ψt : ℝ) (gradψ : PParabolic.HilbertVec n)
    (hψt : ψt = Real.exp (τ / (2 - p.val)) /
      (T * Real.exp (-τ)) * (φτ + (2 - p.val)⁻¹ * φ))
    (hgradψ : gradψ = (ρ⁻¹ * Real.exp (τ / (2 - p.val))) • gradφ) :
    -(M⁻¹ * Real.exp (τ / (2 - p.val)) * u) * φτ +
        δ * inner ℝ (PParabolic.Equation.pFlux p ((ρ * (M⁻¹ * Real.exp (τ / (2 - p.val)))) • G)) gradφ -
          (2 - p.val)⁻¹ * (M⁻¹ * Real.exp (τ / (2 - p.val)) * u) * φ =
      (T * Real.exp (-τ) / M) *
        (-u * ψt + inner ℝ (PParabolic.Equation.pFlux p G) gradψ) := by
  let a : ℝ := 2 - p.val
  let A : ℝ := Real.exp (τ / a)
  let J : ℝ := T * Real.exp (-τ)
  have ha : 0 < a := by dsimp [a]; linarith
  have hA : 0 < A := by dsimp [A]; exact Real.exp_pos _
  have hTpos : 0 < T := by
    rw [hT]
    exact mul_pos (mul_pos hδ (Real.rpow_pos_of_pos hM _))
      (Real.rpow_pos_of_pos hρ _)
  have hJ : 0 < J := by
    dsimp [J]
    exact mul_pos hTpos (Real.exp_pos _)
  have hscale : 0 < ρ * (M⁻¹ * A) := mul_pos hρ (mul_pos (inv_pos.mpr hM) hA)
  have hflux := PParabolic.Equation.Internal.LocalEnergy.Scaling.pFlux_smul_pos p hscale G
  have hcoeff := dr85_flux_coefficient (p := p.val) (M := M) (ρ := ρ)
    (δ := δ) (T := T) (τ := τ) hp1 hp2 hM hρ hδ hT
  have hcoeff' : δ * (ρ * (M⁻¹ * A)) ^ (p.val - 1) =
      J / M * (ρ⁻¹ * A) := by
    convert hcoeff using 1 <;> dsimp [J, A, a] <;>
      field_simp [ne_of_gt hM, ne_of_gt hρ]
  rw [hψt, hgradψ, hflux, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, hcoeff']
  dsimp [a, A, J]
  field_simp [ne_of_gt hM, ne_of_gt hρ, ne_of_gt hJ]
  ring

private theorem dr85_raw_transformed_carrier {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (M ρ δ : ℝ) (hM : 0 < M) (hρ : 0 < ρ)
    (hδ : 0 < δ) (y : PParabolic.Space n) (s : ℝ) (U : Set (PParabolic.Space n × ℝ))
    (u : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hraw : PParabolic.IsWeakSupersolutionWith p U u G)
    (hVU : dr85Cube (16 * ρ) y ×ˢ
      Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val) ⊆ U) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (dr85Cube 16 0 ×ˢ Ioi (0 : ℝ))
      (fun z => M⁻¹ * Real.exp (z.2 / (2 - p.val)) *
        u (y + ρ • z.1,
          dr85Time s (δ * M ^ (2 - p.val) * ρ ^ p.val) z.2))
      (fun z => (ρ * (M⁻¹ * Real.exp (z.2 / (2 - p.val)))) •
        G (y + ρ • z.1,
          dr85Time s (δ * M ^ (2 - p.val) * ρ ^ p.val) z.2)) := by
  let a : ℝ := 2 - p.val
  let T : ℝ := δ * M ^ a * ρ ^ p.val
  let Ω : Set (PParabolic.Space n) := dr85Cube 16 0
  let I : Set ℝ := Ioi (0 : ℝ)
  let J : Set ℝ := Ioo s (s + T)
  let t : ℝ → ℝ := dr85Time s T
  let dt : ℝ → ℝ := dr85Dt T
  let A : ℝ → ℝ := dr85Amplitude M a
  let g : ℝ → ℝ := dr85Inv s T
  let dg : ℝ → ℝ := dr85Dg s T
  let V : Set (PParabolic.Space n × ℝ) := dr85Cube (16 * ρ) y ×ˢ J
  have hT : 0 < T := by
    dsimp [T]
    exact mul_pos (mul_pos hδ (Real.rpow_pos_of_pos hM _))
      (Real.rpow_pos_of_pos hρ _)
  have hΩopen : IsOpen Ω := by
    simpa [Ω, dr85Cube] using dr85_cube_isOpen 16 0
  have hI : IsOpen I := by dsimp [I]; exact isOpen_Ioi
  have hJopen : IsOpen J := by dsimp [J]; exact isOpen_Ioo
  have hVsubset : V ⊆ U := by
    simpa [V, J, T, a, dr85Time] using hVU
  have hrawV : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p V u G :=
    dr85_raw_carrier_restrict hVsubset hraw.1
  have hIbetween : ∀ x z y' : ℝ, x ∈ I → y' ∈ I → x ≤ z → z ≤ y' → z ∈ I := by
    intro x z y' hx hy' hxz hzy'
    exact Set.mem_Ioi.mpr (lt_of_lt_of_le hx hxz)
  have hJbetween : ∀ x z y' : ℝ, x ∈ J → y' ∈ J → x ≤ z → z ≤ y' → z ∈ J := by
    intro x z y' hx hy' hxz hzy'
    exact ⟨lt_of_lt_of_le hx.1 hxz, lt_of_le_of_lt hzy' hy'.2⟩
  have htC1 : ContDiffOn ℝ 1 t I := by
    change ContDiffOn ℝ 1
      (fun τ : ℝ => s + T * (1 - Real.exp (-τ))) (Ioi 0)
    fun_prop
  have hgC1 : ContDiffOn ℝ 1 g J := by
    have hden : ContDiffOn ℝ 1 (fun r : ℝ => s + T - r) J := by fun_prop
    have hden_ne : ∀ r ∈ J, (s + T - r) ≠ 0 := by
      intro r hr
      exact ne_of_gt (by linarith [hr.2])
    have hdenInv := hden.inv hden_ne
    have hratio : ContDiffOn ℝ 1 (fun r : ℝ => T / (s + T - r)) J := by
      simpa [div_eq_mul_inv] using
        (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ => T) J).mul hdenInv
    have hratio_pos : ∀ r ∈ J, 0 < T / (s + T - r) := by
      intro r hr
      exact div_pos hT (by linarith [hr.2])
    have hlog := hratio.log (fun r hr => ne_of_gt (hratio_pos r hr))
    change ContDiffOn ℝ 1 (fun r : ℝ => Real.log (T / (s + T - r))) J
    exact hlog
  have hgt : ∀ τ ∈ I, g (t τ) = τ := by
    intro τ hτ
    exact (dr85_time_coherence (s := s) hT).2.2.1 τ hτ
  have htg : ∀ r ∈ J, t (g r) = r := by
    intro r hr
    exact (dr85_time_coherence (s := s) hT).2.2.2 r hr
  have hgder : ∀ r ∈ J, HasDerivAt g (dg r) r := by
    intro r hr
    exact dr85_inverse_deriv hT hr
  have hdgcont : ContinuousOn dg J := by
    have hden : ContinuousOn (fun r : ℝ => s + T - r) J := by fun_prop
    have hden_ne : ∀ r ∈ J, (s + T - r) ≠ 0 := by
      intro r hr
      exact ne_of_gt (by linarith [hr.2])
    change ContinuousOn (fun r : ℝ => (s + T - r)⁻¹) J
    exact hden.inv₀ hden_ne
  have hdtcont : ContinuousOn dt I := by
    change ContinuousOn (fun τ : ℝ => T * Real.exp (-τ)) (Ioi 0)
    fun_prop
  have hAcont : ContinuousOn A I := by
    change ContinuousOn (fun τ : ℝ => M⁻¹ * Real.exp (τ / a)) (Ioi 0)
    fun_prop
  have htmono : StrictMonoOn t I := by
    intro τ₁ hτ₁ τ₂ hτ₂ hτ
    have hexp : Real.exp (-τ₂) < Real.exp (-τ₁) :=
      Real.exp_lt_exp.mpr (by linarith)
    dsimp [t, dr85Time]
    nlinarith [mul_pos hT (sub_pos.mpr hexp)]
  have htimage : t '' I = J := by
    dsimp [t, I, J]
    exact dr85_time_image hT
  have htder : ∀ τ ∈ I, HasDerivAt t (dt τ) τ := by
    intro τ hτ
    exact dr85_log_time_deriv
  have hdtpos : ∀ τ ∈ I, 0 < dt τ := by
    intro τ hτ
    exact mul_pos hT (Real.exp_pos _)
  have hApos : ∀ τ ∈ I, 0 < A τ := by
    intro τ hτ
    exact mul_pos (inv_pos.mpr hM) (Real.exp_pos _)
  have hmap : V = (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, t z.2)) ''
      (Ω ×ˢ I) := by
    simpa [V, Ω, I, J, t, dr85Time] using
      (dr85_space_time_image y hρ hT s).symm
  exact (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr813_raw_carrier p Ω V hΩopen y hρ I J hI hJbetween
    t dt A g dg htC1 hgC1 hgt htg hgder hdgcont hJopen hdtcont hAcont
    htmono htimage htder hdtpos hApos hmap u G hrawV hn hIbetween).2.1

private theorem dr85_step2_claim1 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (_hp1 : 1 < p.val) (hp2 : p.val < 2) (M ρ δ : ℝ)
    (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ) (y : PParabolic.Space n) (s : ℝ)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) :
    ({x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ
      Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val) ⊆ U) →
    let a : ℝ := 2 - p.val
    let T : ℝ := δ * M ^ a * ρ ^ p.val
    let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
    let I : Set ℝ := Ioi (0 : ℝ)
    let t : ℝ → ℝ := fun τ => s + T * (1 - Real.exp (-τ))
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (y + ρ • z.1, t z.2)
    let v : PParabolic.Space n × ℝ → ℝ := fun z => M⁻¹ * Real.exp (z.2 / a) * u (F z)
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U u G ∧
      let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        (ρ * (M⁻¹ * Real.exp (z.2 / a))) • G (F z)
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ I) v H ∧
      ∀ φ : PParabolic.Analysis.smoothTestSubmodule (Ω ×ˢ I), (∀ z, 0 ≤ φ.val z) →
      ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
        (∀ w, 0 ≤ ψ.val w) ∧
        tsupport ψ.val ⊆
          {x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ
            Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val) ∧
        (∀ z ∈ Ω ×ˢ I, ψ.val (F z) = Real.exp (z.2 / a) * φ.val z) ∧
        (∀ z ∈ Ω ×ˢ I,
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val (F z) =
            Real.exp (z.2 / a) / (T * Real.exp (-z.2)) *
              (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z + a⁻¹ * φ.val z)) ∧
        (∀ z ∈ Ω ×ˢ I,
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val (F z) =
            (ρ⁻¹ * Real.exp (z.2 / a)) •
              PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∧
        (∀ z ∈ Ω ×ˢ I, u (F z) = M * Real.exp (-z.2 / a) * v z) ∧
        (∀ z ∈ Ω ×ˢ I,
          G (F z) = (M * ρ⁻¹ * Real.exp (-z.2 / a)) • H z) ∧
        (∀ τ, T * M ^ (p.val - 2) * ρ ^ (-p.val) * Real.exp (-τ) *
          Real.exp ((2 - p.val) * τ / a) = δ) ∧
        0 ≤ ∫ z in Ω ×ˢ I,
          -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
            δ * inner ℝ (PParabolic.Equation.pFlux p (H z))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
            a⁻¹ * v z * φ.val z := by
  intro hVU a T Ω I t F v
  have ha : 0 < a := by dsimp [a]; linarith
  have hT : 0 < T := by
    dsimp [T]
    exact mul_pos (mul_pos hδ (Real.rpow_pos_of_pos hM _))
      (Real.rpow_pos_of_pos hρ _)
  have hΩopen : IsOpen Ω := by
    simpa [Ω, dr85Cube] using dr85_cube_isOpen 16 0
  have hΩopen0 : IsOpen (dr85Cube (n := n) 16 (0 : PParabolic.Space n)) := by
    simpa [Ω, dr85Cube] using hΩopen
  have hDomainOpen : IsOpen
      (dr85Cube (n := n) 16 (0 : PParabolic.Space n) ×ˢ Ioi (0 : ℝ)) :=
    hΩopen0.prod isOpen_Ioi
  obtain ⟨G, hraw⟩ :=
    PParabolic.Regularity.Internal.dr1_1_raw_witness_of_weak_supersolution p U hU u hu
  have hcarrier := dr85_raw_transformed_carrier hn p M ρ δ hM hρ hδ y s
    U u G hraw (by simpa [a, T, dr85Cube] using hVU)
  refine ⟨G, hraw, ?_⟩
  intro H
  refine ⟨?_, ?_⟩
  · simpa [Ω, I, a, T, F, t, v, H, dr85Time, dr85Cube] using hcarrier
  · intro φ hφnonneg
    let φ0 : PParabolic.Analysis.smoothTestSubmodule
        (dr85Cube (n := n) 16 (0 : PParabolic.Space n) ×ˢ Ioi (0 : ℝ)) := by
      refine ⟨φ.val, φ.property.1, φ.property.2.1, ?_⟩
      intro z hzK
      have hz' : z ∈ Ω ×ˢ I := φ.property.2.2 hzK
      simpa [Ω, I, dr85Cube] using hz'
    have hφnonneg0 : ∀ z, 0 ≤ φ0.val z := by
      intro z
      exact hφnonneg z
    obtain ⟨ψ, hψnonneg, _hψsupport, hψsupportImage, hψvalue,
        hψtime, hψgrad⟩ := dr85_test_derivatives p M ρ δ hp2 hM hρ hδ y s
          hU (by simpa [a, T, dr85Cube] using hVU) φ0 hφnonneg0
    let K : Set (PParabolic.Space n × ℝ) := tsupport φ0.val
    let Ktime : Set ℝ := Prod.snd '' K
    have hKcompact : IsCompact K := φ0.property.2.1
    have hKtimeCompact : IsCompact Ktime := hKcompact.image continuous_snd
    let B : ℝ := max 1 (sSup Ktime + 1)
    have hB : 0 < B := by
      dsimp [B]
      exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hKtimeBound (τ : ℝ) (hτ : τ ∈ Ktime) : τ < B := by
      have hτsup : τ ≤ sSup Ktime := le_csSup hKtimeCompact.bddAbove hτ
      have hsupB : sSup Ktime + 1 ≤ B := le_max_right _ _
      dsimp [B]
      linarith
    have hfiniteImage : dr85Time s T '' Ioo (0 : ℝ) B =
        Ioo s (dr85Time s T B) := dr85_time_finite_image hT hB
    have htimeB : dr85Time s T B < s + T :=
      ((dr85_time_coherence (s := s) hT).1 B (Set.mem_Ioi.mpr hB)).2
    have hKfinite : K ⊆ {x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioo 0 B := by
      intro z hz
      have hzΩI := φ0.property.2.2 hz
      have hzΩ : z.1 ∈ {x : PParabolic.Space n | ∀ i, |x i| < 16} := by
        simpa [dr85Cube] using hzΩI.1
      have hztime : z.2 ∈ Ktime := ⟨z, hz, rfl⟩
      change z.1 ∈ {x : PParabolic.Space n | ∀ i, |x i| < 16} ∧ z.2 ∈ Ioo 0 B
      exact ⟨hzΩ, ⟨hzΩI.2, hKtimeBound z.2 hztime⟩⟩
    have hψsupportFinite : tsupport ψ.val ⊆
        {x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ
          Ioo s (dr85Time s T B) := by
      intro w hw
      obtain ⟨z, hzK, hFz⟩ := hψsupportImage hw
      have hzΩI := φ0.property.2.2 hzK
      have hztime : z.2 ∈ Ktime := ⟨z, hzK, rfl⟩
      have hzB : z.2 < B := hKtimeBound z.2 hztime
      have hspaceImage :
          (fun x : PParabolic.Space n => y + ρ • x) '' dr85Cube 16 0 =
            dr85Cube (16 * ρ) y := dr85_affine_cube_image y hρ
      have hwx : w.1 ∈ dr85Cube (16 * ρ) y := by
        rw [← hspaceImage]
        exact ⟨z.1, hzΩI.1, congrArg Prod.fst hFz⟩
      have hwt : w.2 ∈ Ioo s (dr85Time s T B) := by
        rw [← hfiniteImage]
        exact ⟨z.2, Set.mem_Ioo.mpr ⟨hzΩI.2, hzB⟩,
          congrArg Prod.snd hFz⟩
      exact ⟨hwx, hwt⟩
    have hfiniteSubsetU :
        dr85Cube (16 * ρ) y ×ˢ Ioo s (dr85Time s T B) ⊆ U := by
      intro w hw
      apply hVU
      exact ⟨hw.1, ⟨hw.2.1, lt_trans hw.2.2 htimeB⟩⟩
    let fSource : PParabolic.Space n × ℝ → ℝ :=
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G ψ.val
    have hsourceU : Integrable fSource (volume.restrict U) :=
      hraw.1.integrable_weakIntegrand hU ψ
    have hsourceFinite : Integrable fSource
        (volume.restrict
          (dr85Cube (16 * ρ) y ×ˢ Ioo s (dr85Time s T B))) :=
      hsourceU.mono_measure (Measure.restrict_mono hfiniteSubsetU le_rfl)
    have hsourceWeak : 0 ≤ ∫ z in U, fSource z := hraw.2 ψ hψnonneg
    have hsourceFull : (∫ z in U, fSource z) = ∫ z, fSource z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hzU
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G ψ.val
        (fun hzK => hzU (ψ.property.2.2 hzK))
    have hsourceFiniteFull :
        (∫ z in dr85Cube (16 * ρ) y ×ˢ Ioo s (dr85Time s T B), fSource z) =
          ∫ z, fSource z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G ψ.val
        (fun hzK => hz (hψsupportFinite hzK))
    have hsourceIntegrals :
        (∫ z in U, fSource z) =
          ∫ z in dr85Cube (16 * ρ) y ×ˢ Ioo s (dr85Time s T B), fSource z :=
      hsourceFull.trans hsourceFiniteFull.symm
    let fDisplay : PParabolic.Space n × ℝ → ℝ := fun z =>
      -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ0.val z +
        δ * inner ℝ (PParabolic.Equation.pFlux p (H z))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ0.val z) -
        a⁻¹ * v z * φ0.val z
    have hdisplayFull : Integrable fDisplay
        (volume.restrict (Ω ×ˢ I)) := by
      have hW := hcarrier.integrable_weakIntegrand hDomainOpen φ0
      have hWfinite : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ0.val)
          (volume.restrict (Ω ×ˢ Ioo 0 B)) :=
        hW.mono_measure (Measure.restrict_mono (by
          intro z hz
          exact ⟨by simpa [Ω, dr85Cube] using hz.1,
            Set.mem_Ioi.mpr hz.2.1⟩) le_rfl)
      obtain ⟨hvK, _⟩ := hcarrier.integrableOn_compact hDomainOpen
        hKcompact φ0.property.2.2
      let μ := volume.restrict K
      have hdt : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ0.val) ∞ μ :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ0.property.1 φ0.property.2.1
          ∞ volume).restrict K
      have htimeK : Integrable
          (fun z => -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ0.val z) μ := by
        have hmeas : AEStronglyMeasurable
            (fun z => -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ0.val z) μ :=
          hvK.aestronglyMeasurable.neg.mul hdt.aestronglyMeasurable
        apply (hvK.norm.mul_of_top_right hdt.norm).mono' hmeas
        filter_upwards with z
        rw [norm_mul, norm_neg]
        exact le_of_eq (mul_comm _ _)
      have htimeSupport : Function.support
          (fun z => -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ0.val z) ⊆ K := by
        intro z hz
        by_contra hnot
        apply hz
        unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        have hderiv : fderiv ℝ φ0.val z = 0 :=
          fderiv_of_notMem_tsupport ℝ (fun hm => hnot hm)
        simp [hderiv]
      have htime : Integrable
          (fun z => -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ0.val z) volume :=
        (integrableOn_iff_integrable_of_support_subset htimeSupport).mp htimeK
      have htimeFinite : Integrable
          (fun z => -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ0.val z)
          (volume.restrict (Ω ×ˢ Ioo 0 B)) :=
        htime.mono_measure Measure.restrict_le_self
      have hfluxEq (z : PParabolic.Space n × ℝ) :
          PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v H φ0.val z -
            (-v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ0.val z) =
            inner ℝ (PParabolic.Equation.pFlux p (H z))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ0.val z) := by
        simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
      have hflux : Integrable
          (fun z => inner ℝ (PParabolic.Equation.pFlux p (H z))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ0.val z))
          (volume.restrict (Ω ×ˢ Ioo 0 B)) :=
        (hWfinite.sub htimeFinite).congr (Filter.Eventually.of_forall hfluxEq)
      have hvalue := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.Raw.HasEnergyOnOpen.integrable_value_mul_test
        hDomainOpen hcarrier φ0
      have hvalueFinite : Integrable (fun z => v z * φ0.val z)
          (volume.restrict (Ω ×ˢ Ioo 0 B)) :=
        hvalue.mono_measure (Measure.restrict_mono (by
          intro z hz
          exact ⟨by simpa [Ω, dr85Cube] using hz.1,
            Set.mem_Ioi.mpr hz.2.1⟩) le_rfl)
      have hdisplayFinite : Integrable fDisplay
          (volume.restrict (Ω ×ˢ Ioo 0 B)) := by
        have h := htimeFinite.add (hflux.const_mul δ)
        have h' := h.add (hvalueFinite.const_mul (-a⁻¹))
        exact h'.congr (Filter.Eventually.of_forall fun z => by
          simp [fDisplay]
          ring)
      have hdisplaySupport : Function.support fDisplay ⊆ K := by
        intro z hz
        by_contra hnot
        apply hz
        have hφzero : φ0.val z = 0 := image_eq_zero_of_notMem_tsupport hnot
        have htimeZero : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ0.val z = 0 := by
          rw [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative,
            fderiv_of_notMem_tsupport ℝ (fun hm => hnot hm), zero_apply]
        have hgradZero : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ0.val z = 0 := by
          unfold PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          apply PiLp.ext
          intro i
          rw [fderiv_of_notMem_tsupport ℝ (fun hm => hnot hm)]
          simp
        simp [fDisplay, hφzero, htimeZero, hgradZero]
      have hKsubsetDisplay : K ⊆ Ω ×ˢ Ioo 0 B := by
        simpa [Ω, dr85Cube] using hKfinite
      have hdisplayK : Integrable fDisplay (volume.restrict K) :=
        hdisplayFinite.mono_measure
          (Measure.restrict_mono hKsubsetDisplay le_rfl)
      have hdisplayVolume : Integrable fDisplay volume :=
        (integrableOn_iff_integrable_of_support_subset hdisplaySupport).mp
          hdisplayK
      exact hdisplayVolume.mono_measure Measure.restrict_le_self
    have hdisplayFinite : Integrable fDisplay
        (volume.restrict (Ω ×ˢ Ioo 0 B)) := by
      exact hdisplayFull.mono_measure
        (Measure.restrict_mono (by
          intro z hz
          exact ⟨hz.1, Set.mem_Ioi.mpr hz.2.1⟩) le_rfl)
    have hpointwise (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω ×ˢ I) :
        fDisplay z = (dr85Dt T z.2 / M) * fSource (F z) := by
      have hz0 : z ∈ dr85Cube 16 0 ×ˢ Ioi (0 : ℝ) := by
        simpa [Ω, I, dr85Cube] using hz
      have h := dr85_weak_integrand_balance_pointwise p M ρ δ T z.2
        hM hρ hδ _hp1 hp2 (by dsimp [T, a])
        (u (F z)) (G (F z)) (φ0.val z)
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ0.val z)
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ0.val z)
        (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val (F z))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val (F z))
        (hψtime z hz0) (hψgrad z hz0)
      simpa [fDisplay, fSource, v, H, F, t, a, T, dr85Dt, dr85Amplitude,
        dr85Time, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand] using h
    have hweightedPointwise (z : PParabolic.Space n × ℝ) (hz : z ∈ Ω ×ˢ Ioo 0 B) :
        ρ ^ n * (dr85Dt T z.2 * fSource (F z)) =
          (ρ ^ n * M) * fDisplay z := by
      rw [hpointwise z ⟨hz.1, Set.mem_Ioi.mpr hz.2.1⟩]
      field_simp [ne_of_gt hM]
    have hweightedIntegrable : Integrable
        (fun z : PParabolic.Space n × ℝ => ρ ^ n * (dr85Dt T z.2 * fSource (F z)))
        (volume.restrict (Ω ×ˢ Ioo 0 B)) :=
      (hdisplayFinite.const_mul (ρ ^ n * M)).congr (by
        filter_upwards [ae_restrict_mem (hΩopen.prod isOpen_Ioo).measurableSet]
          with z hz
        exact (hweightedPointwise z hz).symm)
    have hweightedIntegrable0 : Integrable
        (fun z : PParabolic.Space n × ℝ => ρ ^ n * (dr85Dt T z.2 *
          fSource (y + ρ • z.1, dr85Time s T z.2)))
        (volume.restrict (dr85Cube 16 0 ×ˢ Ioo 0 B)) := by
      simpa [Ω, dr85Cube, F, t, dr85Time] using hweightedIntegrable
    have hchart := dr85_chart_integral_change_finite y hT hρ hB hfiniteImage
      fSource hsourceFinite hweightedIntegrable0
    have hchange :
        (∫ z in dr85Cube (16 * ρ) y ×ˢ Ioo s (dr85Time s T B), fSource z) =
          (ρ ^ n * M) * ∫ z in Ω ×ˢ Ioo 0 B, fDisplay z := by
      calc
        _ = ∫ z in Ω ×ˢ Ioo 0 B,
            ρ ^ n * (dr85Dt T z.2 * fSource (F z)) := by
              simpa [Ω, dr85Cube, F, t, dr85Time] using hchart
        _ = ∫ z in Ω ×ˢ Ioo 0 B, (ρ ^ n * M) * fDisplay z := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (hΩopen.prod isOpen_Ioo).measurableSet]
            with z hz
          exact hweightedPointwise z hz
        _ = (ρ ^ n * M) * ∫ z in Ω ×ˢ Ioo 0 B, fDisplay z := by
          rw [integral_const_mul]
    have hsourceToDisplay :
        (∫ z in U, fSource z) =
          (ρ ^ n * M) * ∫ z in Ω ×ˢ Ioo 0 B, fDisplay z :=
      hsourceIntegrals.trans hchange
    have hsourceScaled :
        0 ≤ (ρ ^ n * M) * ∫ z in Ω ×ˢ Ioo 0 B, fDisplay z := by
      rw [← hsourceToDisplay]
      exact hsourceWeak
    have hc : 0 < ρ ^ n * M := mul_pos (pow_pos hρ n) hM
    have htargetFinite : 0 ≤ ∫ z in Ω ×ˢ Ioo 0 B, fDisplay z := by
      by_contra hnot
      have hneg : ∫ z in Ω ×ˢ Ioo 0 B, fDisplay z < 0 := lt_of_not_ge hnot
      exact (not_le_of_gt (mul_neg_of_pos_of_neg hc hneg)) hsourceScaled
    have hdisplaySupportOuter : Function.support fDisplay ⊆ K := by
      intro z hz
      by_contra hnot
      apply hz
      have hφzero : φ0.val z = 0 := image_eq_zero_of_notMem_tsupport hnot
      have htimeZero : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ0.val z = 0 := by
        unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
        rw [fderiv_of_notMem_tsupport ℝ (fun hm => hnot hm), zero_apply]
      have hgradZero : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ0.val z = 0 := by
        unfold PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        apply PiLp.ext
        intro i
        rw [fderiv_of_notMem_tsupport ℝ (fun hm => hnot hm)]
        simp
      simp [fDisplay, hφzero, htimeZero, hgradZero]
    have hdisplayZeroOutside (z : PParabolic.Space n × ℝ) (hnot : z ∉ K) :
        fDisplay z = 0 := by
      by_contra hne
      have hs : z ∈ Function.support fDisplay := by
        change fDisplay z ≠ 0
        exact hne
      exact hnot (hdisplaySupportOuter hs)
    have hdisplayFullIntegral :
        (∫ z in Ω ×ˢ I, fDisplay z) =
          ∫ z in Ω ×ˢ Ioo 0 B, fDisplay z := by
      have hfull : (∫ z in Ω ×ˢ I, fDisplay z) = ∫ z, fDisplay z := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        have hnotK : z ∉ K := fun hK => hz (by
          simpa [Ω, I, dr85Cube] using φ0.property.2.2 hK)
        exact hdisplayZeroOutside z hnotK
      have hfiniteFull :
          (∫ z in Ω ×ˢ Ioo 0 B, fDisplay z) = ∫ z, fDisplay z := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        have hnotK : z ∉ K := fun hK => hz (hKfinite hK)
        exact hdisplayZeroOutside z hnotK
      exact hfull.trans hfiniteFull.symm
    refine ⟨ψ, hψnonneg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hψsupportFinite.trans (by
        intro z hz
        exact ⟨hz.1, ⟨hz.2.1, lt_trans hz.2.2 htimeB⟩⟩)
    · intro z hz
      have hz0 : z ∈ dr85Cube (n := n) 16 (0 : PParabolic.Space n) ×ˢ Ioi (0 : ℝ) := by
        simpa [Ω, I, dr85Cube] using hz
      simpa [F, t, dr85Time, a, T] using hψvalue z hz0
    · intro z hz
      have hz0 : z ∈ dr85Cube (n := n) 16 (0 : PParabolic.Space n) ×ˢ Ioi (0 : ℝ) := by
        simpa [Ω, I, dr85Cube] using hz
      simpa [F, t, dr85Time, a, T] using hψtime z hz0
    · intro z hz
      have hz0 : z ∈ dr85Cube (n := n) 16 (0 : PParabolic.Space n) ×ˢ Ioi (0 : ℝ) := by
        simpa [Ω, I, dr85Cube] using hz
      simpa [F, t, dr85Time, a, T] using hψgrad z hz0
    · intro z hz
      change u (F z) = M * Real.exp (-z.2 / a) *
        (M⁻¹ * Real.exp (z.2 / a) * u (F z))
      have hcancel : M * Real.exp (-z.2 / a) *
          (M⁻¹ * Real.exp (z.2 / a)) = 1 := by
        field_simp [ne_of_gt hM]
        rw [← Real.exp_add]
        rw [show -(z.2 / a) + z.2 / a = 0 by ring, Real.exp_zero]
      rw [← mul_assoc, hcancel, one_mul]
    · intro z hz
      change G (F z) = (M * ρ⁻¹ * Real.exp (-z.2 / a)) •
        ((ρ * (M⁻¹ * Real.exp (z.2 / a))) • G (F z))
      rw [smul_smul]
      have hcancel : (M * ρ⁻¹ * Real.exp (-z.2 / a)) *
          (ρ * (M⁻¹ * Real.exp (z.2 / a))) = 1 := by
        field_simp [ne_of_gt hM, ne_of_gt hρ]
        rw [← Real.exp_add]
        rw [show -(z.2 / a) + z.2 / a = 0 by ring, Real.exp_zero]
      rw [hcancel, one_smul]
    · exact fun τ => dr85_source_flux_delta hM hρ hδ (by rfl) hp2
    · have htargetFull : 0 ≤ ∫ z in Ω ×ˢ I, fDisplay z := by
        rw [hdisplayFullIntegral]
        exact htargetFinite
      simpa [fDisplay, φ0] using htargetFull

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr85_step2 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (_hp1 : 1 < p.val) (hp2 : p.val < 2) (M ρ δ : ℝ)
    (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ) (y : PParabolic.Space n) (s : ℝ)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) :
    ({x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ
      Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val) ⊆ U) →
    let a : ℝ := 2 - p.val
    let T : ℝ := δ * M ^ a * ρ ^ p.val
    let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
    let I : Set ℝ := Ioi (0 : ℝ)
    let t : ℝ → ℝ := fun τ => s + T * (1 - Real.exp (-τ))
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (y + ρ • z.1, t z.2)
    let v : PParabolic.Space n × ℝ → ℝ := fun z => M⁻¹ * Real.exp (z.2 / a) * u (F z)
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U u G ∧
      let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
        (ρ * (M⁻¹ * Real.exp (z.2 / a))) • G (F z)
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ I) v H ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (Ω ×ˢ I), (∀ z, 0 ≤ φ.val z) →
        ∃ ψ : PParabolic.Analysis.smoothTestSubmodule U,
          (∀ w, 0 ≤ ψ.val w) ∧
          tsupport ψ.val ⊆
            {x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ
              Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val) ∧
          (∀ z ∈ Ω ×ˢ I, ψ.val (F z) = Real.exp (z.2 / a) * φ.val z) ∧
          (∀ z ∈ Ω ×ˢ I,
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val (F z) =
              Real.exp (z.2 / a) / (T * Real.exp (-z.2)) *
                (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z + a⁻¹ * φ.val z)) ∧
          (∀ z ∈ Ω ×ˢ I,
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val (F z) =
              (ρ⁻¹ * Real.exp (z.2 / a)) •
                PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) ∧
          (∀ z ∈ Ω ×ˢ I, u (F z) = M * Real.exp (-z.2 / a) * v z) ∧
          (∀ z ∈ Ω ×ˢ I,
            G (F z) = (M * ρ⁻¹ * Real.exp (-z.2 / a)) • H z) ∧
          (∀ τ, T * M ^ (p.val - 2) * ρ ^ (-p.val) * Real.exp (-τ) *
            Real.exp ((2 - p.val) * τ / a) = δ) ∧
          0 ≤ ∫ z in Ω ×ˢ I,
            -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
              δ * inner ℝ (PParabolic.Equation.pFlux p (H z))
                (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
              a⁻¹ * v z * φ.val z) ∧
      let J : Set ℝ := Ioo s (s + T)
      let g : ℝ → ℝ := fun r => Real.log (T / (s + T - r))
      let FInv : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
        fun z => (ρ⁻¹ • (z.1 - y), g z.2)
      let Fext : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
        fun z => (y + ρ • z.1, (I.piecewise t 0) z.2)
      let FInvExt : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
        fun z => (ρ⁻¹ • (z.1 - y),
          (@Set.piecewise ℝ (fun _ : ℝ => ℝ) J g 0
            (fun r => Classical.propDecidable (r ∈ J))) z.2)
      ((∀ z ∈ Ω ×ˢ I, Fext z = F z) ∧
        (∀ z ∈ {x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ J,
          FInvExt z = FInv z) ∧
        Measure.QuasiMeasurePreserving Fext (volume.restrict (Ω ×ˢ I))
          (volume.restrict
            ({x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ J)) ∧
        Measure.QuasiMeasurePreserving FInvExt
          (volume.restrict ({x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ J))
          (volume.restrict (Ω ×ˢ I))) ∧
      ((∀ᵐ z ∂volume.restrict
          ({x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ
            Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val)),
          0 ≤ u z) →
        ∀ᵐ z ∂volume.restrict (Ω ×ˢ I),
          0 ≤ M⁻¹ * Real.exp (z.2 / a) * u (y + ρ • z.1, t z.2)) := by
  intro hVU a T Ω I t F v
  obtain ⟨G, hraw, htest⟩ :=
    Wiener.Resolutivity.Regularity.dr85_step2_claim1 hn p _hp1 hp2 M ρ δ hM hρ hδ y s U hU u hu hVU
  have hnull := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr85_step2_claim2 hn p _hp1 hp2 M ρ δ hM hρ hδ y s
    U hU u hu hVU
  exact ⟨G, hraw, htest.1, htest.2, hnull.1, hnull.2⟩

theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr85_logarithmic_change_of_variables {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (_hp1 : 1 < p.val) (hp2 : p.val < 2) (M ρ δ : ℝ)
    (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ) (y : PParabolic.Space n) (s : ℝ)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u) :
    ({x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ
      Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val) ⊆ U) →
    let a : ℝ := 2 - p.val
    let T : ℝ := δ * M ^ a * ρ ^ p.val
    let Ω : Set (PParabolic.Space n) := {x | ∀ i, |x i| < 16}
    let I : Set ℝ := Ioi (0 : ℝ)
    let t : ℝ → ℝ := fun τ => s + T * (1 - Real.exp (-τ))
    let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (y + ρ • z.1, t z.2)
    let v : PParabolic.Space n × ℝ → ℝ := fun z => M⁻¹ * Real.exp (z.2 / a) * u (F z)
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U u G ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ I) v
        (fun z => (ρ * (M⁻¹ * Real.exp (z.2 / a))) • G (F z)) ∧
      (fun z => (ρ * (M⁻¹ * Real.exp (z.2 / a))) • G (F z)) =
        (fun z => ((M⁻¹ * ρ) * Real.exp (z.2 / a)) • G (F z)) ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule (Ω ×ˢ I), (∀ z, 0 ≤ φ.val z) →
        0 ≤ ∫ z in Ω ×ˢ I,
          -v z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
            δ * inner ℝ (PParabolic.Equation.pFlux p
              ((ρ * (M⁻¹ * Real.exp (z.2 / a))) • G (F z)))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z) -
            a⁻¹ * v z * φ.val z) ∧
      ((∀ᵐ z ∂volume.restrict
        ({x : PParabolic.Space n | ∀ i, |x i - y i| < 16 * ρ} ×ˢ
          Ioo s (s + δ * M ^ (2 - p.val) * ρ ^ p.val)), 0 ≤ u z) →
        ∀ᵐ z ∂volume.restrict (Ω ×ˢ I), 0 ≤ v z) := by
  intro hVU a T Ω I t F v
  obtain ⟨G, hraw, htest⟩ :=
    Wiener.Resolutivity.Regularity.dr85_step2_claim1 hn p _hp1 hp2 M ρ δ hM hρ hδ y s U hU u hu hVU
  have hcarrier := Wiener.Resolutivity.Regularity.dr85_raw_transformed_carrier hn p M ρ δ hM hρ hδ y s
    U u G hraw (by simpa [a, T, Wiener.Resolutivity.Regularity.dr85Cube] using hVU)
  have hgradient : (fun z : PParabolic.Space n × ℝ =>
      (ρ * (M⁻¹ * Real.exp (z.2 / a))) • G (F z)) =
      (fun z => ((M⁻¹ * ρ) * Real.exp (z.2 / a)) • G (F z)) := by
    funext z
    congr 1
    ring
  refine ⟨G, hraw, ?_, hgradient, ?_, ?_⟩
  · simpa [Ω, I, a, T, F, t, v, Wiener.Resolutivity.Regularity.dr85Time, Wiener.Resolutivity.Regularity.dr85Cube] using hcarrier
  · intro φ hφ
    obtain ⟨ψ, _, _, _, _, _, _, _, hlast⟩ := htest.2 φ hφ
    simpa [a, T, Ω, I, F, t, v, Wiener.Resolutivity.Regularity.dr85Time, Wiener.Resolutivity.Regularity.dr85Cube] using hlast.2
  · intro hu0
    have hpos := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr85_step2_claim2 hn p _hp1 hp2 M ρ δ hM hρ hδ y s
      U hU u hu hVU
    have hnonneg := hpos.2 hu0
    simpa [a, T, Ω, I, t, F, v] using hnonneg


end Wiener.Resolutivity.Regularity
