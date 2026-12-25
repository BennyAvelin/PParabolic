/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.NormalizedLowSetIteration.TransformedReactionEnergy
import PParabolic.Regularity.Continuity.LogarithmicClock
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
open scoped ENNReal Topology
namespace Wiener.Resolutivity.Regularity

private theorem dr8_log_clock_strictMono {s T : ℝ} (hT : 0 < T) :
    StrictMono (fun τ : ℝ => s + T * (1 - Real.exp (-τ))) := by
  intro τ₁ τ₂ hτ
  have hexp : Real.exp (-τ₂) < Real.exp (-τ₁) :=
    Real.exp_lt_exp.mpr (by linarith)
  dsimp
  nlinarith [mul_pos hT (sub_pos.mpr hexp)]

private theorem dr8_log_clock_inverse_right {s T r : ℝ} (hT : 0 < T)
    (hr : r ∈ Ioo s (s + T)) :
    s + T * (1 - Real.exp (-Real.log (T / (s + T - r)))) = r := by
  have hden : 0 < s + T - r := by linarith [hr.2]
  have hratio : 0 < T / (s + T - r) := div_pos hT hden
  have hexp : Real.exp (Real.log (T / (s + T - r))) = T / (s + T - r) :=
    Real.exp_log hratio
  rw [Real.exp_neg, hexp]
  field_simp
  ring

private theorem dr8_log_clock_inverse_left {s T τ : ℝ} (hT : 0 < T) :
    Real.log (T / (s + T - (s + T * (1 - Real.exp (-τ))))) = τ := by
  have hden : s + T - (s + T * (1 - Real.exp (-τ))) = T * Real.exp (-τ) := by
    ring
  have hratio : T / (s + T - (s + T * (1 - Real.exp (-τ)))) = Real.exp τ := by
    rw [hden]
    calc
      _ = (Real.exp (-τ))⁻¹ := by
        field_simp [ne_of_gt hT, (Real.exp_pos (-τ)).ne']
      _ = Real.exp τ := by rw [Real.exp_neg, inv_inv]
  rw [hratio, Real.log_exp]

private theorem dr8_log_clock_time_mem {s T τ : ℝ} (hT : 0 < T)
    (hτ : 0 < τ) :
    s + T * (1 - Real.exp (-τ)) ∈ Ioo s (s + T) := by
  have hexp0 : 0 < Real.exp (-τ) := Real.exp_pos _
  have hexp1 : Real.exp (-τ) < 1 := (Real.exp_lt_one_iff).2 (by linarith)
  constructor
  · nlinarith [mul_pos hT (sub_pos.mpr hexp1)]
  · nlinarith [mul_pos hT hexp0]

private theorem dr8_unitCube4_affine_preimage {n : ℕ} (ρ : ℝ)
    (y x : PParabolic.Space n) (hρ : 0 < ρ)
    (hx : x ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4 * ρ) y) :
    ρ⁻¹ • (x - y) ∈ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 4 (0 : PParabolic.Space n) := by
  intro i
  have hi := hx i
  have hdiv : |x i - y i| / ρ < 4 := (div_lt_iff₀ hρ).2 (by nlinarith)
  simpa [Pi.smul_apply, Pi.sub_apply, div_eq_mul_inv, abs_mul,
    abs_of_pos (inv_pos.mpr hρ), mul_comm] using hdiv

private theorem dr8_unitCube4_affine_identity {n : ℕ} (ρ : ℝ)
    (y x : PParabolic.Space n) (hρ : 0 < ρ) :
    y + ρ • (ρ⁻¹ • (x - y)) = x := by
  ext i
  change y i + ρ * (ρ⁻¹ * (x i - y i)) = x i
  have hinv : ρ * ρ⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hρ)
  calc
    y i + ρ * (ρ⁻¹ * (x i - y i)) = y i + (ρ * ρ⁻¹) * (x i-y i) := by ring
    _ = x i := by rw [hinv]; ring

/-- Select the source slice inside the transformed positivity interval,
retaining the raw gradient and its source trace. -/
private theorem dr8_step4_claim2 {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (M ρ δ ell sigma nu0 tau0 k0 kJ T : ℝ) (J : ℕ)
    (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ) (hell : 0 < ell)
    (hnu0 : 0 < nu0)
    (hsigma : sigma = ell * (1 / 2 : ℝ) ^ (J + 1))
    (htau0 : tau0 = Real.log (δ / ((4 : ℝ)^p.val * nu0 * sigma^(2-p.val))))
    (hk0 : k0 = ell * Real.exp (tau0 / (2-p.val)))
    (hkJ : kJ = (1 / 2 : ℝ)^J * k0)
    (hT : T = δ * M^(2-p.val) * ρ^p.val)
    (hsmall : (4 : ℝ)^p.val * nu0 * sigma^(2-p.val) < δ)
    (y : PParabolic.Space n) (s : ℝ) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hcover : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U)
    (q b₁ d : ℝ)
    (hq : tau0 + k0^(2-p.val) ≤ q)
    (hb₁ : b₁ ≤ tau0 + 2*k0^(2-p.val))
    (hd : b₁-q = d)
    (hdlo : kJ^(2-p.val)/2 ≤ d)
    (_hdhi : d ≤ kJ^(2-p.val))
    (hstep4claim1 : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 4 (0 : PParabolic.Space n) ×ˢ Ioo (b₁-d/4) b₁),
      kJ/2 ≤ M⁻¹ * Real.exp (z.2/(2-p.val)) *
        u (y + ρ • z.1,
          s + T * (1-Real.exp (-z.2)))) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p U u G ∧
      ∃ τ₁ t₁ M₀ : ℝ,
        τ₁ ∈ Ioo (b₁-d/4) b₁ ∧
        tau0 + k0^(2-p.val) ≤ τ₁ ∧ τ₁ ≤ tau0 + 2*k0^(2-p.val) ∧
        t₁ = s + T * (1-Real.exp (-τ₁)) ∧
        M₀ = sigma*M*Real.exp (-(τ₁-tau0)/(2-p.val)) ∧
        0 < M₀ ∧ t₁ ∈ Ioo s (s+T) ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y), M₀ ≤ u (x,t₁)) ∧
        MemLp (fun x => u (x,t₁)) 1 (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ r in Ioo 0 h,
            eLpNorm (fun x => u (x,t₁+r)-u (x,t₁)) 1
              (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let a : ℝ := 2-p.val
  let Ω : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 16 (0 : PParabolic.Space n)
  let D16 : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y
  let D4 : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y
  let K4 : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 4 (0 : PParabolic.Space n)
  let I : Set ℝ := Ioi (0 : ℝ)
  let Jsrc : Set ℝ := Ioo s (s+T)
  let clock : ℝ → ℝ := fun τ => s+T*(1-Real.exp (-τ))
  let invClock : ℝ → ℝ := fun t => Real.log (T/(s+T-t))
  let v : PParabolic.Space n × ℝ → ℝ := fun z =>
    M⁻¹*Real.exp (z.2/a)*u (y+ρ•z.1,clock z.2)
  let τlo : ℝ := b₁-d/4
  let τhi : ℝ := b₁
  let tlo : ℝ := clock τlo
  let thi : ℝ := clock τhi
  let Isrc : Set ℝ := Ioo tlo thi
  have ha : 0 < a := by dsimp [a]; linarith
  have hsigma0 : 0 < sigma := by rw [hsigma]; positivity
  have htau00 : 0 < tau0 := by
    rw [htau0]
    apply Real.log_pos
    apply (one_lt_div (mul_pos (mul_pos (by positivity) hnu0)
      (Real.rpow_pos_of_pos hsigma0 _))).2
    exact hsmall
  have hT0 : 0 < T := by rw [hT]; positivity
  have hk00 : 0 < k0 := by rw [hk0]; positivity
  have hkJ0 : 0 < kJ := by rw [hkJ]; positivity
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity : 0 < kJ^a/2) hdlo
  have hqlo : q < τlo := by dsimp [τlo]; rw [← hd]; linarith
  have hτloLower : tau0+k0^a < τlo := by
    dsimp [τlo]
    linarith [hqlo, hq]
  have hτlo0 : 0 < τlo := by
    have hpow : 0 < k0^a := Real.rpow_pos_of_pos hk00 a
    linarith
  have hτhi : τlo < τhi := by dsimp [τlo, τhi]; linarith
  have htloMem : tlo ∈ Jsrc := by
    dsimp [tlo, Isrc, Jsrc, clock]
    exact dr8_log_clock_time_mem hT0 hτlo0
  have hτhi0 : 0 < τhi := lt_trans hτlo0 hτhi
  have hthiMem : thi ∈ Jsrc := by
    dsimp [thi, Isrc, Jsrc, clock]
    exact dr8_log_clock_time_mem hT0 hτhi0
  have hclockMono : StrictMono clock := by
    simpa [clock] using dr8_log_clock_strictMono hT0
  have htloThi : tlo < thi := by
    exact hclockMono hτhi
  have hIsrcSub : Isrc ⊆ Jsrc := by
    intro t ht
    exact ⟨lt_trans htloMem.1 ht.1, lt_trans ht.2 hthiMem.2⟩
  have hsrcOpen : D16 ×ˢ Jsrc ⊆ U := by
    intro z hz
    apply hcover
    exact ⟨subset_closure hz.1,
      ⟨le_of_lt hz.2.1, le_of_lt hz.2.2⟩⟩
  obtain ⟨G, hraw, _, _, _, _⟩ :=
    PParabolic.Regularity.Internal.Resolutivity.Regularity.dr85_logarithmic_change_of_variables hn p hp1 hp2 M ρ δ
      hM hρ hδ y s U hU u hu (by simpa [D16, Jsrc, PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, hT] using hsrcOpen)
  let I16 : Set ℝ := Ioi (0 : ℝ)
  let Ω16 : Set (PParabolic.Space n) := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 16 (0 : PParabolic.Space n)
  let FInv : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z =>
    (ρ⁻¹ • (z.1-y), invClock z.2)
  let FInvExt : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z =>
    (ρ⁻¹ • (z.1-y),
      (@Set.piecewise ℝ (fun _ : ℝ => ℝ) Jsrc invClock 0
        (fun t => Classical.propDecidable (t ∈ Jsrc))) z.2)
  have hqmpData := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr85_step2_claim2 hn p hp1 hp2 M ρ δ
    hM hρ hδ y s U hU u hu
    (by simpa [D16, Jsrc, PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, hT] using hsrcOpen)
  rcases hqmpData with ⟨hfacts, _⟩
  rcases hfacts with ⟨_, hFInvEq, _, hqmpInv⟩
  have hFInvEq' : ∀ z ∈ D16 ×ˢ Jsrc,
      FInvExt z = (ρ⁻¹ • (z.1-y), invClock z.2) := by
    intro z hz
    have hz' : z ∈ {x : PParabolic.Space n | ∀ i, |x i-y i| < 16*ρ} ×ˢ
        Ioo s (s+δ*M^(2-p.val)*ρ^p.val) := by
      simpa [D16, Jsrc, PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, hT] using hz
    simpa [FInvExt, FInv, Jsrc, invClock, D16, PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, hT] using hFInvEq z hz'
  let Strans : Set (PParabolic.Space n × ℝ) := K4 ×ˢ Ioo τlo τhi
  let Ntrans : Set (PParabolic.Space n × ℝ) := Ω16 ×ˢ I16
  have hK4open : IsOpen K4 := by
    dsimp [K4]
    rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num)]
    exact Metric.isOpen_ball
  have hΩ16open : IsOpen Ω16 := by
    dsimp [Ω16]
    rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by norm_num)]
    exact Metric.isOpen_ball
  have hNtransMeas : MeasurableSet Ntrans := by
    exact hΩ16open.measurableSet.prod measurableSet_Ioi
  have hStransMeas : MeasurableSet Strans := by
    exact hK4open.measurableSet.prod measurableSet_Ioo
  have hStransSub : Strans ⊆ Ntrans := by
    rintro ⟨z, τ⟩ ⟨hz, hτ⟩
    refine ⟨?_, Set.mem_Ioi.mpr ?_⟩
    · intro i
      have hi := hz i
      have hir : (4 : ℝ) < 16 := by norm_num
      exact hi.trans hir
    · exact lt_trans hτlo0 hτ.1
  have hposSeg : ∀ᵐ z ∂volume.restrict Strans, kJ/2 ≤ v z := by
    simpa [Strans, τlo, τhi, v, a, clock, K4] using hstep4claim1
  have hposImp : ∀ᵐ z ∂volume, z ∈ Strans → kJ/2 ≤ v z :=
    (ae_restrict_iff' hStransMeas).mp hposSeg
  have hposFull : ∀ᵐ z ∂volume.restrict Ntrans,
      z ∉ Strans ∨ kJ/2 ≤ v z := by
    apply (ae_restrict_iff' hNtransMeas).2
    filter_upwards [hposImp] with z hz hzN
    by_cases hzS : z ∈ Strans
    · exact Or.inr (hz hzS)
    · exact Or.inl hzS
  have hposFull' : ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | ∀ i, |x i| < 16} ×ˢ Ioi (0:ℝ)),
      z ∉ Strans ∨ kJ/2 ≤ v z := by
    simpa [Ntrans, Ω16, PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube] using hposFull
  have hpreRaw := MeasureTheory.QuasiMeasurePreserving.ae hqmpInv hposFull'
  have hpre : ∀ᵐ z ∂volume.restrict (D16 ×ˢ Jsrc),
      FInvExt z ∉ Strans ∨ kJ/2 ≤ v (FInvExt z) := by
    simpa [FInvExt, invClock, D16, Jsrc, PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube, hT] using hpreRaw
  have hsourceRegionSub : D4 ×ˢ Isrc ⊆ D16 ×ˢ Jsrc := by
    apply Set.prod_mono
    · intro x hx i
      have hi := hx i
      have hr : (4:ℝ)*ρ < 16*ρ := by nlinarith [hρ]
      exact hi.trans hr
    · exact hIsrcSub
  have hD4open : IsOpen D4 := by
    dsimp [D4]
    rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by positivity)]
    exact Metric.isOpen_ball
  have hsourceHigh : ∀ᵐ z ∂volume.restrict (D4 ×ˢ Isrc),
      sigma*M*Real.exp (-(invClock z.2-tau0)/a) ≤ u z := by
    have hpreSmall : ∀ᵐ z ∂volume.restrict (D4 ×ˢ Isrc),
        FInvExt z ∉ Strans ∨ kJ/2 ≤ v (FInvExt z) :=
      hpre.filter_mono (ae_mono (Measure.restrict_mono hsourceRegionSub le_rfl))
    filter_upwards [hpreSmall, ae_restrict_mem
      (hD4open.measurableSet.prod measurableSet_Ioo)] with z hz hzmem
    have hzFull : z ∈ D16 ×ˢ Jsrc := hsourceRegionSub hzmem
    have hInv : FInvExt z = (ρ⁻¹ • (z.1-y), invClock z.2) := hFInvEq' z hzFull
    have hclockInv : clock (invClock z.2) = z.2 := by
      simpa [clock, invClock] using
        dr8_log_clock_inverse_right hT0 (hIsrcSub hzmem.2)
    have hτmem : invClock z.2 ∈ Ioo τlo τhi := by
      have hleft : τlo < invClock z.2 := by
        by_contra hnot
        have hle : invClock z.2 ≤ τlo := le_of_not_gt hnot
        have hm := hclockMono.monotone hle
        have hbad : z.2 ≤ tlo := by
          calc
            z.2 = clock (invClock z.2) := hclockInv.symm
            _ ≤ clock τlo := hm
            _ = tlo := rfl
        exact (not_le_of_gt hzmem.2.1) hbad
      have hright : invClock z.2 < τhi := by
        by_contra hnot
        have hle : τhi ≤ invClock z.2 := le_of_not_gt hnot
        have hm := hclockMono.monotone hle
        have hbad : thi ≤ z.2 := by
          calc
            thi = clock τhi := rfl
            _ ≤ clock (invClock z.2) := hm
            _ = z.2 := hclockInv
        exact (not_le_of_gt hzmem.2.2) hbad
      exact ⟨hleft, hright⟩
    have hxnorm : ρ⁻¹ • (z.1-y) ∈ K4 :=
      dr8_unitCube4_affine_preimage ρ y z.1 hρ hzmem.1
    have hseg : FInvExt z ∈ Strans := by
      rw [hInv]
      exact ⟨hxnorm, hτmem⟩
    rcases hz with hnot | hhigh
    · exact (hnot hseg).elim
    · have hxy := dr8_unitCube4_affine_identity ρ y z.1 hρ
      have htime := hclockInv
      have hhigh' : kJ/2 ≤ M⁻¹*Real.exp (invClock z.2/a)*u z := by
        simpa [v, hInv, hxy, htime, a, clock] using hhigh
      have hfactor : 0 < M*Real.exp (-invClock z.2/a) :=
        mul_pos hM (Real.exp_pos _)
      have hmul := mul_le_mul_of_nonneg_left hhigh' hfactor.le
      have hcancel :
          (M*Real.exp (-invClock z.2/a)) *
            (M⁻¹*Real.exp (invClock z.2/a)) = 1 := by
        calc
          _ = (M*M⁻¹) *
              (Real.exp (-invClock z.2/a)*Real.exp (invClock z.2/a)) := by ring
          _ = 1 := by
            rw [mul_inv_cancel₀ (ne_of_gt hM), ← Real.exp_add]
            rw [show -invClock z.2/a + invClock z.2/a = 0 by ring,
              Real.exp_zero]
            norm_num
      have hrawHigh :
          M*Real.exp (-invClock z.2/a)*(kJ/2) ≤ u z := by
        calc
          _ ≤ (M*Real.exp (-invClock z.2/a)) *
              (M⁻¹*Real.exp (invClock z.2/a)*u z) := hmul
          _ = u z := by
            calc
              _ = ((M*Real.exp (-invClock z.2/a)) *
                  (M⁻¹*Real.exp (invClock z.2/a))) * u z := by ring
              _ = (1:ℝ) * u z := by rw [hcancel]
              _ = u z := one_mul _
      have hksigma : kJ/2 = sigma*Real.exp (tau0/a) := by
        calc
          kJ/2 = ((1/2:ℝ)^J * (ell*Real.exp (tau0/a)))/2 := by
            rw [hkJ, hk0]
          _ = (ell*(1/2:ℝ)^(J+1))*Real.exp (tau0/a) := by
            rw [pow_succ]
            ring
          _ = sigma*Real.exp (tau0/a) := by rw [hsigma]
      have hexp : Real.exp (-invClock z.2/a) * Real.exp (tau0/a) =
          Real.exp (-(invClock z.2-tau0)/a) := by
        rw [← Real.exp_add]
        congr 1
        field_simp [ne_of_gt ha]
        ring
      have hlevel : M*Real.exp (-invClock z.2/a)*(kJ/2) =
          sigma*M*Real.exp (-(invClock z.2-tau0)/a) := by
        rw [hksigma]
        calc
          _ = sigma*M*(Real.exp (-invClock z.2/a)*Real.exp (tau0/a)) := by ring
          _ = sigma*M*Real.exp (-(invClock z.2-tau0)/a) := by rw [hexp]
      rw [hlevel] at hrawHigh
      exact hrawHigh
  let μx : Measure (PParabolic.Space n) := volume.restrict D4
  let μt : Measure ℝ := volume.restrict Isrc
  have hsourceHighProd : ∀ᵐ z ∂(μx.prod μt),
      sigma*M*Real.exp (-(invClock z.2-tau0)/a) ≤ u z := by
    simpa [μx, μt, Measure.prod_restrict, Measure.volume_eq_prod] using hsourceHigh
  have hsourceHighSwap : ∀ᵐ z ∂(μt.prod μx),
      sigma*M*Real.exp (-(invClock z.1-tau0)/a) ≤ u (z.2,z.1) :=
    (Measure.measurePreserving_swap (μ := μt) (ν := μx)).quasiMeasurePreserving.ae
      hsourceHighProd
  have hhighSections := Measure.ae_ae_of_ae_prod hsourceHighSwap
  have hD4bounded : Bornology.IsBounded D4 := by
    dsimp [D4]
    rw [PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube_eq_ball hn (by positivity)]
    exact Metric.isBounded_ball
  have hD4compact : IsCompact (closure D4) :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨isClosed_closure, hD4bounded.closure⟩
  have hD4subD16 : D4 ⊆ D16 := by
    intro x hx i
    have hi := hx i
    have hrad : (4:ℝ)*ρ < 16*ρ := by nlinarith [hρ]
    exact hi.trans hrad
  have hcover4 : closure D4 ×ˢ Icc s (s+T) ⊆ U := by
    intro z hz
    apply hcover
    exact ⟨closure_mono hD4subD16 hz.1, hz.2⟩
  have hsourceEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D4 s (s+T) u G :=
    hraw.1.2.2 D4 hD4open hD4compact s (s+T)
      (by linarith [hT0]) hcover4
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D4) :=
    isFiniteMeasure_restrict.mpr hD4bounded.measure_lt_top.ne
  obtain ⟨_, _, _, htrace, _, _⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.dr86_local_energy_bochner_trace
      p D4 hD4bounded s (s+T) u G hsourceEnergy
  have hsections := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_w11_sections_of_energy p D4 hD4bounded s (s+T)
    (by linarith [hT0]) u G hsourceEnergy
  have hmemTime : ∀ᵐ t ∂μt,
      MemLp (fun x => u (x,t)) 1 (volume.restrict D4) := by
    have hmemFull : ∀ᵐ t ∂volume.restrict Jsrc,
        MemLp (fun x => u (x,t)) 1 (volume.restrict D4) := by
      filter_upwards [hsections] with t ht
      exact ht.1.mono_exponent p.q_one_lt.le
    exact hmemFull.filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono hIsrcSub le_rfl))
  have htraceTime : ∀ᵐ t ∂μt,
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ r in Ioo 0 h,
          eLpNorm (fun x => u (x,t+r)-u (x,t)) 1 (volume.restrict D4))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have htraceFull : ∀ᵐ t ∂volume.restrict Jsrc,
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ r in Ioo 0 h,
            eLpNorm (fun x => u (x,t+r)-u (x,t)) 1
              (volume.restrict D4)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      filter_upwards [htrace] with t ht
      exact ht.2.1
    exact htraceFull.filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono hIsrcSub le_rfl))
  have hgood : ∀ᵐ t ∂μt,
      (∀ᵐ x ∂μx,
        sigma*M*Real.exp (-(invClock t-tau0)/a) ≤ u (x,t)) ∧
      MemLp (fun x => u (x,t)) 1 (volume.restrict D4) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ r in Ioo 0 h,
          eLpNorm (fun x => u (x,t+r)-u (x,t)) 1 (volume.restrict D4))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    filter_upwards [hhighSections, hmemTime, htraceTime] with t hh hm ht
    exact ⟨hh, hm, ht⟩
  have htimePositive : 0 < volume Isrc := by
    apply isOpen_Ioo.measure_pos volume
    exact ⟨(tlo+thi)/2, ⟨by linarith [htloThi], by linarith [htloThi]⟩⟩
  have hμne : μt ≠ 0 := by
    intro hzero
    have hz : μt Isrc = 0 := by simp [hzero]
    have hv : volume Isrc = 0 := by
      simpa [μt, Measure.restrict_apply, measurableSet_Ioo] using hz
    exact (ne_of_gt htimePositive) hv
  let : IsFiniteMeasure μt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : NeBot (MeasureTheory.ae μt) := MeasureTheory.ae_neBot.mpr hμne
  have hmemInterval : ∀ᵐ t ∂μt, t ∈ Isrc := ae_restrict_mem measurableSet_Ioo
  obtain ⟨t₁, ⟨⟨hhigh, hmem, hright⟩, ht₁⟩⟩ := (hgood.and hmemInterval).exists
  let τ₁ : ℝ := invClock t₁
  let M₀ : ℝ := sigma*M*Real.exp (-(τ₁-tau0)/a)
  have hτ₁ : τ₁ ∈ Ioo τlo τhi := by
    have hclockInv : clock (invClock t₁) = t₁ := by
      simpa [clock, invClock] using dr8_log_clock_inverse_right hT0 (hIsrcSub ht₁)
    have hleft : τlo < τ₁ := by
      by_contra hnot
      have hle : τ₁ ≤ τlo := le_of_not_gt hnot
      have hm := hclockMono.monotone hle
      have hbad : t₁ ≤ tlo := by
        calc
          t₁ = clock (invClock t₁) := hclockInv.symm
          _ ≤ clock τlo := hm
          _ = tlo := rfl
      exact (not_le_of_gt ht₁.1) hbad
    have hright' : τ₁ < τhi := by
      by_contra hnot
      have hle : τhi ≤ τ₁ := le_of_not_gt hnot
      have hm := hclockMono.monotone hle
      have hbad : thi ≤ t₁ := by
        calc
          thi = clock τhi := rfl
          _ ≤ clock (invClock t₁) := hm
          _ = t₁ := hclockInv
      exact (not_le_of_gt ht₁.2) hbad
    exact ⟨hleft, hright'⟩
  have hτ₁lo : tau0+k0^a ≤ τ₁ :=
    le_trans (le_of_lt hτloLower) (le_of_lt hτ₁.1)
  have hτ₁hi : τ₁ ≤ tau0+2*k0^a :=
    le_trans (le_of_lt hτ₁.2) hb₁
  have ht₁eq : t₁ = s+T*(1-Real.exp (-τ₁)) := by
    dsimp [τ₁, invClock]
    exact (dr8_log_clock_inverse_right hT0 (hIsrcSub ht₁)).symm
  have hM₀pos : 0 < M₀ := by
    dsimp [M₀, τ₁]
    positivity
  have hbound : ∀ᵐ x ∂volume.restrict D4, M₀ ≤ u (x,t₁) := by
    simpa [M₀, τ₁] using hhigh
  have ht₁source : t₁ ∈ Ioo s (s+T) := hIsrcSub ht₁
  refine ⟨G, hraw, τ₁, t₁, M₀, hτ₁, hτ₁lo, hτ₁hi, ht₁eq, rfl,
    hM₀pos, ht₁source, hbound, ?_, ?_⟩
  · simpa using hmem
  · simpa using hright

/-- At the selected source slice, the hypotheses of the singular positivity
estimate hold for the original solution and its source gradient. -/
theorem _root_.PParabolic.Regularity.Internal.Resolutivity.Regularity.dr8_use_dr811_hypotheses {n : ℕ} (hn : 1 ≤ n) (p : PParabolic.Exponent)
    (hp1 : 1 < p.val) (hp2 : p.val < 2)
    (M ρ δ ell sigma nu0 tau0 k0 kJ T : ℝ) (J : ℕ)
    (hM : 0 < M) (hρ : 0 < ρ) (hδ : 0 < δ) (hell : 0 < ell)
    (hsigma : sigma = ell * (1 / 2 : ℝ) ^ (J + 1))
    (hnu0def : nu0 = min (Classical.choose (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811 p hn hp2))
      (δ / (2 * ((4 : ℝ)^p.val * sigma^(2-p.val)))))
    (htau0 : tau0 = Real.log (δ / ((4 : ℝ)^p.val * nu0 * sigma^(2-p.val))))
    (hk0 : k0 = ell * Real.exp (tau0 / (2-p.val)))
    (hkJ : kJ = (1 / 2 : ℝ)^J * k0)
    (hT : T = δ * M^(2-p.val) * ρ^p.val)
    (y : PParabolic.Space n) (s : ℝ) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p U u)
    (hcover : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y) ×ˢ Icc s (s+T) ⊆ U)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+T)), 0 ≤ u z)
    (q b₁ d : ℝ)
    (hq : tau0 + k0^(2-p.val) ≤ q)
    (hb₁ : b₁ ≤ tau0 + 2*k0^(2-p.val))
    (hd : b₁-q = d)
    (hdlo : kJ^(2-p.val)/2 ≤ d)
    (_hdhi : d ≤ kJ^(2-p.val))
    (hstep4claim1 : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube 4 (0 : PParabolic.Space n) ×ˢ Ioo (b₁-d/4) b₁),
      kJ/2 ≤ M⁻¹ * Real.exp (z.2/(2-p.val)) *
        u (y + ρ • z.1,
          s + T * (1-Real.exp (-z.2)))) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      ∃ τ₁ t₁ M₀ nuBase : ℝ,
        PParabolic.IsWeakSupersolutionWith p U u G ∧
        0 < nuBase ∧ nuBase < 1 ∧ nu0 ≤ nuBase ∧
        τ₁ ∈ Ioo (b₁-d/4) b₁ ∧
        tau0 + k0^(2-p.val) ≤ τ₁ ∧ τ₁ ≤ tau0 + 2*k0^(2-p.val) ∧
        t₁ = s + T * (1-Real.exp (-τ₁)) ∧
        M₀ = sigma*M*Real.exp (-(τ₁-tau0)/(2-p.val)) ∧
        0 < M₀ ∧ 0 < 4*ρ ∧
        closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y) ×ˢ
          Icc t₁ (t₁+nu0*M₀^(2-p.val)*(4*ρ)^p.val) ⊆ U ∧
        (∀ᵐ z ∂((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)).prod
          (volume.restrict (Ioo t₁ (t₁+nu0*M₀^(2-p.val)*(4*ρ)^p.val)))),
          0 ≤ u z) ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y), M₀ ≤ u (x,t₁)) ∧
        MemLp (fun x => u (x,t₁)) 1 (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)) ∧
        Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
          ∫⁻ r in Ioo 0 h,
            eLpNorm (fun x => u (x,t₁+r)-u (x,t₁)) 1
              (volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let hDR811 := PParabolic.Regularity.Internal.Resolutivity.Regularity.dr811 p hn hp2
  let nuBase : ℝ := Classical.choose hDR811
  have hnuBaseSpec := Classical.choose_spec hDR811
  rcases hnuBaseSpec with ⟨hnuBase0, hnuBase1, _hforward⟩
  have hnu0def' : nu0 = min nuBase
      (δ / (2 * ((4 : ℝ)^p.val * sigma^(2-p.val)))) := by
    simpa [hDR811, nuBase] using hnu0def
  have ha : 0 < (2-p.val) := by linarith
  have hsigma0 : 0 < sigma := by rw [hsigma]; positivity
  let den : ℝ := (4 : ℝ)^p.val * sigma^(2-p.val)
  have hden : 0 < den := by
    dsimp [den]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos hsigma0 _)
  let nuCap : ℝ := δ / (2*den)
  have hnuCappos : 0 < nuCap := by
    dsimp [nuCap]
    exact div_pos hδ (mul_pos (by norm_num) hden)
  have hnu0pos : 0 < nu0 := by
    rw [hnu0def']
    exact lt_min hnuBase0 hnuCappos
  have hnu0le' : nu0 ≤ nuBase := by
    rw [hnu0def']
    exact min_le_left _ _
  have hnu0cap : nu0 ≤ nuCap := by
    rw [hnu0def']
    exact min_le_right _ _
  have hsmall : (4 : ℝ)^p.val * nu0 * sigma^(2-p.val) < δ := by
    have hscaled : den*nu0 ≤ den*nuCap := mul_le_mul_of_nonneg_left hnu0cap hden.le
    have hcap : den*nuCap = δ/2 := by
      dsimp [nuCap]
      field_simp [ne_of_gt hden]
    calc
      (4 : ℝ)^p.val * nu0 * sigma^(2-p.val) = den*nu0 := by dsimp [den]; ring
      _ ≤ den*nuCap := hscaled
      _ = δ/2 := hcap
      _ < δ := by linarith
  obtain ⟨G, hraw, τ₁, t₁, M₀, hτ₁, hτ₁lo, hτ₁hi, ht₁eq,
    hM₀eq, hM₀pos, ht₁source, hbound, hmem, hright⟩ :=
    Wiener.Resolutivity.Regularity.dr8_step4_claim2 hn p hp1 hp2 M ρ δ ell sigma nu0 tau0 k0 kJ T J
      hM hρ hδ hell hnu0pos hsigma htau0 hk0 hkJ hT hsmall y s U hU u hu hcover
      q b₁ d hq hb₁ hd hdlo _hdhi hstep4claim1
  have hclockRange :
      (let a := 2-p.val
       let τ₀ := Real.log (δ / ((4:ℝ)^p.val * nu0 * sigma^a))
       let k₀ := ell * Real.exp (τ₀/a)
       τ₀ + k₀^a ≤ τ₁ ∧ τ₁ ≤ τ₀ + 2*k₀^a) := by
    dsimp
    rw [← htau0, ← hk0]
    exact ⟨hτ₁lo, hτ₁hi⟩
  have hclock := PParabolic.Regularity.Internal.Resolutivity.Regularity.logarithmic_clock (p := p.val) (δ := δ) (ℓ := ell)
    (σ := sigma) (ν := nu0) (M := M) (ρ := ρ) (s := s) (τ₁ := τ₁)
    hp1 hp2 hδ hell hsigma0 hnu0pos hM hρ hsmall hclockRange
  rcases hclock with ⟨_, _, _, _, _, _, _, _, hterminal⟩
  have hterminal' : t₁+nu0*M₀^(2-p.val)*(4*ρ)^p.val = s+T := by
    simpa [hT, ht₁eq, hM₀eq, htau0, hk0] using hterminal
  have hD4subD16 : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y ⊆ PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y := by
    intro x hx i
    have hi := hx i
    have hrad : (4:ℝ)*ρ < 16*ρ := by nlinarith [hρ]
    exact hi.trans hrad
  have hclosed : closure (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y) ×ˢ
      Icc t₁ (t₁+nu0*M₀^(2-p.val)*(4*ρ)^p.val) ⊆ U := by
    intro z hz
    apply hcover
    refine ⟨closure_mono hD4subD16 hz.1, ?_⟩
    constructor
    · exact le_trans (le_of_lt ht₁source.1) hz.2.1
    · simpa [hterminal'] using hz.2.2
  have hnonnegRegion : PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y ×ˢ
      Ioo t₁ (t₁+nu0*M₀^(2-p.val)*(4*ρ)^p.val) ⊆
      PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (16*ρ) y ×ˢ Ioo s (s+T) := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    refine ⟨hD4subD16 hx, ?_⟩
    constructor
    · exact lt_trans ht₁source.1 ht.1
    · simpa [hterminal'] using ht.2
  have hnonnegSource : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y ×ˢ
        Ioo t₁ (t₁+nu0*M₀^(2-p.val)*(4*ρ)^p.val)), 0 ≤ u z :=
    hnonneg.filter_mono (ae_mono
      (Measure.restrict_mono hnonnegRegion le_rfl))
  have hnonnegProduct : ∀ᵐ z ∂((volume.restrict (PParabolic.Regularity.Internal.Resolutivity.Regularity.dr86Cube (4*ρ) y)).prod
      (volume.restrict (Ioo t₁
        (t₁+nu0*M₀^(2-p.val)*(4*ρ)^p.val)))), 0 ≤ u z := by
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using hnonnegSource
  have hRpos : 0 < 4*ρ := by positivity
  exact ⟨G, τ₁, t₁, M₀, nuBase, hraw, hnuBase0,
    hnuBase1, hnu0le', hτ₁, hτ₁lo, hτ₁hi, ht₁eq, hM₀eq,
    hM₀pos, hRpos, hclosed, hnonnegProduct, hbound, hmem, hright⟩

end Wiener.Resolutivity.Regularity
