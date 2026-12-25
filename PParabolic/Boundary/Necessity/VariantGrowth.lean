/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.GrowthShortTime
import PParabolic.Boundary.Necessity.LocalizedFirstHitInputs
import Mathlib.Topology.Order.IntermediateValue
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open MeasureTheory Set Filter Wiener Evolution LocalEnergy.Weak
open scoped ENNReal Topology

private theorem continuous_Icc_hit {b T y : ℝ} (hT : 0 < T)
    (g : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T), ℝ))
    (hlo : g (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+T)) ≤ y)
    (hhi : y ≤ g (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+T))) :
    ∃ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T), g t = y := by
  let clamp : ℝ → ℝ := fun x => max b (min x (b+T))
  have hc : Continuous clamp := continuous_const.max
    (continuous_id.min continuous_const)
  have hmk (x : ℝ) (hx : x ∈ Icc b (b+T)) : clamp x = x := by
    simp only [clamp, min_eq_left hx.2, max_eq_right hx.1]
  let ext : ℝ → PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T) := fun x =>
    ⟨clamp x, le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hext : Continuous ext := hc.subtype_mk _
  let f : ℝ → ℝ := fun x => g (ext x)
  have hf : Continuous f := g.continuous.comp hext
  have ha : f b = g (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+T)) := by
    apply congrArg g
    apply Subtype.ext
    exact hmk b ⟨le_rfl, by linarith⟩
  have hb : f (b+T) = g (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+T)) := by
    apply congrArg g
    apply Subtype.ext
    exact hmk (b+T) ⟨by linarith, le_rfl⟩
  have hy : y ∈ Icc (f b) (f (b+T)) := by rw [ha, hb]; exact ⟨hlo, hhi⟩
  obtain ⟨x, hx, hfx⟩ := (intermediate_value_Icc (by linarith : b ≤ b+T) hf.continuousOn) hy
  refine ⟨⟨x, hx.1, hx.2⟩, ?_⟩
  have heq : ext x = ⟨x, hx.1, hx.2⟩ := by
    apply Subtype.ext
    exact hmk x hx
  simpa only [f, heq] using hfx

private theorem zero_of_local_bootstrap {b T c C L ν a : ℝ}
    (hT : 0 < T) (hc : 0 < c) (hC : 0 < C) (hν : 0 < ν)
    (ha : 0 < a)
    (M : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T), ℝ))
    (hM0 : M (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+T)) = 0)
    (hMnonneg : ∀ t, 0 ≤ M t)
    (hMmono : ∀ s t, s.val ≤ t.val → M s ≤ M t)
    (hboot : ∀ t, T*(M t)^a ≤ c →
      M t ≤ C*T^(1/L)*M t^(1+1/ν)) :
    ∀ t, M t = 0 := by
  intro t
  by_contra hnot
  have htpos : 0 < M t := lt_of_le_of_ne (hMnonneg t) (Ne.symm hnot)
  let d₁ := (c/(2*T))^(1/a)
  let d₂ := (1/(2*C*T^(1/L)))^ν
  let d := min d₁ d₂
  have hbase₁ : 0 < c/(2*T) := by positivity
  have hbase₂ : 0 < 1/(2*C*T^(1/L)) := by positivity
  have hd₁ : 0 < d₁ := Real.rpow_pos_of_pos hbase₁ _
  have hd₂ : 0 < d₂ := Real.rpow_pos_of_pos hbase₂ _
  have hd : 0 < d := by dsimp [d]; exact lt_min hd₁ hd₂
  have hd₁pow : d₁^a = c/(2*T) := by
    dsimp [d₁]
    rw [← Real.rpow_mul hbase₁.le]
    have hexp : 1/a*a = (1:ℝ) := by field_simp
    rw [hexp, Real.rpow_one]
  have hd₂pow : d₂^(1/ν) = 1/(2*C*T^(1/L)) := by
    dsimp [d₂]
    rw [← Real.rpow_mul hbase₂.le]
    have hexp : ν*(1/ν) = (1:ℝ) := by field_simp
    rw [hexp, Real.rpow_one]
  let m := min (M t) d
  have hmpos : 0 < m := by dsimp [m]; exact lt_min htpos hd
  have hmleM : m ≤ M t := min_le_left _ _
  have hmled : m ≤ d := min_le_right _ _
  have hstart : M (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+T)) ≤ m := by
    rw [hM0]
    exact le_of_lt hmpos
  have hend : m ≤ M (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+T)) :=
    hmleM.trans (hMmono t (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+T)) t.property.2)
  obtain ⟨s, hMs⟩ := continuous_Icc_hit hT M hstart hend
  have hMsmall : M s ≤ d₁ := by rw [hMs]; exact hmled.trans (min_le_left _ _)
  have hpowM : (M s)^a ≤ d₁^a := Real.rpow_le_rpow (hMnonneg s) hMsmall ha.le
  have hsmall : T*(M s)^a ≤ c := by
    calc
      T*(M s)^a ≤ T*d₁^a := mul_le_mul_of_nonneg_left hpowM hT.le
      _ = c/2 := by rw [hd₁pow]; field_simp
      _ ≤ c := by linarith
  have hboot' := hboot s hsmall
  have hmEq : M s = m := hMs
  have hpowm : (M s)^(1+1/ν) = M s * (M s)^(1/ν) := by
    rw [Real.rpow_add (lt_of_lt_of_eq hmpos (hmEq.symm : m = M s)), Real.rpow_one]
  have hMpos : 0 < M s := by rw [hMs]; exact hmpos
  have hpowbound : (M s)^(1/ν) ≤ d₂^(1/ν) := by
    rw [hMs]
    exact Real.rpow_le_rpow hmpos.le (hmled.trans (min_le_right _ _))
      (one_div_nonneg.mpr hν.le)
  have hcoeff : C*T^(1/L)*(M s)^(1/ν) ≤ 1/2 := by
    calc
      C*T^(1/L)*(M s)^(1/ν) ≤ C*T^(1/L)*d₂^(1/ν) :=
        mul_le_mul_of_nonneg_left hpowbound (mul_nonneg hC.le (Real.rpow_nonneg hT.le _))
      _ = 1/2 := by rw [hd₂pow]; field_simp
  have hcontr : M s ≤ C*T^(1/L)*(M s*(M s)^(1/ν)) := by
    simpa only [hpowm] using hboot'
  have hfinal : M s ≤ M s / 2 := by
    calc
      M s ≤ C*T^(1/L)*(M s*(M s)^(1/ν)) := hcontr
      _ = M s*(C*T^(1/L)*(M s)^(1/ν)) := by ring
      _ ≤ M s*(1/2) := mul_le_mul_of_nonneg_left hcoeff (hMnonneg s)
      _ = M s/2 := by ring
  linarith [hMs, hmpos]

private theorem normalized_smallness_strict
    {T B C₁ C₂ K c₀ L ν a : ℝ}
    (hT : 0 < T) (hB : 0 < B) (hC₂ : 0 < C₂) (hL : 0 < L)
    (hν : 0 < ν)
    (hK : C₁ < K) (hK1 : 0 < K+1) (hc₀ : 0 < c₀)
    (hc₀le : c₀ ≤ ((K-C₁)/(2*C₂*(K+1)^(1+1/ν)))^L)
    (hsmall : T*B^a ≤ c₀) :
    C₁ + C₂*(T*B^a)^(1/L)*(K+1)^(1+1/ν) < K := by
  have hbase : 0 < (K-C₁)/(2*C₂*(K+1)^(1+1/ν)) := by positivity
  have hbaseEq :
      (((K-C₁)/(2*C₂*(K+1)^(1+1/ν)))^L)^(1/L) =
        (K-C₁)/(2*C₂*(K+1)^(1+1/ν)) := by
    rw [← Real.rpow_mul hbase.le]
    have hpow : L*(1/L) = 1 := by field_simp
    rw [hpow, Real.rpow_one]
  have hδ0 : (T*B^a)^(1/L) ≤ c₀^(1/L) :=
    Real.rpow_le_rpow (by positivity) hsmall (one_div_nonneg.mpr hL.le)
  have hδ1 : c₀^(1/L) ≤
      (((K-C₁)/(2*C₂*(K+1)^(1+1/ν)))^L)^(1/L) :=
    Real.rpow_le_rpow hc₀.le hc₀le (one_div_nonneg.mpr hL.le)
  rw [hbaseEq] at hδ1
  have hδ := hδ0.trans hδ1
  have hterm : C₂*(T*B^a)^(1/L)*(K+1)^(1+1/ν) ≤ (K-C₁)/2 := by
    calc
      _ ≤ C₂*((K-C₁)/(2*C₂*(K+1)^(1+1/ν)))*(K+1)^(1+1/ν) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ hC₂.le)
          (Real.rpow_nonneg hK1.le _)
      _ = (K-C₁)/2 := by field_simp
  linarith

private theorem normalized_to_mass_form
    {T B C₁ C₂ K L ν a : ℝ}
    (hT : 0 < T) (hB : 0 < B) (hL : 0 < L)
    (hν : 0 < ν) (hrel : ν*a = L)
    (hK1 : 0 < K+1)
    (hnorm : C₁ + C₂*(T*B^a)^(1/L)*(K+1)^(1+1/ν) < K) :
    C₁*B + C₂*T^(1/L)*((K+1)*B)^(1+1/ν) < K*B := by
  have hratio : a/L = 1/ν := by
    have hh := hrel
    field_simp at hh ⊢
    nlinarith
  have hBpow : (B^a)^(1/L) = B^(1/ν) := by
    rw [← Real.rpow_mul hB.le]
    rw [show a*(1/L) = 1/ν by
      have hh := hratio
      field_simp at hh ⊢
      nlinarith]
  have hBalpha : B^(1+1/ν) = B * B^(1/ν) := by
    rw [Real.rpow_add hB, Real.rpow_one]
  have hKpow : ((K+1)*B)^(1+1/ν) =
      (K+1)^(1+1/ν)*B^(1+1/ν) :=
    Real.mul_rpow hK1.le hB.le
  have hTpow : (T*B^a)^(1/L) =
      T^(1/L)*(B^a)^(1/L) :=
    Real.mul_rpow hT.le (Real.rpow_nonneg hB.le _)
  have hid :
      T^(1/L)*((K+1)*B)^(1+1/ν) =
        (T*B^a)^(1/L)*(K+1)^(1+1/ν)*B := by
    rw [hKpow, hBalpha, hTpow, hBpow]
    ring
  have hterm : C₂*(T*B^a)^(1/L)*(K+1)^(1+1/ν) < K-C₁ := by
    linarith
  have hmul := mul_lt_mul_of_pos_right hterm hB
  calc
    C₁*B + C₂*T^(1/L)*((K+1)*B)^(1+1/ν) =
        C₁*B + C₂*(T^(1/L)*((K+1)*B)^(1+1/ν)) := by ring
    _ = C₁*B + C₂*((T*B^a)^(1/L)*(K+1)^(1+1/ν)*B) := by rw [hid]
    _ = B*(C₁+C₂*(T*B^a)^(1/L)*(K+1)^(1+1/ν)) := by ring
    _ < B*K := by nlinarith
    _ = K*B := by ring

/-- The zero-budget and first-hit bootstrap on one finite window. The budget
`N₀+F` in the local estimate is controlled by the original full budget
`N₀+FI`; the running function is the caller's actual continuous supremum. -/
private theorem first_hit_window_bootstrap
    (c C₁ C₂ L ν a : ℝ) (hc : 0 < c) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hL : 0 < L) (hν : 0 < ν) (ha : 0 < a) (hrel : ν*a = L) :
    ∃ K c₀ : ℝ, 4*C₁+2 < K ∧ 0 < c₀ ∧
    ∀ (b τ Td N₀ F FI : ℝ) (hτ : 0 < τ) (_hτTd : τ ≤ Td)
      (_hN₀ : 0 ≤ N₀) (_hF : 0 ≤ F) (_hFFI : F ≤ FI)
      (M : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ), ℝ)),
      M (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+τ)) ≤ N₀ →
      (∀ s, 0 ≤ M s) →
      (∀ s v, s.val ≤ v.val → M s ≤ M v) →
      (∀ s, τ*(M s+F)^a ≤ c →
        M s ≤ C₁*(N₀+F)+C₂*τ^(1/L)*(M s+F)^(1+1/ν)) →
    let B := N₀+FI
    (B = 0 → N₀ = 0 ∧ F = 0 ∧ FI = 0 ∧ ∀ s, M s = 0) ∧
    (0 < B → Td*B^a ≤ c₀ →
      FI ≤ B ∧
      C₁+C₂*(Td*B^a)^(1/L)*(K+1)^(1+1/ν) < K ∧
      (∀ s, M s < K*B) ∧
      (∀ s, M s ≤ K*B → Td*(M s+FI)^a ≤ c) ∧
      (∀ s, M s = K*B →
        M s ≤ C₁*B+C₂*Td^(1/L)*(M s+FI)^(1+1/ν)) ∧
      (∀ s, M s = K*B → False)) := by
  let K := 4*C₁+3
  let ccut := c/(2*(K+1)^a)
  let csmall := ((K-C₁)/(2*C₂*(K+1)^(1+1/ν)))^L
  let c₀ := min ccut csmall
  have hK : 4*C₁+2 < K := by dsimp [K]; linarith
  have hKgt : 1 < K := by dsimp [K]; linarith
  have hKC₁ : C₁ < K := by dsimp [K]; linarith
  have hK1 : 0 < K+1 := by linarith
  have hcutpos : 0 < ccut := by dsimp [ccut]; positivity
  have hsmallpos : 0 < csmall := by
    dsimp [csmall]
    have : 0 < (K-C₁)/(2*C₂*(K+1)^(1+1/ν)) := by positivity
    exact Real.rpow_pos_of_pos this _
  have hc₀ : 0 < c₀ := by dsimp [c₀]; exact lt_min hcutpos hsmallpos
  have hc₀cut : c₀ ≤ ccut := by dsimp [c₀]; exact min_le_left _ _
  have hc₀small : c₀ ≤ csmall := by dsimp [c₀]; exact min_le_right _ _
  refine ⟨K,c₀,hK,hc₀,?_⟩
  intro b τ Td N₀ F FI hτ hτTd hN₀ hF hFFI M hMinit hM0 hMmono hboot
  dsimp only
  let B := N₀+FI
  have hFI : 0 ≤ FI := hF.trans hFFI
  have hB0 : 0 ≤ B := add_nonneg hN₀ hFI
  have hFIle : FI ≤ B := by dsimp [B]; linarith
  have hTd : 0 < Td := hτ.trans_le hτTd
  constructor
  · intro hBzero
    have hNzero : N₀ = 0 := by linarith
    have hFIzero : FI = 0 := by linarith
    have hFzero : F = 0 := by linarith
    have hMinitial : M (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+τ)) = 0 :=
      le_antisymm (by simpa [hNzero] using hMinit) (hM0 _)
    have hboot0 : ∀ s, τ*(M s)^a ≤ c → M s ≤ C₂*τ^(1/L)*(M s)^(1+1/ν) := by
      intro s hs
      have hh := hboot s (by simpa [hFzero] using hs)
      simpa [hNzero,hFzero] using hh
    exact ⟨hNzero,hFzero,hFIzero,
      zero_of_local_bootstrap hτ hc hC₂ hν ha M hMinitial hM0 hMmono hboot0⟩
  · intro hBpos hsmall
    have hnorm := normalized_smallness_strict hTd hBpos hC₂ hL hν hKC₁ hK1 hc₀
      hc₀small hsmall
    have hmass := normalized_to_mass_form hTd hBpos hL hν hrel hK1 hnorm
    have hsmallOnBound (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ)) (hMs : M s ≤ K*B) :
        Td*(M s+FI)^a ≤ c := by
      have hupper : M s+FI ≤ (K+1)*B := by linarith
      have hbase : 0 ≤ M s+FI := add_nonneg (hM0 s) hFI
      have hpow := Real.rpow_le_rpow hbase hupper ha.le
      have hfac : 0 ≤ (K+1)^a := Real.rpow_nonneg hK1.le _
      have hmul : (K+1)^a*(Td*B^a) ≤ (K+1)^a*c₀ :=
        mul_le_mul_of_nonneg_left hsmall hfac
      have hpowprod : ((K+1)*B)^a = (K+1)^a*B^a := Real.mul_rpow hK1.le hBpos.le
      calc
        Td*(M s+FI)^a ≤ Td*((K+1)*B)^a := mul_le_mul_of_nonneg_left hpow hTd.le
        _ = (K+1)^a*(Td*B^a) := by rw [hpowprod]; ring
        _ ≤ (K+1)^a*c₀ := hmul
        _ ≤ c/2 := by
          have hpowpos : 0 < (K+1)^a := Real.rpow_pos_of_pos hK1 _
          have hh := mul_le_mul_of_nonneg_left hc₀cut hpowpos.le
          dsimp [ccut] at hh
          calc
            (K+1)^a*c₀ ≤ (K+1)^a*(c/(2*(K+1)^a)) := hh
            _ = c/2 := by field_simp
        _ ≤ c := by linarith
    have hbootAtBound (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ)) (hMs : M s ≤ K*B) :
        M s ≤ C₁*B+C₂*Td^(1/L)*(M s+FI)^(1+1/ν) := by
      have hbase : 0 ≤ M s+F := add_nonneg (hM0 s) hF
      have hbaseFI : 0 ≤ M s+FI := add_nonneg (hM0 s) hFI
      have hpow : (M s+F)^a ≤ (M s+FI)^a :=
        Real.rpow_le_rpow hbase (by linarith only [hFFI]) ha.le
      have hs : τ*(M s+F)^a ≤ c := by
        have hh := mul_le_mul hτTd hpow (Real.rpow_nonneg hbase _) hTd.le
        exact hh.trans (hsmallOnBound s hMs)
      have hraw := hboot s hs
      have hfirst : C₁*(N₀+F) ≤ C₁*B := by
        apply mul_le_mul_of_nonneg_left _ hC₁.le
        dsimp [B]
        linarith
      have htimepow : τ^(1/L) ≤ Td^(1/L) :=
        Real.rpow_le_rpow hτ.le hτTd (one_div_nonneg.mpr hL.le)
      have hmasspow : (M s+F)^(1+1/ν) ≤ (M s+FI)^(1+1/ν) :=
        Real.rpow_le_rpow hbase (by linarith only [hFFI]) (by positivity)
      have hmult := mul_le_mul htimepow hmasspow (Real.rpow_nonneg hbase _) 
        (Real.rpow_nonneg hTd.le _)
      have hsecond : C₂*τ^(1/L)*(M s+F)^(1+1/ν) ≤
          C₂*Td^(1/L)*(M s+FI)^(1+1/ν) := by
        have hh := mul_le_mul_of_nonneg_left hmult hC₂.le
        nlinarith only [hh]
      exact hraw.trans (add_le_add hfirst hsecond)
    have hMlt (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+τ)) : M s < K*B := by
      by_contra hnlt
      have hge : K*B ≤ M s := le_of_not_gt hnlt
      have hstart : M (PParabolic.FunctionSpaces.Evolution.initialTime (by linarith : b < b+τ)) ≤ K*B := by
        have hh : B ≤ K*B := by nlinarith
        exact (hMinit.trans (by dsimp [B]; linarith)).trans hh
      have hend : K*B ≤ M (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+τ)) :=
        hge.trans (hMmono s (PParabolic.FunctionSpaces.Evolution.terminalTime (by linarith : b < b+τ)) s.property.2)
      obtain ⟨v,hv⟩ := continuous_Icc_hit hτ M hstart hend
      have hraw := hbootAtBound v (by rw [hv])
      have hbase : 0 ≤ M v+FI := add_nonneg (hM0 v) hFI
      have hupper : M v+FI ≤ (K+1)*B := by rw [hv]; linarith
      have hpower := Real.rpow_le_rpow hbase hupper (show 0 ≤ 1+1/ν by positivity)
      have hcoef : 0 ≤ C₂*Td^(1/L) := mul_nonneg hC₂.le (Real.rpow_nonneg hTd.le _)
      have hh := mul_le_mul_of_nonneg_left hpower hcoef
      have hcontr : K*B ≤ C₁*B+C₂*Td^(1/L)*((K+1)*B)^(1+1/ν) := by
        nlinarith only [hv,hraw,hh]
      linarith only [hcontr,hmass]
    refine ⟨hFIle,hnorm,hMlt,hsmallOnBound,?_,?_⟩
    · intro s hs
      exact hbootAtBound s (by rw [hs])
    · intro s hs
      exact (ne_of_lt (hMlt s)) hs

theorem _root_.PParabolic.Boundary.Internal.Necessity.localized_growth_source_target (n : ℕ) (_hn : 2 ≤ n)
    (p : PParabolic.Exponent) (_hp : 2 < p.val) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (b T M : ℝ), b < T → 0 ≤ M →
    ∀ (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ a d : ℝ, a < d → PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p Set.univ a d U G) →
      PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G →
      MemLp f ⊤ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T) →
      (∃ K : Set (PParabolic.Space n × ℝ), IsCompact K ∧
        ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, y ∉ K → f y = 0) →
      (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T, 0 ≤ f y) →
      Continuous U → (∀ z, 0 ≤ U z) → (∀ z, U z ≤ M) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,b))) →
      BddAbove (Set.range (fun r : {r : ℝ // 0 < r} =>
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T)) →
    let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,b)))
    let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
    let B := N₀+F
    (T-b)*B^(p.val-2) ≤ c →
    let A := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => Set.range (fun r : {r : ℝ // 0 < r} =>
      r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,t.val))
    (∀ t, BddAbove (A t)) ∧
      BddAbove (Set.range (fun t => sSup (A t))) ∧
      (∀ (t : PParabolic.FunctionSpaces.Evolution.Time b T) (r : {r : ℝ // 0 < r}),
        r.val ^ (-PParabolic.Capacity.Internal.Necessity.growthNu n p.val) * ∫ x in PParabolic.euclideanBall r.val, U (x,t.val) ≤ C*B) ∧
      sSup (Set.range (fun t => sSup (A t))) ≤ C*B := by
  obtain ⟨c,C₁,C₂,hc,hC₁,hC₂,Hend⟩ :=
    PParabolic.Boundary.Internal.Necessity.exists_localized_normalized_endpoint_bound n _hn p _hp
  let C₁' := max 1 C₁
  have hC₁' : 0 < C₁' := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hν : 0 < PParabolic.Capacity.Internal.Necessity.growthNu n p.val := by
    rw [(PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p.val _hp).1]
    positivity
  have hL : 0 < PParabolic.Capacity.Internal.Necessity.growthLambda n p.val := by dsimp [PParabolic.Capacity.Internal.Necessity.growthLambda]; positivity
  have ha : 0 < p.val-2 := by linarith
  have hrel : PParabolic.Capacity.Internal.Necessity.growthNu n p.val*(p.val-2) = PParabolic.Capacity.Internal.Necessity.growthLambda n p.val :=
    (PParabolic.Capacity.Internal.Necessity.growth_parameters_and_norm n p.val _hp).2.1
  obtain ⟨K,c₀,hK,hc₀,Hhit⟩ := Wiener.Necessity.first_hit_window_bootstrap c C₁' C₂
    (PParabolic.Capacity.Internal.Necessity.growthLambda n p.val) (PParabolic.Capacity.Internal.Necessity.growthNu n p.val) (p.val-2) hc hC₁' hC₂ hL hν ha hrel
  refine ⟨c₀,K,hc₀,by linarith,?_⟩
  intro b T M hbt hM U f G hlocal he hf hfcompact hf0 hU hU0 hUM hN0 hF
  dsimp only
  intro hsmall
  let ν := PParabolic.Capacity.Internal.Necessity.growthNu n p.val
  let L := PParabolic.Capacity.Internal.Necessity.growthLambda n p.val
  let N₀ := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val ^ (-ν) * ∫ x in PParabolic.euclideanBall r.val, U (x,b)))
  let F := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val ^ (-ν) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b T))
  let B := N₀+F
  have hNnonneg : 0 ≤ N₀ := by
    have hn := (PParabolic.Boundary.Internal.Necessity.bounded_source_normalized_mass_tail p.val M _hp hM U hU hU0 hUM b 1 (by norm_num)).1
    exact hn.trans (le_csSup hN0 ⟨⟨1,by norm_num⟩,rfl⟩)
  have hFnonneg : 0 ≤ F := PParabolic.Boundary.Internal.Necessity.localized_forcing_norm_nonnegative p.val f hf0 hF
  have hBnonneg : 0 ≤ B := add_nonneg hNnonneg hFnonneg
  have hfint := PParabolic.Boundary.Internal.Necessity.bounded_compact_forcing_integrable f hf hfcompact
  have hρbound (ρ : ℝ) (hρ : 0 < ρ) :
      ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ r : {r : ℝ // ρ ≤ r},
        r.val ^ (-ν) * ∫ x in PParabolic.euclideanBall r.val, U (x,t.val) ≤ K*B := by
    let A := fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => Set.range (fun r : {r : ℝ // ρ ≤ r} =>
      r.val ^ (-ν) * ∫ x in PParabolic.euclideanBall r.val, U (x,q.val))
    let N := fun q => sSup (A q)
    let Mr := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => sSup (N '' {q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | q.val ≤ t.val})
    have htrace := PParabolic.Boundary.Internal.Necessity.bounded_source_restricted_growth_and_running_max hbt p.val ρ M _hp hρ hM U hU hU0 hUM
    change (∀ t, BddAbove (A t)) ∧ Continuous N ∧
      (∀ t, ∃ s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, s.val ≤ t.val ∧ Mr t = N s) ∧ Continuous Mr at htrace
    have hshape := PParabolic.Boundary.Internal.Necessity.localized_running_norm_initial_and_monotone hbt p.val ρ M _hp hρ hM U hU hU0 hUM hN0
    change Mr (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ≤ N₀ ∧ (∀ t, 0 ≤ Mr t) ∧
      (∀ s t, s.val ≤ t.val → Mr s ≤ Mr t) at hshape
    let Mc : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ) := ⟨Mr,htrace.2.2.2⟩
    have hboot (s : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (hs : (T-b)*(Mr s+F)^(p.val-2) ≤ c) :
        Mr s ≤ C₁'*(N₀+F)+C₂*(T-b)^(1/L)*(Mr s+F)^(1+1/ν) := by
      obtain ⟨v,hvs,hMs⟩ := htrace.2.2.1 s
      by_cases hvb : v.val = b
      · have hv : v = PParabolic.FunctionSpaces.Evolution.initialTime hbt := Subtype.ext hvb
        have hNle : N v ≤ Mr (PParabolic.FunctionSpaces.Evolution.initialTime hbt) := by
          have hi : IsCompact {q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | q.val ≤ b} :=
            isCompact_univ.of_isClosed_subset (isClosed_le continuous_subtype_val continuous_const) (subset_univ _)
          apply le_csSup (hi.image htrace.2.1).bddAbove
          exact ⟨v,show v.val ≤ b from hvb.le,rfl⟩
        have hcoef : 1 ≤ C₁' := le_max_left _ _
        have hB0 : 0 ≤ N₀+F := add_nonneg hNnonneg hFnonneg
        have hextra : 0 ≤ C₂*(T-b)^(1/L)*(Mr s+F)^(1+1/ν) :=
          mul_nonneg (mul_nonneg hC₂.le (Real.rpow_nonneg (sub_nonneg.mpr hbt.le) _))
            (Real.rpow_nonneg (add_nonneg (hshape.2.1 s) hFnonneg) _)
        nlinarith only [hMs,hNle,hshape.1,hcoef,hNnonneg,hFnonneg,hB0,hextra]
      · have hvpos : b < v.val := lt_of_le_of_ne v.property.1 (Ne.symm hvb)
        have hvT : v.val ≤ T := v.property.2
        have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b v.val ≤ PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T :=
          PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono Subset.rfl (Ioo_subset_Ioo_right hvT)
        obtain ⟨hFv,hFvle⟩ := PParabolic.Boundary.Internal.Necessity.localized_forcing_norm_restrict hvpos hvT p.val f hfint hf0 hF
        let Fv := sSup (Set.range (fun r : {r : ℝ // 0 < r} =>
          r.val ^ (-ν) * ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall r.val) b v.val))
        have hFv0 : 0 ≤ Fv := PParabolic.Boundary.Internal.Necessity.localized_forcing_norm_nonnegative p.val f (ae_mono hμ hf0) hFv
        have hMvle : Mr v ≤ Mr s := hshape.2.2 v s hvs
        have hbase : 0 ≤ Mr v+Fv := add_nonneg (hshape.2.1 v) hFv0
        have hbasele : Mr v+Fv ≤ Mr s+F := by linarith only [hMvle,hFvle]
        have htime : v.val-b ≤ T-b := sub_le_sub_right hvT b
        have hpow := Real.rpow_le_rpow hbase hbasele ha.le
        have hsmallv : (v.val-b)*(Mr v+Fv)^(p.val-2) ≤ c := by
          have hh := mul_le_mul htime hpow (Real.rpow_nonneg hbase _) (sub_nonneg.mpr hbt.le)
          exact hh.trans hs
        let Nr : ℝ → ℝ := fun x => sSup (Set.range (fun r : {r : ℝ // ρ ≤ r} =>
          r.val ^ (-ν) * ∫ y in PParabolic.euclideanBall r.val, U (y,x)))
        have hw : sSup ((fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b v.val => Nr q.val) ''
            {q : PParabolic.FunctionSpaces.Evolution.ClosedTime b v.val | q.val ≤ v.val}) = Mr v := by
          have hsall : {q : PParabolic.FunctionSpaces.Evolution.ClosedTime b v.val | q.val ≤ v.val} = Set.univ := by
            ext q
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            exact q.property.2
          rw [hsall, PParabolic.Boundary.Internal.Necessity.localized_running_max_window_eq hvpos.le hvT Nr]
        obtain ⟨Kf,hKf,houtside⟩ := hfcompact
        have hend := Hend b v.val ρ M hvpos hρ hM U f G hlocal
          (he.restrict Subset.rfl le_rfl hvT) (hf.mono_measure hμ)
          ⟨Kf,hKf,ae_mono hμ houtside⟩ (ae_mono hμ hf0) hU hU0 hUM hN0 hFv
        dsimp only at hend
        have hsmallv' : (v.val-b)*
            (sSup ((fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b v.val => Nr q.val) ''
              {q : PParabolic.FunctionSpaces.Evolution.ClosedTime b v.val | q.val ≤ v.val}) + Fv)^(p.val-2) ≤ c := by
          rw [hw]
          exact hsmallv
        have hend' := hend hsmallv'
        have htimepow : (v.val-b)^(1/L) ≤ (T-b)^(1/L) :=
          Real.rpow_le_rpow (sub_nonneg.mpr hvpos.le) htime (by positivity)
        have hmasspow : (Mr v+Fv)^(1+1/ν) ≤ (Mr s+F)^(1+1/ν) :=
          Real.rpow_le_rpow hbase hbasele (by positivity)
        have hmulpow := mul_le_mul htimepow hmasspow (Real.rpow_nonneg hbase _) (Real.rpow_nonneg (sub_nonneg.mpr hbt.le) _)
        have hfirst : C₁*(N₀+Fv) ≤ C₁'*(N₀+F) := by
          have h1 := mul_le_mul_of_nonneg_left (show N₀+Fv ≤ N₀+F by linarith only [hFvle]) hC₁.le
          have h2 := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) C₁) (show 0 ≤ N₀+F from add_nonneg hNnonneg hFnonneg)
          exact h1.trans h2
        have hsecond : C₂*(v.val-b)^(1/L)*(Mr v+Fv)^(1+1/ν) ≤
            C₂*(T-b)^(1/L)*(Mr s+F)^(1+1/ν) := by
          have hh := mul_le_mul_of_nonneg_left hmulpow hC₂.le
          nlinarith only [hh]
        have hNv : N v ≤ C₁'*(N₀+F)+C₂*(T-b)^(1/L)*(Mr s+F)^(1+1/ν) := by
          let : Nonempty {r : ℝ // ρ ≤ r} := ⟨⟨ρ, le_rfl⟩⟩
          apply csSup_le (Set.range_nonempty _)
          rintro _ ⟨r,rfl⟩
          have hh := hend' r.val r.property
          change r.val ^ (-ν) * (∫ x in PParabolic.euclideanBall r.val, U (x,v.val)) ≤
            C₁*(N₀+Fv) + C₂*(v.val-b)^(1/L) *
              (sSup ((fun q : PParabolic.FunctionSpaces.Evolution.ClosedTime b v.val => Nr q.val) ''
                {q : PParabolic.FunctionSpaces.Evolution.ClosedTime b v.val | q.val ≤ v.val}) + Fv)^(1+1/ν) at hh
          rw [hw] at hh
          exact hh.trans (add_le_add hfirst hsecond)
        linarith only [hMs,hNv]
    have hhit' : ∀ (M' : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ)),
        M' (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ≤ N₀ → (∀ s, 0 ≤ M' s) →
        (∀ s v, s.val ≤ v.val → M' s ≤ M' v) →
        (∀ s, (T-b)*(M' s+F)^(p.val-2) ≤ c →
          M' s ≤ C₁'*(N₀+F)+C₂*(T-b)^(1/L)*(M' s+F)^(1+1/ν)) →
        (B = 0 → N₀ = 0 ∧ F = 0 ∧ F = 0 ∧ ∀ s, M' s = 0) ∧
        (0 < B → (T-b)*B^(p.val-2) ≤ c₀ →
          F ≤ B ∧ C₁'+C₂*((T-b)*B^(p.val-2))^(1/L)*(K+1)^(1+1/ν) < K ∧
          (∀ s, M' s < K*B) ∧
          (∀ s, M' s ≤ K*B → (T-b)*(M' s+F)^(p.val-2) ≤ c) ∧
          (∀ s, M' s = K*B → M' s ≤ C₁'*B+C₂*(T-b)^(1/L)*(M' s+F)^(1+1/ν)) ∧
          (∀ s, M' s = K*B → False)) := by
      generalize hτ : T-b = τ
      have heq : T = b+τ := by linarith
      subst T
      simpa only [add_sub_cancel_left] using
        (Hhit b τ τ N₀ F F (by linarith) le_rfl hNnonneg hFnonneg le_rfl)
    have hh := hhit' Mc hshape.1 hshape.2.1 hshape.2.2 hboot
    have hMr (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : Mr t ≤ K*B := by
      by_cases hz : B = 0
      · have hzM := (hh.1 hz).2.2.2 t
        change Mr t = 0 at hzM
        rw [hzM,hz,mul_zero]
      · have hpB : 0 < B := lt_of_le_of_ne hBnonneg (Ne.symm hz)
        exact le_of_lt ((hh.2 hpB hsmall).2.2.1 t)
    intro t r
    have hNle : N t ≤ Mr t := by
      have hi : IsCompact {q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T | q.val ≤ t.val} :=
        isCompact_univ.of_isClosed_subset (isClosed_le continuous_subtype_val continuous_const) (subset_univ _)
      exact le_csSup (hi.image htrace.2.1).bddAbove ⟨t,show t.val ≤ t.val from le_rfl,rfl⟩
    exact (le_csSup (htrace.1 t) ⟨r,rfl⟩).trans (hNle.trans (hMr t))
  let A := fun t : PParabolic.FunctionSpaces.Evolution.Time b T => Set.range (fun r : {r : ℝ // 0 < r} =>
    r.val ^ (-ν) * ∫ x in PParabolic.euclideanBall r.val, U (x,t.val))
  have hpoint (t : PParabolic.FunctionSpaces.Evolution.Time b T) (r : {r : ℝ // 0 < r}) :
      r.val ^ (-ν) * ∫ x in PParabolic.euclideanBall r.val, U (x,t.val) ≤ K*B :=
    hρbound r.val r.property (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) ⟨r.val,le_rfl⟩
  have hAbdd (t : PParabolic.FunctionSpaces.Evolution.Time b T) : BddAbove (A t) := ⟨K*B,by
    rintro _ ⟨r,rfl⟩
    exact hpoint t r⟩
  have hsup (t : PParabolic.FunctionSpaces.Evolution.Time b T) : sSup (A t) ≤ K*B := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨r,rfl⟩
    exact hpoint t r
  have htbdd : BddAbove (Set.range (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => sSup (A t))) :=
    ⟨K*B,by rintro _ ⟨t,rfl⟩; exact hsup t⟩
  refine ⟨hAbdd,htbdd,hpoint,?_⟩
  have : Nonempty (PParabolic.FunctionSpaces.Evolution.Time b T) := ⟨⟨(b+T)/2,by constructor <;> linarith⟩⟩
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨t,rfl⟩; exact hsup t)
end Wiener.Necessity
