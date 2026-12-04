/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.Cold.LiteralDefinitions
public import PParabolic.Regularity.Degenerate.Cold.NegativeEnergy
public import PParabolic.Regularity.Degenerate.Cold.RefinedCutoffs
public import PParabolic.Regularity.Degenerate.Cold.ReverseHolderDefect
public import PParabolic.Regularity.Degenerate.Cold.TransformedSlices
public import PParabolic.Regularity.Degenerate.Cold.SpatialGN
public import PParabolic.Regularity.Degenerate.Cold.ParabolicGN
public import PParabolic.Regularity.Degenerate.Cold.TransformedRange
public import PParabolic.Analysis.Geometry.EuclideanBall
public import PParabolic.Regularity.Degenerate.Cold.NegativeTesting
public import PParabolic.Regularity.Power.Integrability
public import PParabolic.FunctionSpaces.Sobolev.Nonlinear.Continuity
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

private theorem proveHCStep1_coldRadius_bounds (rho : ℝ) (M j : ℕ)
    (hrho : 1 < rho) (hrho2 : rho < 2) (hj : j ≤ M) :
    rho ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j ≤ 2 := by
  let B : ℝ := 1 - (2 : ℝ)^(-(M : ℝ)-1)
  have hpowNegSucc (m : ℕ) :
      (2 : ℝ)^(-(m : ℝ)-1) = ((2 : ℝ)^(m+1))⁻¹ := by
    have hexp : -(m : ℝ)-1 = -((m+1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [hexp, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)) ((m+1 : ℕ) : ℝ)]
    rw [← Real.rpow_natCast]
  have hpowM : (2 : ℝ)^(-(M : ℝ)-1) < 1 := by
    rw [hpowNegSucc]
    have hpow : 1 < (2 : ℝ)^(M+1) := one_lt_pow₀ (by norm_num) (by omega)
    exact inv_lt_one_of_one_lt₀ hpow
  have hB : 0 < B := by dsimp [B]; linarith
  have hpowOrder : (2 : ℝ)^(-(M : ℝ)-1) ≤ (2 : ℝ)^(-(j : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ))
    have hjR : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
    linarith
  have hpowJle1 : (2 : ℝ)^(-(j : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : 1 ≤ (2 : ℝ))
      (neg_nonpos.mpr (Nat.cast_nonneg j))
  have hnum0 : 0 ≤ 1-(2 : ℝ)^(-(j : ℝ)) := sub_nonneg.mpr hpowJle1
  have hnumB : 1-(2 : ℝ)^(-(j : ℝ)) ≤ B := by
    dsimp only [B]
    exact sub_le_sub_left hpowOrder 1
  have hfrac0 : 0 ≤ (1-(2 : ℝ)^(-(j : ℝ)))/B := div_nonneg hnum0 hB.le
  have hfrac1 : (1-(2 : ℝ)^(-(j : ℝ)))/B ≤ 1 := (div_le_one hB).2 hnumB
  have hformula : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j =
      2-(2-rho)*((1-(2 : ℝ)^(-(j : ℝ)))/B) := by
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius, B]
    ring
  rw [hformula]
  have hdelta : 0 < 2-rho := by linarith
  constructor
  · have hprod : (2-rho)*((1-(2 : ℝ)^(-(j : ℝ)))/B) ≤ 2-rho := by
      calc
        _ ≤ (2-rho)*1 := mul_le_mul_of_nonneg_left hfrac1 hdelta.le
        _ = 2-rho := by ring
    linarith
  · have hprod : 0 ≤ (2-rho)*((1-(2 : ℝ)^(-(j : ℝ)))/B) :=
      mul_nonneg hdelta.le hfrac0
    linarith

private theorem proveHCStep1_sourcePaths_restrict {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpembed : 2*(n : ℝ)/((n : ℝ)+2) < p.val)
    {R : ℝ} (hR0 : 0 ≤ R) (hR2 : R ≤ 2)
    {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpembed (PParabolic.euclideanBall (n := n) 2)
      0 ((2 : ℝ)^p.val) v G) :
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpembed (PParabolic.euclideanBall (n := n) R)
      0 (R^p.val) v G := by
  intro E hEopen hEbounded hEcompact hEsubset a c ha hac hc
  have hEsubset2 : closure E ⊆ PParabolic.euclideanBall (n := n) 2 := by
    intro x hx
    change PParabolic.spatialLength x < 2
    exact (hEsubset hx).trans_le hR2
  have hRp : R^p.val ≤ (2 : ℝ)^p.val :=
    Real.rpow_le_rpow hR0 hR2 p.pos.le
  exact h E hEopen hEbounded hEcompact hEsubset2 a c ha hac (hc.trans_le hRp)

private theorem proveHCStep1_l2Path_restrict {n : ℕ} {D E : Set (PParabolic.Space n)}
    {a b c : ℝ} {v : PParabolic.Space n × ℝ → ℝ}
    (hED : E ⊆ D) (hcb : c ≤ b)
    (h : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldLocalL2Path D a b v) : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldLocalL2Path E a c v := by
  intro F hFopen hFcompact hFE t ht
  have hFD : closure F ⊆ D := hFE.trans hED
  have htB : t ∈ Ico a b := ⟨ht.1, lt_of_lt_of_le ht.2 hcb⟩
  obtain ⟨hmem, hcont⟩ := h F hFopen hFcompact hFD t htB
  have htime : Ico a c ⊆ Ico a b := by
    intro τ hτ
    exact ⟨hτ.1, lt_of_lt_of_le hτ.2 hcb⟩
  exact ⟨hmem, hcont.mono_left (nhdsWithin_mono t htime)⟩

private theorem proveHCStep1_integrable_rpow_bounded {α : Type*}
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} {B q : ℝ}
    (hf : AEStronglyMeasurable f μ)
    (hB : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ B) (hq : 0 < q) :
    Integrable (fun x => f x^q) μ := by
  have hmeas : AEStronglyMeasurable (fun x => f x^q) μ :=
    (Real.continuous_rpow_const hq.le).comp_aestronglyMeasurable hf
  have hbound : ∀ᵐ x ∂μ, ‖f x^q‖ ≤ B^q := by
    filter_upwards [hB] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.1 q)]
    exact Real.rpow_le_rpow hx.1 hx.2 hq.le
  exact (integrable_const (B^q)).mono' hmeas hbound

end Wiener.LocalEnergy.Degenerate

namespace Wiener.LocalEnergy.Degenerate


private theorem cold_rpow_add_le_two_rpow_mul_add {a b r : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a+b)^r ≤ (2:ℝ)^r*(a^r+b^r) := by
  have hab : a+b ≤ 2*max a b := by
    calc
      a+b ≤ max a b + max a b := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = _ := by ring
  calc
    (a+b)^r ≤ (2*max a b)^r := Real.rpow_le_rpow (add_nonneg ha hb) hab hr
    _ = (2:ℝ)^r*(max a b)^r := Real.mul_rpow (by norm_num) (ha.trans (le_max_left _ _))
    _ = (2:ℝ)^r*max (a^r) (b^r) := by rw [Real.rpow_max ha hb hr]
    _ ≤ (2:ℝ)^r*(a^r+b^r) :=
      mul_le_mul_of_nonneg_left
        (max_le_add_of_nonneg (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _))
        (Real.rpow_nonneg (by norm_num) _)

private theorem coldRadius_bounds_up_to_succ {rho : ℝ} {M k : ℕ}
    (_hrho : 1 < rho) (hrho2 : rho < 2) (hk : k ≤ M+1) :
    rho ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M k ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M k ≤ 2 := by
  let B : ℝ := 1-(2:ℝ)^(-(M:ℝ)-1)
  have hpowNegSucc (m : ℕ) : (2:ℝ)^(-(m:ℝ)-1) = (2^(m+1))⁻¹ := by
    have hexp : -(m:ℝ)-1 = -((m+1:ℕ):ℝ) := by
      rw [Nat.cast_add,Nat.cast_one]
      ring
    rw [hexp,Real.rpow_neg (by norm_num : 0≤(2:ℝ)) ((m+1:ℕ):ℝ)]
    rw [← Real.rpow_natCast]
  have hpowM : (2:ℝ)^(-(M:ℝ)-1) < 1 := by
    rw [hpowNegSucc]
    have hpow : 1 < (2:ℝ)^(M+1) := one_lt_pow₀ (by norm_num) (by omega)
    exact inv_lt_one_of_one_lt₀ hpow
  have hB : 0 < B := by dsimp [B]; linarith
  have hpowOrder : (2:ℝ)^(-(M:ℝ)-1) ≤ (2:ℝ)^(-(k:ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : 1≤(2:ℝ))
    have hkR : (k:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast hk
    linarith
  have hpowK : (2:ℝ)^(-(k:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : 1≤(2:ℝ))
      (neg_nonpos.mpr (Nat.cast_nonneg k))
  have hnum0 : 0≤1-(2:ℝ)^(-(k:ℝ)) := sub_nonneg.mpr hpowK
  have hnumB : 1-(2:ℝ)^(-(k:ℝ)) ≤ B := by
    dsimp only [B]
    exact sub_le_sub_left hpowOrder 1
  have hfrac0 : 0≤(1-(2:ℝ)^(-(k:ℝ)))/B := div_nonneg hnum0 hB.le
  have hfrac1 : (1-(2:ℝ)^(-(k:ℝ)))/B ≤ 1 := (div_le_one hB).2 hnumB
  have hformula : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M k =
      2-(2-rho)*((1-(2:ℝ)^(-(k:ℝ)))/B) := by
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius,B]
    ring
  rw [hformula]
  constructor
  · have hd : 0<2-rho := by linarith
    have hp : (2-rho)*((1-(2:ℝ)^(-(k:ℝ)))/B) ≤ 2-rho :=
      (mul_le_mul_of_nonneg_left hfrac1 hd.le).trans_eq (by ring)
    linarith
  · have hp : 0≤(2-rho)*((1-(2:ℝ)^(-(k:ℝ)))/B) :=
      mul_nonneg (by linarith) hfrac0
    linarith

private theorem coldRadius_next_strict {rho : ℝ} {M j : ℕ}
    (_hrho : 1 < rho) (hrho2 : rho < 2) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M (j+1) < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j := by
  let B : ℝ := 1-(2:ℝ)^(-(M:ℝ)-1)
  have hpowNegSucc (m : ℕ) : (2:ℝ)^(-(m:ℝ)-1) = (2^(m+1))⁻¹ := by
    have hexp : -(m:ℝ)-1 = -((m+1:ℕ):ℝ) := by
      rw [Nat.cast_add,Nat.cast_one]
      ring
    rw [hexp,Real.rpow_neg (by norm_num : 0≤(2:ℝ)) ((m+1:ℕ):ℝ)]
    rw [← Real.rpow_natCast]
  have hpowM : (2:ℝ)^(-(M:ℝ)-1) < 1 := by
    rw [hpowNegSucc]
    have hpow : 1 < (2:ℝ)^(M+1) := one_lt_pow₀ (by norm_num) (by omega)
    exact inv_lt_one_of_one_lt₀ hpow
  have hB : 0<B := by dsimp [B]; linarith
  have hpowHalf : (2:ℝ)^(-(j:ℝ)-1)=(2:ℝ)^(-(j:ℝ))/2 := by
    calc
      (2:ℝ)^(-(j:ℝ)-1)=(2:ℝ)^(-(j:ℝ)+(-1)) := by ring_nf
      _=(2:ℝ)^(-(j:ℝ))*(2:ℝ)^(-1) := Real.rpow_add (by norm_num) _ _
      _=(2:ℝ)^(-(j:ℝ))/2 := by rw [Real.rpow_neg (by norm_num : 0≤(2:ℝ)) 1,Real.rpow_one]; ring
  have hdiff : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M (j+1) =
      (2-rho)*(2:ℝ)^(-(j:ℝ)-1)/B := by
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius,B]
    rw [show -((j+1:ℕ):ℝ)=-(j:ℝ)-1 by push_cast; ring,hpowHalf]
    field_simp [hB.ne']
    ring
  have hpos : 0 < (2-rho)*(2:ℝ)^(-(j:ℝ)-1)/B :=
    div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _)) hB
  linarith [hdiff]

local notation3 "coldMoment" => (fun {n : ℕ} (v : PParabolic.Space n × ℝ → ℝ) (R S q : ℝ) =>
  ∫ z in PParabolic.euclideanBall R ×ˢ Ioo 0 S, (v z)^q)

local notation3 "coldLocalL2Path" => (fun {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) =>
  ∀ E : Set (PParabolic.Space n), IsOpen E → IsCompact (closure E) → closure E ⊆ D →
    ∀ t ∈ Ico a b,
      MemLp (fun x => v (x,t)) 2 (volume.restrict E) ∧
      Tendsto (fun tau => eLpNorm (fun x => v (x,tau)-v (x,t)) 2
        (volume.restrict E)) (𝓝[Ico a b] t) (𝓝 0))

local notation3 "coldRadius" => (fun (rho : ℝ) (M j : ℕ) =>
  2-(2-rho)*(1-(2 : ℝ)^(-(j : ℝ)))/(1-(2 : ℝ)^(-(M : ℝ)-1)))

private theorem proveHCStep2_mlow_bound {n : ℕ} (p : PParabolic.Exponent)
    (Mlow : ℝ≥0∞) (D : Set (PParabolic.Space n)) (T delta e : ℝ)
    (v phi : PParabolic.Space n × ℝ → ℝ) (Cneg Ccut Lcut hMoment Kgrad : ℝ)
    (hMlowEq : Mlow = essSup (fun t => ∫⁻ x in D,
      ENNReal.ofReal (v (x,t)^delta*phi (x,t)^p.val))
      (volume.restrict (Ioo 0 T)))
    (hXboundQ : essSup (fun t => ∫⁻ x in D,
      ENNReal.ofReal (v (x,t)^delta*phi (x,t)^p.val))
      (volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal (2*Cneg*Ccut*Lcut^p.val*hMoment/(e^p.val*delta)))
    (hKlow : 2*Cneg*Ccut ≤ Kgrad)
    (hfactor0 : 0 ≤ Lcut^p.val*hMoment)
    (hdenom0 : 0 ≤ e^p.val*delta) :
    Mlow ≤ ENNReal.ofReal (Kgrad*Lcut^p.val*hMoment/(e^p.val*delta)) := by
  rw [hMlowEq]
  have hnum : 2*Cneg*Ccut*Lcut^p.val*hMoment ≤ Kgrad*Lcut^p.val*hMoment := by
    calc
      _ = (2*Cneg*Ccut)*(Lcut^p.val*hMoment) := by ring
      _ ≤ Kgrad*(Lcut^p.val*hMoment) := mul_le_mul_of_nonneg_right hKlow hfactor0
      _ = _ := by ring
  exact hXboundQ.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right hnum hdenom0))

private theorem proveHCStep2_finish {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (rho : ℝ) (hrho : 1 < rho) (hrho2 : rho < 2)
    (M j : ℕ) (epsilon : ℝ)
    (he0 : -1 < epsilon) (he1 : epsilon < 0)
    (R rinner T : ℝ) (D : Set (PParabolic.Space n)) (Q Qinner : Set (PParabolic.Space n × ℝ))
    (hQinnerdef : Qinner = PParabolic.euclideanBall rinner ×ˢ Ioo 0 (rinner^p.val))
    (hRdef : R = coldRadius rho M j)
    (hrinnerdef : rinner = coldRadius rho M (j+1))
    (hTdef : T = R^p.val)
    (hQinnerSub : Qinner ⊆ Q)
    (hmuProduct : volume.restrict Q =
      (volume.restrict D).prod (volume.restrict (Ioo 0 T)))
    (v phi : PParabolic.Space n × ℝ → ℝ) (L : ℝ)
    (hrangeQ : ∀ᵐ z ∂volume.restrict Q, 1 ≤ v z ∧ v z ≤ L)
    (hphi01 : ∀ z, 0 ≤ phi z ∧ phi z ≤ 1)
    (hinner : ∀ z ∈ PParabolic.euclideanBall rinner ×ˢ Ioo 0 (rinner^p.val), phi z = 1)
    (f : ℝ → PParabolic.Space n → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hfFormula : ∀ t x, f t x =
      v (x,t)^((p.val-1+epsilon)/p.val) *
        phi (x,t)^((p.val*(p.val-1+epsilon)/(1+epsilon))/p.val))
    (hvmeas : AEStronglyMeasurable v (volume.restrict Q))
    (hVcoefMeas : AEStronglyMeasurable
      (fun z => v z^((p.val-1+epsilon)/p.val)) (volume.restrict Q))
    (hphiPowMeas : ∀ q : ℝ, 0 ≤ q →
      AEStronglyMeasurable (fun z => phi z^q) (volume.restrict Q))
    (Mlow : ℝ≥0∞) (Cgn Kgrad Lcut hMoment C : ℝ) (hCgn0 : 0 ≤ Cgn)
    (hGN :
      (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^
          (p.val+p.val*(p.val*(1+epsilon)/(p.val-1+epsilon))/(n:ℝ))
          ∂volume.restrict D ∂volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal Cgn *
          (∫⁻ t, ∫⁻ x, ‖H (x,t)‖ₑ^p.val ∂volume.restrict D
            ∂volume.restrict (Ioo 0 T))*Mlow^(p.val/(n:ℝ)))
    (hGradBound :
      (∫⁻ t, ∫⁻ x, ‖H (x,t)‖ₑ^p.val ∂volume.restrict D
        ∂volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal (Kgrad*Lcut^p.val*hMoment/
          ((abs epsilon)^p.val*(1+epsilon))))
    (hMlowBound : Mlow ≤ ENNReal.ofReal (Kgrad*Lcut^p.val*hMoment/
      ((abs epsilon)^p.val*(1+epsilon))))
    (hBgradSource0 : 0 ≤ Kgrad*Lcut^p.val*hMoment/
      ((abs epsilon)^p.val*(1+epsilon)))
    (hMomentEq : hMoment = coldMoment v R T (p.val-1+epsilon))
    (hLcutpow : Lcut^p.val = (2:ℝ)^((j:ℝ)*p.val)/(2-rho)^p.val)
    (hCeq : C = (Cgn+1)*Kgrad)
    (hkap3 : (1+p.val*(1+epsilon)/((n:ℝ)*(p.val-1+epsilon))) *
        (p.val-1+epsilon) =
          p.val-1+p.val/(n:ℝ)+(1+p.val/(n:ℝ))*epsilon)
    (hkap4 : (1+p.val*(1+epsilon)/((n:ℝ)*(p.val-1+epsilon)))*p.val =
        p.val+p.val*(p.val*(1+epsilon)/(p.val-1+epsilon))/(n:ℝ)) :
    let gamma := 1+p.val/n
    coldMoment v (coldRadius rho M (j+1)) ((coldRadius rho M (j+1))^p.val)
        (p.val-1+p.val/n+gamma*epsilon) ≤
      (C*(2:ℝ)^((j:ℝ)*p.val)/
        ((abs epsilon)^p.val*(1+epsilon)*(2-rho)^p.val)*
        coldMoment v (coldRadius rho M j) ((coldRadius rho M j)^p.val)
          (p.val-1+epsilon))^gamma := by
  let delta : ℝ := 1+epsilon
  let alpha : ℝ := p.val-1+epsilon
  let beta : ℝ := p.val*alpha/delta
  let d : ℝ := p.val*delta/alpha
  let gamma : ℝ := 1+p.val/(n:ℝ)
  let qout : ℝ := p.val-1+p.val/(n:ℝ)+gamma*epsilon
  let theta : ℝ := p.val/(n:ℝ)
  have hnReal : 0 < (n:ℝ) := by positivity
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  have halpha : 0 < alpha := by dsimp [alpha]; linarith [hp,he0]
  have hqoutPos : 0 < qout := by
    have hqoutId : qout=alpha+p.val*delta/(n:ℝ) := by
      dsimp [qout,gamma,alpha,delta]
      ring
    rw [hqoutId]
    positivity
  have hkap3' :
      (1+p.val*delta/((n:ℝ)*alpha))*alpha = qout := by
    change (1+p.val*(1+epsilon)/((n:ℝ)*(p.val-1+epsilon)))*
      (p.val-1+epsilon) =
        p.val-1+p.val/(n:ℝ)+(1+p.val/(n:ℝ))*epsilon
    exact hkap3
  have hkap4' :
      (1+p.val*delta/((n:ℝ)*alpha))*p.val = p.val+p.val*d/(n:ℝ) := by
    change (1+p.val*(1+epsilon)/((n:ℝ)*(p.val-1+epsilon)))*p.val =
      p.val+p.val*(p.val*(1+epsilon)/(p.val-1+epsilon))/(n:ℝ)
    exact hkap4
  have hQinnerMeas : MeasurableSet Qinner := by
    rw [hQinnerdef]
    exact (PParabolic.Analysis.isOpen_euclideanBall rinner).measurableSet.prod measurableSet_Ioo
  have hVinner : ∀ᵐ z ∂volume.restrict Qinner, 1≤v z ∧ v z≤L := by
    exact hrangeQ.filter_mono (ae_mono (Measure.restrict_mono hQinnerSub le_rfl))
  have hVinnerMeas : AEStronglyMeasurable v (volume.restrict Qinner) := by
    exact hvmeas.mono_measure (Measure.restrict_mono hQinnerSub le_rfl)
  have hvinnerBound : ∀ᵐ z ∂volume.restrict Qinner,
      0≤v z ∧ v z≤max L 1 := by
    filter_upwards [hVinner] with z hz
    exact ⟨by linarith,le_trans hz.2 (le_max_left L 1)⟩
  have : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall rinner)) :=
    isFiniteMeasure_restrict.mpr
      (PParabolic.Analysis.isBounded_euclideanBall (n:=n) rinner).measure_lt_top.ne
  let nuInner : Measure ℝ := volume.restrict (Ioo 0 (rinner^p.val))
  have : IsFiniteMeasure nuInner :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hQinnerProd : volume.restrict Qinner =
      (volume.restrict (PParabolic.euclideanBall rinner)).prod nuInner := by
    rw [hQinnerdef]
    dsimp [nuInner]
    rw [Measure.volume_eq_prod (PParabolic.Space n) ℝ,← Measure.prod_restrict]
  let : IsFiniteMeasure (volume.restrict Qinner) := hQinnerProd ▸ inferInstance
  have hVqInt : Integrable (fun z => v z^qout) (volume.restrict Qinner) :=
    proveHCStep1_integrable_rpow_bounded hVinnerMeas hvinnerBound hqoutPos
  have hVqNonneg : ∀ᵐ z ∂volume.restrict Qinner, 0≤v z^qout := by
    filter_upwards [hVinner] with z hz
    exact Real.rpow_nonneg (by linarith [hz.1]) _
  have hMomentInnerENN :
      ENNReal.ofReal (coldMoment v rinner (rinner^p.val) qout) =
        ∫⁻ z in Qinner, ENNReal.ofReal (v z^qout) := by
    simpa only [hQinnerdef] using
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hVqInt hVqNonneg)
  have hInnerpoint : ∀ᵐ z ∂volume.restrict Qinner,
      ENNReal.ofReal (v z^qout) =
        ‖f z.2 z.1‖ₑ^(p.val+p.val*d/(n:ℝ)) := by
    filter_upwards [hVinner,ae_restrict_mem hQinnerMeas] with z hz hzMem
    have hv0 : 0≤v z := by linarith [hz.1]
    have hzInner : z ∈ PParabolic.euclideanBall rinner ×ˢ Ioo 0 (rinner^p.val) := by
      simpa [hQinnerdef] using hzMem
    have hphi1 : phi z=1 := hinner z hzInner
    have hpower := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_inner_power p alpha beta
      (1+p.val*delta/((n:ℝ)*alpha)) (v z) (phi z) hv0 hphi1
    rw [hkap4'] at hpower
    rw [hkap3'] at hpower
    have hf0 : 0≤f z.2 z.1 := by
      rw [hfFormula]
      exact mul_nonneg (Real.rpow_nonneg (by linarith [hz.1]) _)
        (Real.rpow_nonneg (hphi01 (z.1,z.2)).1 _)
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg hf0,
      ENNReal.ofReal_rpow_of_nonneg hf0 (by positivity)]
    simpa only [hfFormula] using congrArg ENNReal.ofReal hpower.symm
  have hleft : ENNReal.ofReal (coldMoment v rinner (rinner^p.val) qout) ≤
      ∫⁻ z in Q, ‖f z.2 z.1‖ₑ^(p.val+p.val*d/(n:ℝ)) := by
    rw [hMomentInnerENN]
    calc
      (∫⁻ z in Qinner, ENNReal.ofReal (v z^qout)) =
          ∫⁻ z in Qinner, ‖f z.2 z.1‖ₑ^(p.val+p.val*d/(n:ℝ)) :=
        lintegral_congr_ae hInnerpoint
      _ ≤ ∫⁻ z in Q, ‖f z.2 z.1‖ₑ^(p.val+p.val*d/(n:ℝ)) :=
        MeasureTheory.lintegral_mono_set hQinnerSub
  have hphiPowForF : AEStronglyMeasurable (fun z => phi z^(beta/p.val))
      (volume.restrict Q) :=
    hphiPowMeas (beta/p.val) (by dsimp [beta,delta,alpha]; positivity)
  have hfJointMeas : AEStronglyMeasurable
      (fun z : PParabolic.Space n × ℝ => f z.2 z.1) (volume.restrict Q) := by
    have hmul := hVcoefMeas.mul hphiPowForF
    apply hmul.congr (ae_of_all (volume.restrict Q) fun z => ?_)
    simpa [beta,delta,alpha] using (hfFormula z.2 z.1).symm
  have hfNormMeas : AEMeasurable
      (fun z : PParabolic.Space n × ℝ => ‖f z.2 z.1‖ₑ) (volume.restrict Q) := by
    have hnorm := ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      hfJointMeas.norm.aemeasurable
    exact hnorm.congr (ae_of_all (volume.restrict Q) fun z => by
      change ENNReal.ofReal ‖f z.2 z.1‖ = ‖f z.2 z.1‖ₑ
      rw [Real.norm_eq_abs, Real.enorm_eq_ofReal_abs])
  have hfPowMeas : AEMeasurable
      (fun z : PParabolic.Space n × ℝ => ‖f z.2 z.1‖ₑ^
        (p.val+p.val*d/(n:ℝ))) (volume.restrict Q) :=
    (ENNReal.continuous_rpow_const
      (y:=p.val+p.val*d/(n:ℝ))).measurable.comp_aemeasurable hfNormMeas
  have hfPowProductMeas : AEMeasurable
      (fun z : PParabolic.Space n × ℝ => ‖f z.2 z.1‖ₑ^
        (p.val+p.val*d/(n:ℝ)))
        ((volume.restrict D).prod (volume.restrict (Ioo 0 T))) := by
    simpa only [hmuProduct] using hfPowMeas
  have hFNestedEq :
      (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ^(p.val+p.val*d/(n:ℝ))
          ∂volume.restrict D ∂volume.restrict (Ioo 0 T)) =
        ∫⁻ z in Q, ‖f z.2 z.1‖ₑ^(p.val+p.val*d/(n:ℝ)) := by
    rw [hmuProduct,MeasureTheory.lintegral_prod_symm _ hfPowProductMeas]
  let Bgrad : ℝ := Kgrad*Lcut^p.val*hMoment/
    ((abs epsilon)^p.val*(1+epsilon))
  have hBgrad0 : 0≤Bgrad := by simpa [Bgrad] using hBgradSource0
  have htheta : 0<p.val/(n:ℝ) := div_pos p.pos hnReal
  have hMlowBound' : Mlow≤ENNReal.ofReal Bgrad := by simpa [Bgrad] using hMlowBound
  have hMlowPowBound : Mlow^(p.val/(n:ℝ)) ≤
      ENNReal.ofReal (Bgrad^(p.val/(n:ℝ))) := by
    calc
      _ ≤ (ENNReal.ofReal Bgrad)^(p.val/(n:ℝ)) :=
        ENNReal.rpow_le_rpow hMlowBound' (le_of_lt htheta)
      _ = ENNReal.ofReal (Bgrad^(p.val/(n:ℝ))) :=
        ENNReal.ofReal_rpow_of_nonneg hBgrad0 (le_of_lt htheta)
  have hgradMlow :
      (∫⁻ t, ∫⁻ x, ‖H (x,t)‖ₑ^p.val ∂volume.restrict D
        ∂volume.restrict (Ioo 0 T))*Mlow^(p.val/(n:ℝ)) ≤
        ENNReal.ofReal Bgrad*ENNReal.ofReal (Bgrad^(p.val/(n:ℝ))) := by
    calc
      _ ≤ ENNReal.ofReal Bgrad*Mlow^(p.val/(n:ℝ)) :=
        mul_le_mul_of_nonneg_right hGradBound bot_le
      _ ≤ _ := mul_le_mul_of_nonneg_left hMlowPowBound bot_le
  have hCgnPlus1 : 1≤Cgn+1 := by linarith
  have hgamma1 : 1≤gamma := by dsimp [gamma]; linarith [htheta.le]
  have hCgnPow : Cgn≤(Cgn+1)^gamma := by
    calc
      Cgn≤Cgn+1 := by linarith
      _ = (Cgn+1)^1 := (Real.rpow_one (Cgn+1)).symm
      _≤(Cgn+1)^gamma := Real.rpow_le_rpow_of_exponent_le hCgnPlus1 hgamma1
  have hgammaPos : 0<gamma := by linarith [hgamma1]
  have hBgradPow : Bgrad*Bgrad^(p.val/(n:ℝ)) = Bgrad^gamma := by
    by_cases hBzero : Bgrad=0
    · simp [hBzero,Real.zero_rpow,ne_of_gt htheta,ne_of_gt hgammaPos]
    · have hBpos : 0<Bgrad := lt_of_le_of_ne hBgrad0 (Ne.symm hBzero)
      calc
        Bgrad*Bgrad^(p.val/(n:ℝ)) = Bgrad^(1+p.val/(n:ℝ)) := by
          conv_lhs =>
            arg 1
            rw [← Real.rpow_one Bgrad]
          exact (Real.rpow_add hBpos 1 _).symm
        _ = Bgrad^gamma := by rfl
  have hCoeffReal : Cgn*Bgrad*Bgrad^(p.val/(n:ℝ)) ≤
      ((Cgn+1)*Bgrad)^gamma := by
    calc
      _ = Cgn*(Bgrad*Bgrad^(p.val/(n:ℝ))) := by ring
      _ ≤ (Cgn+1)^gamma*(Bgrad*Bgrad^(p.val/(n:ℝ))) :=
        mul_le_mul_of_nonneg_right hCgnPow
          (mul_nonneg hBgrad0 (Real.rpow_nonneg hBgrad0 _))
      _ = (Cgn+1)^gamma*Bgrad^gamma := by rw [hBgradPow]
      _ = ((Cgn+1)*Bgrad)^gamma := by
        rw [Real.mul_rpow (by linarith : 0≤Cgn+1) hBgrad0]
  have hCoeffENN : ENNReal.ofReal Cgn*ENNReal.ofReal Bgrad*
      ENNReal.ofReal (Bgrad^(p.val/(n:ℝ))) ≤
        ENNReal.ofReal (((Cgn+1)*Bgrad)^gamma) := by
    calc
      _ = ENNReal.ofReal (Cgn*(Bgrad*Bgrad^(p.val/(n:ℝ)))) := by
        calc
          _ = ENNReal.ofReal Cgn*(ENNReal.ofReal Bgrad*
                ENNReal.ofReal (Bgrad^(p.val/(n:ℝ)))) := by ac_rfl
          _ = ENNReal.ofReal Cgn*ENNReal.ofReal
                (Bgrad*Bgrad^(p.val/(n:ℝ))) := by
            rw [← ENNReal.ofReal_mul hBgrad0]
          _ = _ := by rw [← ENNReal.ofReal_mul hCgn0]
      _ = ENNReal.ofReal (Cgn*Bgrad*Bgrad^(p.val/(n:ℝ))) := by
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal hCoeffReal
  let sourceBase : ℝ := C*(2:ℝ)^((j:ℝ)*p.val)/
      ((abs epsilon)^p.val*(1+epsilon)*(2-rho)^p.val)*
        coldMoment v R T (p.val-1+epsilon)
  have hbaseEq : sourceBase=(Cgn+1)*Bgrad := by
    dsimp [sourceBase,Bgrad]
    rw [hCeq,hLcutpow,hMomentEq]
    have hepow : 0 < (abs epsilon)^p.val :=
      Real.rpow_pos_of_pos (abs_pos.mpr (ne_of_lt he1)) _
    have hgapPow : 0 < (2-rho)^p.val :=
      Real.rpow_pos_of_pos (by linarith) _
    field_simp [hepow.ne',hdelta.ne',hgapPow.ne']
  have hleftGN :
      ENNReal.ofReal (coldMoment v rinner (rinner^p.val) qout) ≤
        ENNReal.ofReal (((Cgn+1)*Bgrad)^gamma) := by
    calc
      _ ≤ ∫⁻ z in Q, ‖f z.2 z.1‖ₑ^(p.val+p.val*d/(n:ℝ)) := hleft
      _ = ∫⁻ t, ∫⁻ x, ‖f t x‖ₑ^(p.val+p.val*d/(n:ℝ))
            ∂volume.restrict D ∂volume.restrict (Ioo 0 T) := hFNestedEq.symm
      _ ≤ ENNReal.ofReal Cgn*
            (∫⁻ t, ∫⁻ x, ‖H (x,t)‖ₑ^p.val ∂volume.restrict D
              ∂volume.restrict (Ioo 0 T))*Mlow^(p.val/(n:ℝ)) := by
        simpa [d,alpha] using hGN
      _ ≤ ENNReal.ofReal (((Cgn+1)*Bgrad)^gamma) := by
        calc
          _ = ENNReal.ofReal Cgn *
                ((∫⁻ t, ∫⁻ x, ‖H (x,t)‖ₑ^p.val ∂volume.restrict D
                  ∂volume.restrict (Ioo 0 T))*Mlow^(p.val/(n:ℝ))) := by ac_rfl
          _ ≤ ENNReal.ofReal Cgn*(ENNReal.ofReal Bgrad*
                ENNReal.ofReal (Bgrad^(p.val/(n:ℝ)))) :=
              mul_le_mul_of_nonneg_left hgradMlow (by positivity)
          _ = ENNReal.ofReal Cgn*ENNReal.ofReal Bgrad*
                ENNReal.ofReal (Bgrad^(p.val/(n:ℝ))) := by ac_rfl
          _ ≤ _ := hCoeffENN
  have hsourceBase0 : 0≤sourceBase := by rw [hbaseEq]; positivity
  have hfinalENNsource :
      ENNReal.ofReal (coldMoment v rinner (rinner^p.val) qout) ≤
        ENNReal.ofReal (sourceBase^gamma) := by rw [hbaseEq]; exact hleftGN
  have hrealFinal :
      coldMoment v rinner (rinner^p.val) qout ≤ sourceBase^gamma :=
    (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hsourceBase0 _)).mp hfinalENNsource
  simpa only [qout,gamma,sourceBase,hRdef,hrinnerdef,hTdef] using hrealFinal

private theorem proveHCStep3_refined_cutoff_constant
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ Ccut : ℝ, 0 < Ccut ∧ ∀ rho : ℝ, 1 < rho → rho < 2 →
      ∀ M j : ℕ, j ≤ M →
      let R := coldRadius rho M j
      let r := coldRadius rho M (j+1)
      let L := (2 : ℝ)^(j : ℝ)/(2-rho)
      ∃ phi : PParabolic.Space n × ℝ → ℝ,
        ContDiff ℝ 1 phi ∧ (∃ K : ℝ≥0, LipschitzWith K phi) ∧
        (∀ z, 0 ≤ phi z ∧ phi z ≤ 1) ∧
        (∀ z ∈ PParabolic.euclideanBall r ×ˢ Ioo 0 (r^p.val), phi z = 1) ∧
        (∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ PParabolic.euclideanBall R ∧
          ∀ t ∈ Icc 0 (R^p.val), tsupport (fun x => phi (x,t)) ⊆ K) ∧
        (∀ x, phi (x,R^p.val) = 0) ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo 0 (R^p.val)),
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ ≤ Ccut*L ∧
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val ≤
            Ccut*L^p.val*(1-phi z)^(p.val-1) ∧
          max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z) 0 ≤ Ccut*L^p.val ∧
          max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z) 0 ≤ Ccut*L^p.val) :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_reverse_holder_refined_cutoffs n hn p hp

private theorem proveHCStep3_negative_energy_constant
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpembed : 2*(n : ℝ)/((n : ℝ)+2) < p.val) :
    ∃ Cneg : ℝ, 0 < Cneg ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D →
      ∀ a b : ℝ, a < b → ∀ (v : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a b) v G →
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpembed D a b v G →
      coldLocalL2Path D a b v →
      (∃ L : ℝ, ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo a b), 1 ≤ v z ∧ v z ≤ L) →
      ∀ epsilon : ℝ, -1 < epsilon → epsilon < 0 →
      ∀ phi : PParabolic.Space n × ℝ → ℝ,
      (∃ K : ℝ≥0, LipschitzWith K phi) →
      (∀ z ∈ D ×ˢ Icc a b, 0 ≤ phi z ∧ phi z ≤ 1) →
      (∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
        ∀ t ∈ Icc a b, tsupport (fun x => phi (x,t)) ⊆ K) →
      (∀ x ∈ D, phi (x,b) = 0) →
      ENNReal.ofReal (abs epsilon) *
          (∫⁻ z in D ×ˢ Ioo a b,
            ENNReal.ofReal (v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val)) +
        essSup (fun t => ∫⁻ x in D,
          ENNReal.ofReal (v (x,t)^(1+epsilon)*phi (x,t)^p.val))
            (volume.restrict (Ioo a b)) ≤
      ENNReal.ofReal (Cneg/(abs epsilon)^(p.val-1)) *
        (∫⁻ z in D ×ˢ Ioo a b,
          ENNReal.ofReal (v z^(p.val-1+epsilon)*
            ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val)) +
      ENNReal.ofReal (Cneg/(abs epsilon*(1+epsilon))) *
        (∫⁻ z in D ×ˢ Ioo a b,
          ENNReal.ofReal (v z^(1+epsilon)*
            max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z) 0)) :=
  PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_negative_energy_constant n hn p hp hpembed

private theorem proveHCStep3_parabolic_gn_application {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) {D : Set (PParabolic.Space n)}
    (hDopen : IsOpen D) (hDbounded : Bornology.IsBounded D)
    (r : ℝ) (hr1 : 1 < r) (hrP : r < p.val) (hrN : r < (n:ℝ))
    (hrT : r < p.val*(n:ℝ)/(p.val+(n:ℝ)))
    (d : ℝ) (hd : 0 < d) (hd2 : d ≤ 2)
    (B0 : ℝ) (hB00 : 0 ≤ B0) (nu : Measure ℝ)
    (f : ℝ → PParabolic.Space n → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hslices : ∀ᵐ t ∂nu, ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      f t =ᵐ[volume.restrict D] u.toW1pFunction.toFun ∧
      (fun x => H (x,t)) =ᵐ[volume.restrict D]
        (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)))
    (hbound : ∀ᵐ t ∂nu, ∀ᵐ x ∂volume.restrict D,
      0 ≤ f t x ∧ f t x ≤ B0)
    (hM : essSup (fun t => ∫⁻ x, ‖f t x‖ₑ^d ∂volume.restrict D) nu ≠ ⊤) :
    let Cbase : ℝ≥0∞ :=
      ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
        (n:ℝ≥0∞) * ENNReal.ofReal ((p.val+2*p.val/(n:ℝ)) /
          (r*(n:ℝ)/((n:ℝ)-r))) + 1)^p.val
    let Cgn : ℝ := Cbase.toReal
    let Mlow : ℝ≥0∞ := essSup (fun t =>
      ∫⁻ x, ‖f t x‖ₑ^d ∂volume.restrict D) nu
    (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ^(p.val+p.val*d/(n:ℝ))
        ∂volume.restrict D ∂nu) ≤
      ENNReal.ofReal Cgn *
        (∫⁻ t, ∫⁻ x, ‖H (x,t)‖ₑ^p.val
          ∂volume.restrict D ∂nu) * Mlow^(p.val/(n:ℝ)) := by
  let Cbase : ℝ≥0∞ :=
    ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
      (n:ℝ≥0∞) * ENNReal.ofReal ((p.val+2*p.val/(n:ℝ)) /
        (r*(n:ℝ)/((n:ℝ)-r))) + 1)^p.val
  let Cgn : ℝ := Cbase.toReal
  let Mlow : ℝ≥0∞ := essSup (fun t =>
    ∫⁻ x, ‖f t x‖ₑ^d ∂volume.restrict D) nu
  have hGNraw := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_parabolic_gn_zeroTrace_real hn p hp hDopen hDbounded r
    hr1 hrP hrN hrT d hd hd2 B0 hB00 nu f (fun t x => H (x,t)) hslices hbound hM
  simpa [Cgn,Cbase,Mlow] using hGNraw.2

private theorem proveHCStep3_gradient_point_bound {n : ℕ} (p : PParabolic.Exponent)
    (hp : 2 < p.val) (epsilon alpha beta b acoef bcoef Ccut Lcut : ℝ)
    (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (phi : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (Ucoef Vcoef : PParabolic.Space n × ℝ → ℝ) (muQ : Measure (PParabolic.Space n × ℝ))
    (hbetaP : p.val ≤ beta) (hcoefA01 : 0 ≤ acoef ∧ acoef ≤ 1)
    (hphi01 : ∀ z, 0 ≤ phi z ∧ phi z ≤ 1)
    (hrangeAE : ∀ᵐ z ∂muQ, 1 ≤ v z)
    (hU0AE : ∀ᵐ z ∂muQ, 0 ≤ Ucoef z)
    (hV0AE : ∀ᵐ z ∂muQ, 0 ≤ Vcoef z)
    (hHdef : ∀ z, H z = (Ucoef z) • G z + (Vcoef z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)
    (hUformulaAE : ∀ᵐ z ∂muQ,
      Ucoef z^p.val = acoef^p.val*v z^(epsilon-1)*phi z^beta)
    (hVformulaAE : ∀ᵐ z ∂muQ,
      Vcoef z^p.val = b^p.val*v z^alpha*phi z^(beta-p.val))
    (hdefectAE : ∀ᵐ z ∂muQ,
      b^p.val*(phi z)^(p.val*(b-1))*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val ≤
        Ccut*b*Lcut^p.val)
    (hbEq : b = beta/p.val) (hbcoefEq : bcoef = b) :
    ∀ᵐ z ∂muQ, ‖H z‖^p.val ≤ (2:ℝ)^p.val *
      (v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val +
        Ccut*bcoef*Lcut^p.val*v z^alpha) := by
    filter_upwards [hrangeAE,hU0AE,hV0AE,hUformulaAE,hVformulaAE,hdefectAE] with z hz hU0 hV0 hUformula hVformula hdefect
    have hv0 : 0 < v z := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hz
    have hphi := hphi01 z
    have hHeq := hHdef z
    have hnorm : ‖H z‖ ≤ Ucoef z*‖G z‖ + Vcoef z*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ := by
      calc
        _ = ‖(Ucoef z) • G z + (Vcoef z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ := congrArg norm hHeq
        _ ≤ ‖(Ucoef z) • G z‖ + ‖(Vcoef z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ := norm_add_le _ _
        _ = _ := by
          simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hU0,abs_of_nonneg hV0]
    have hsum := cold_rpow_add_le_two_rpow_mul_add
      (mul_nonneg hU0 (norm_nonneg (G z)))
      (mul_nonneg hV0 (norm_nonneg (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z))) p.pos.le
    have hnormpow := Real.rpow_le_rpow (norm_nonneg (H z)) hnorm p.pos.le
    have hsplitU : (Ucoef z*‖G z‖)^p.val = Ucoef z^p.val*‖G z‖^p.val :=
      Real.mul_rpow hU0 (norm_nonneg (G z))
    have hsplitV : (Vcoef z*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖)^p.val =
        Vcoef z^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val :=
      Real.mul_rpow hV0 (norm_nonneg (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z))
    have hphiBeta : phi z^beta ≤ phi z^p.val := by
      by_cases hzero : phi z = 0
      · rw [hzero,Real.zero_rpow (ne_of_gt (by linarith [hbetaP] : 0 < beta)),
          Real.zero_rpow p.pos.ne']
      · have hpos : 0 < phi z := lt_of_le_of_ne hphi.1 (Ne.symm hzero)
        rw [Real.rpow_def_of_pos hpos,Real.rpow_def_of_pos hpos]
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonpos_left hbetaP (Real.log_nonpos hpos.le hphi.2)
    have hAcoefPow : acoef^p.val ≤ 1 :=
      Real.rpow_le_one hcoefA01.1 hcoefA01.2 p.pos.le
    have hfirst : Ucoef z^p.val*‖G z‖^p.val ≤
        v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val := by
      rw [hUformula]
      have hconst : 0 ≤ acoef^p.val := Real.rpow_nonneg hcoefA01.1 _
      have hvpow : 0 ≤ v z^(epsilon-1) := Real.rpow_nonneg (le_of_lt hv0) _
      have hGpow : 0 ≤ ‖G z‖^p.val := Real.rpow_nonneg (norm_nonneg _) _
      calc
        _ = acoef^p.val*(v z^(epsilon-1))*(phi z^beta)*‖G z‖^p.val := by ring
        _ ≤ 1*(v z^(epsilon-1))*(phi z^beta)*‖G z‖^p.val := by
          have hvp : 0 ≤ v z^(epsilon-1) := Real.rpow_nonneg (le_of_lt hv0) _
          have hphip : 0 ≤ phi z^beta := Real.rpow_nonneg hphi.1 _
          have hgp : 0 ≤ ‖G z‖^p.val := Real.rpow_nonneg (norm_nonneg _) _
          have hrest : 0 ≤ (v z^(epsilon-1))*(phi z^beta)*‖G z‖^p.val :=
            mul_nonneg (mul_nonneg hvp hphip) hgp
          calc
            _ = acoef^p.val*((v z^(epsilon-1))*(phi z^beta)*‖G z‖^p.val) := by ring
            _ ≤ 1*((v z^(epsilon-1))*(phi z^beta)*‖G z‖^p.val) :=
              mul_le_mul_of_nonneg_right hAcoefPow hrest
            _ = _ := by ring
        _ ≤ 1*(v z^(epsilon-1))*(phi z^p.val)*‖G z‖^p.val := by
          have hvp : 0 ≤ v z^(epsilon-1) := Real.rpow_nonneg (le_of_lt hv0) _
          have hgp : 0 ≤ ‖G z‖^p.val := Real.rpow_nonneg (norm_nonneg _) _
          have hrest : 0 ≤ v z^(epsilon-1)*‖G z‖^p.val := mul_nonneg hvp hgp
          calc
            _ = (v z^(epsilon-1)*‖G z‖^p.val)*(phi z^beta) := by ring
            _ ≤ (v z^(epsilon-1)*‖G z‖^p.val)*(phi z^p.val) :=
              mul_le_mul_of_nonneg_left hphiBeta hrest
            _ = _ := by ring
        _ = _ := by ring
    have hbetaRel : beta-p.val = p.val*(b-1) := by
      calc
        beta-p.val = (beta/p.val)*p.val-p.val := by rw [div_mul_cancel₀ beta p.pos.ne']
        _ = p.val*(beta/p.val-1) := by ring
        _ = p.val*(b-1) := by rw [← hbEq]
    have hsecond : Vcoef z^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val ≤
        Ccut*bcoef*Lcut^p.val*v z^alpha := by
      rw [hVformula,hbetaRel]
      have hvpow : 0 ≤ v z^alpha := Real.rpow_nonneg (le_of_lt hv0) _
      calc
        _ = v z^alpha*(b^p.val*(phi z)^(p.val*(b-1))*
              ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val) := by ring
        _ ≤ v z^alpha*(Ccut*b*Lcut^p.val) :=
          mul_le_mul_of_nonneg_left hdefect hvpow
        _ = _ := by rw [hbcoefEq]; ring
    calc
      _ ≤ (Ucoef z*‖G z‖ + Vcoef z*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖)^p.val := hnormpow
      _ ≤ (2:ℝ)^p.val*((Ucoef z*‖G z‖)^p.val+
            (Vcoef z*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖)^p.val) := hsum
      _ = (2:ℝ)^p.val*(Ucoef z^p.val*‖G z‖^p.val+
            Vcoef z^p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val) := by rw [hsplitU,hsplitV]
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond)
          (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _)

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_reverse_holder_step_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ rho : ℝ, 1 < rho → rho < 2 →
      ∀ (M j : ℕ), j ≤ M → ∀ epsilon : ℝ, -1 < epsilon → epsilon < 0 →
      ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p
        (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2 : ℝ)^p.val)) v G →
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
        (PParabolic.euclideanBall (n := n) 2) 0 ((2 : ℝ)^p.val) v G →
      coldLocalL2Path (PParabolic.euclideanBall (n := n) 2) 0 ((2 : ℝ)^p.val) v →
      (∃ L : ℝ, ∀ᵐ z ∂volume.restrict
        (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2 : ℝ)^p.val)), 1 ≤ v z ∧ v z ≤ L) →
      let gamma := 1+p.val/n
      (coldMoment v (coldRadius rho M (j+1)) ((coldRadius rho M (j+1))^p.val)
          (p.val-1+p.val/n+gamma*epsilon)) ≤
        (C*(2 : ℝ)^((j : ℝ)*p.val)/
          ((abs epsilon)^p.val*(1+epsilon)*(2-rho)^p.val)*
          coldMoment v (coldRadius rho M j) ((coldRadius rho M j)^p.val)
            (p.val-1+epsilon))^gamma := by
  obtain ⟨Ccut,hCcut,hcut⟩ :=
    Wiener.LocalEnergy.Degenerate.proveHCStep3_refined_cutoff_constant n hn p hp
  obtain ⟨Cneg,hCneg,hneg⟩ :=
    Wiener.LocalEnergy.Degenerate.proveHCStep3_negative_energy_constant n hn p hp
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
  obtain ⟨r,hr1,hrP,hrN,hrT⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_gn_subcritical_exponent n hn p hp
  let Cbase : ℝ≥0∞ :=
    ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
      (n:ℝ≥0∞) * ENNReal.ofReal ((p.val+2*p.val/(n:ℝ)) /
        (r*(n:ℝ)/((n:ℝ)-r))) + 1)^p.val
  let Cgn : ℝ := Cbase.toReal
  let Kgrad : ℝ := (2:ℝ)^p.val * (Ccut*(2*Cneg+p.val)+1)
  let C : ℝ := (Cgn+1)*Kgrad
  have hCgn0 : 0≤Cgn := by dsimp [Cgn]; positivity
  have hC : 0 < C := by
    dsimp [C,Kgrad,Cgn,Cbase]
    positivity
  refine ⟨C,hC,?_⟩
  intro rho hrho hrho2 M j hj epsilon he0 he1 v G hraw hpaths hL2 hrange
  let R : ℝ := coldRadius rho M j
  let rinner : ℝ := coldRadius rho M (j+1)
  let T : ℝ := R^p.val
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) R
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo 0 T
  have hRbounds := Wiener.LocalEnergy.Degenerate.proveHCStep1_coldRadius_bounds rho M j hrho hrho2 hj
  have hRpos : 0 < R := lt_of_lt_of_le (lt_trans (by norm_num : (0:ℝ)<1) hrho) hRbounds.1
  have hDopen : IsOpen D := by dsimp [D]; exact PParabolic.Analysis.isOpen_euclideanBall R
  have hDbounded : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall R
  have hTpos : 0 < T := Real.rpow_pos_of_pos hRpos p.val
  have hTle : T ≤ (2:ℝ)^p.val := by
    dsimp [T,R]
    exact Real.rpow_le_rpow (le_of_lt hRpos) hRbounds.2 p.pos.le
  have hQopen : IsOpen Q := hDopen.prod isOpen_Ioo
  have hQsub : Q ⊆ PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 ((2:ℝ)^p.val) := by
    intro z hz
    rcases hz with ⟨hx,ht0,htT⟩
    refine ⟨?_, ht0, ?_⟩
    · change PParabolic.spatialLength z.1 < 2
      exact (show PParabolic.spatialLength z.1 < R from hx).trans_le hRbounds.2
    · exact htT.trans_le hTle
  have hrawR : PParabolic.IsWeakSupersolutionWith p Q v G :=
    hraw.restrict_open hQsub hQopen
  have hpathsR : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) D 0 T v G := by
    exact Wiener.LocalEnergy.Degenerate.proveHCStep1_sourcePaths_restrict hn p
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (show 0 ≤ R by positivity)
      hRbounds.2 hpaths
  have hballSub : D ⊆ PParabolic.euclideanBall (n := n) 2 := by
    intro x hx
    change PParabolic.spatialLength x < 2
    exact (show PParabolic.spatialLength x < R from hx).trans_le hRbounds.2
  have hL2R : coldLocalL2Path D 0 T v :=
    Wiener.LocalEnergy.Degenerate.proveHCStep1_l2Path_restrict hballSub hTle hL2
  obtain ⟨L,hL⟩ := hrange
  have hrangeR : ∀ᵐ z ∂volume.restrict Q, 1 ≤ v z ∧ v z ≤ L :=
    ae_mono (Measure.restrict_mono hQsub le_rfl) hL
  have hrangeRExists : ∃ L : ℝ, ∀ᵐ z ∂volume.restrict Q, 1 ≤ v z ∧ v z ≤ L :=
    ⟨L,hrangeR⟩
  have hrawRange : ∀ᵐ z ∂volume.restrict Q, 1 ≤ v z ∧ v z ≤ L := hrangeR
  obtain ⟨phi,hphiC1,hphiLip,hphi01,hinner,hSupport,htop,hdcut⟩ :=
    hcut rho hrho hrho2 M j hj
  have hphi01R : ∀ z ∈ D ×ˢ Icc 0 T, 0 ≤ phi z ∧ phi z ≤ 1 := by
    intro z _
    exact hphi01 z
  have htopR : ∀ x ∈ D, phi (x,T) = 0 := by
    intro x _
    exact htop x
  have hsupportR : ∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ D ∧
      ∀ t ∈ Icc 0 T, tsupport (fun x => phi (x,t)) ⊆ K := hSupport
  have hNE := hneg D hDopen 0 T hTpos v G hrawR hpathsR hL2R hrangeRExists
      epsilon he0 he1 phi hphiLip hphi01R hsupportR htopR
  have hrawLocal := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_raw_supersolution_local_energy p hrawR
  obtain ⟨Ctest,hCtest,htest⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_negative_test_constant n hn p hp
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
  rcases htest D hDopen 0 T hTpos v G hrawR hpathsR hL2R hrangeRExists
      epsilon he0 he1 phi hphiLip hphi01R hsupportR htopR with
    ⟨hAi,hBi,hMi,hPi,hSliceI,hPair,hWindows,hFbottom,hFtop,hMPrefix,hAPrefix,hRetained⟩
  let delta : ℝ := 1+epsilon
  let alpha : ℝ := p.val-1+epsilon
  let beta : ℝ := p.val*alpha/delta
  let aa : ℝ := alpha/p.val
  let b : ℝ := beta/p.val
  let d : ℝ := p.val*delta/alpha
  let gamma : ℝ := 1+p.val/(n:ℝ)
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  have hdelta1 : delta ≤ 1 := by dsimp [delta]; linarith
  have he : 0 < |epsilon| := abs_pos.mpr (ne_of_lt he1)
  have he1le : |epsilon| ≤ 1 := by rw [abs_of_neg he1]; linarith
  have hparams := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_power_parameters n hn p hp epsilon he0 he1
  rcases hparams with ⟨halpha,hb,hd,hd2,hlow,hinnerPow,hkap1,hkap2,hkap3,hkap4⟩
  have hbSource := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_reverse_holder_source_b_bound p.val epsilon hp he0 he1
  have hbeq : b = alpha/delta := by
    dsimp [b,beta,alpha,delta]
    field_simp [p.pos.ne',ne_of_gt hdelta]
  have hbsource : b ≤ (p.val-1)/delta := by
    rw [hbeq]
    exact (div_le_div_of_nonneg_right (by linarith [he1] : alpha ≤ p.val-1) hdelta.le)
  have hbetaDiv : alpha/delta = beta/p.val := by
    dsimp [beta]
    field_simp [p.pos.ne',ne_of_gt hdelta]
  let muQ : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  have hQbounded : Bornology.IsBounded Q :=
    hDbounded.prod (Metric.isBounded_Ioo 0 T)
  let : IsFiniteMeasure muQ := isFiniteMeasure_restrict.mpr hQbounded.measure_lt_top.ne
  have hvmeas : AEStronglyMeasurable v muQ := by
    simpa only [muQ] using hrawR.1.1
  have hvbound : ∀ᵐ z ∂muQ, 0 ≤ v z ∧ v z ≤ max L 1 := by
    filter_upwards [hrangeR] with z hz
    exact ⟨by linarith, le_trans hz.2 (le_max_left L 1)⟩
  have hMomInt : Integrable (fun z => v z^alpha) muQ :=
    Wiener.LocalEnergy.Degenerate.proveHCStep1_integrable_rpow_bounded hvmeas hvbound halpha
  have hMom0 : ∀ᵐ z ∂muQ, 0 ≤ (v z)^alpha := by
    filter_upwards [hrangeR] with z hz
    exact Real.rpow_nonneg (by linarith : 0 ≤ v z) alpha
  let hMoment : ℝ := ∫ z in Q, (v z)^alpha
  have hMoment0 : 0 ≤ hMoment := integral_nonneg_of_ae hMom0
  have hMomentL : ENNReal.ofReal hMoment = ∫⁻ z in Q, ENNReal.ofReal ((v z)^alpha) :=
    by simpa [hMoment,muQ] using ofReal_integral_eq_lintegral_ofReal hMomInt hMom0
  change Integrable (fun z => v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val) muQ at hAi
  change Integrable (fun z => v z^(alpha)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val) muQ at hBi
  have hA0 : ∀ᵐ z ∂muQ, 0 ≤ v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val := by
    filter_upwards [hrangeR] with z hz
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ v z) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (hphi01 z).1 _)
  have hB0 : ∀ᵐ z ∂muQ, 0 ≤ v z^alpha*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val := by
    filter_upwards [hrangeR] with z hz
    exact mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ v z) _)
      (Real.rpow_nonneg (norm_nonneg _) _)
  have hP0 : ∀ᵐ z ∂muQ, 0 ≤ v z^(1+epsilon)*max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z) 0 := by
    filter_upwards [hrangeR] with z hz
    exact mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ v z) _) (le_max_right _ _)
  let Lcut : ℝ := (2:ℝ)^(j:ℝ)/(2-rho)
  have hLcutpos : 0 < Lcut := by
    dsimp [Lcut]
    exact div_pos (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) (by linarith)
  have hLcutpow : Lcut^p.val = (2:ℝ)^((j:ℝ)*p.val)/(2-rho)^p.val := by
    dsimp only [Lcut]
    rw [Real.div_rpow (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _) (by linarith : 0≤2-rho)]
    rw [Real.rpow_mul (by norm_num : 0≤(2:ℝ))]
  have hcutAE : ∀ᵐ z ∂muQ,
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val ≤
        Ccut*Lcut^p.val*(1-phi z)^(p.val-1) ∧
      max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z) 0 ≤ Ccut*Lcut^p.val := by
    filter_upwards [hdcut] with z hz
    refine ⟨?_, ?_⟩
    · simpa [Lcut] using hz.2.1
    · simpa [Lcut] using hz.2.2.2
  have halphaDelta : delta ≤ alpha := by dsimp [delta,alpha]; linarith [hp]
  have hBupper : ∀ᵐ z ∂muQ,
      v z^alpha*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val ≤ Ccut*Lcut^p.val*v z^alpha := by
    filter_upwards [hrangeR,hcutAE] with z hz hc
    have hphi := hphi01 z
    have hdef : (1-phi z)^(p.val-1) ≤ 1 :=
      Real.rpow_le_one (by linarith [hphi.2]) (by linarith [hphi.1]) (by linarith [hp])
    have hv : 0 ≤ v z^alpha := Real.rpow_nonneg (by linarith [hz.1]) _
    have hcoef : 0 ≤ Ccut*Lcut^p.val := mul_nonneg hCcut.le (Real.rpow_nonneg hLcutpos.le _)
    have hscaled : Ccut*Lcut^p.val*(1-phi z)^(p.val-1) ≤ Ccut*Lcut^p.val := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hdef hcoef
    calc
      _ ≤ v z^alpha*(Ccut*Lcut^p.val*(1-phi z)^(p.val-1)) :=
        mul_le_mul_of_nonneg_left hc.1 hv
      _ ≤ v z^alpha*(Ccut*Lcut^p.val) :=
        mul_le_mul_of_nonneg_left hscaled hv
      _ = Ccut*Lcut^p.val*v z^alpha := by ring
  have hPupper : ∀ᵐ z ∂muQ,
      v z^delta*max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z) 0 ≤
        Ccut*Lcut^p.val*v z^alpha := by
    filter_upwards [hrangeR,hcutAE] with z hz hc
    have hv0 : 0 ≤ v z := by linarith [hz.1]
    have hvpow : v z^delta ≤ v z^alpha :=
      Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num : (1:ℝ)≤1) hz.1) halphaDelta
    have hdpow : 0 ≤ v z^delta := Real.rpow_nonneg hv0 _
    have hcoef : 0 ≤ Ccut*Lcut^p.val := mul_nonneg hCcut.le (Real.rpow_nonneg hLcutpos.le _)
    calc
      _ ≤ v z^alpha*(Ccut*Lcut^p.val) :=
        mul_le_mul hvpow hc.2 (le_max_right _ _) (Real.rpow_nonneg hv0 alpha)
      _ = Ccut*Lcut^p.val*v z^alpha := by ring
  have hBint : (∫⁻ z in Q, ENNReal.ofReal (v z^alpha*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val)) ≤
      ENNReal.ofReal (Ccut*Lcut^p.val*hMoment) := by
    calc
      _ ≤ ∫⁻ z in Q, ENNReal.ofReal (Ccut*Lcut^p.val)*ENNReal.ofReal (v z^alpha) := by
        apply lintegral_mono_ae
        filter_upwards [hBupper] with z hz
        calc
          _ ≤ ENNReal.ofReal (Ccut*Lcut^p.val*v z^alpha) := ENNReal.ofReal_le_ofReal hz
          _ = ENNReal.ofReal (Ccut*Lcut^p.val)*ENNReal.ofReal (v z^alpha) := by
            rw [← ENNReal.ofReal_mul (by positivity : 0≤Ccut*Lcut^p.val)]
      _ = ENNReal.ofReal (Ccut*Lcut^p.val)*
          (∫⁻ z in Q, ENNReal.ofReal (v z^alpha)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (Ccut*Lcut^p.val*hMoment) := by
        rw [← hMomentL, ← ENNReal.ofReal_mul (by positivity : 0≤Ccut*Lcut^p.val)]
  have hPint : (∫⁻ z in Q, ENNReal.ofReal (v z^delta*max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z) 0)) ≤
      ENNReal.ofReal (Ccut*Lcut^p.val*hMoment) := by
    calc
      _ ≤ ∫⁻ z in Q, ENNReal.ofReal (Ccut*Lcut^p.val)*ENNReal.ofReal (v z^alpha) := by
        apply lintegral_mono_ae
        filter_upwards [hPupper] with z hz
        calc
          _ ≤ ENNReal.ofReal (Ccut*Lcut^p.val*v z^alpha) := ENNReal.ofReal_le_ofReal hz
          _ = ENNReal.ofReal (Ccut*Lcut^p.val)*ENNReal.ofReal (v z^alpha) := by
            rw [← ENNReal.ofReal_mul (by positivity : 0≤Ccut*Lcut^p.val)]
      _ = ENNReal.ofReal (Ccut*Lcut^p.val)*
          (∫⁻ z in Q, ENNReal.ofReal (v z^alpha)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = ENNReal.ofReal (Ccut*Lcut^p.val*hMoment) := by
        rw [← hMomentL, ← ENNReal.ofReal_mul (by positivity : 0≤Ccut*Lcut^p.val)]

  let e : ℝ := |epsilon|
  have hEden1 : 0 < e^(p.val-1) := Real.rpow_pos_of_pos he _
  have hEden2 : 0 < e^p.val*delta := mul_pos (Real.rpow_pos_of_pos he _) hdelta
  have hEpowSplit : e^p.val = e^(p.val-1)*e := by
    calc
      e^p.val = e^((p.val-1)+1) := by congr 1; ring
      _ = e^(p.val-1)*e^1 := Real.rpow_add he (p.val-1) 1
      _ = e^(p.val-1)*e := by rw [Real.rpow_one]
  have hEpowSplit2 : e^p.val = e^(2:ℝ)*e^(p.val-2) := by
    calc
      e^p.val = e^(2+(p.val-2)) := by congr 1; ring
      _ = e^(2:ℝ)*e^(p.val-2) := Real.rpow_add he 2 (p.val-2)
  have hEpow2le : e^p.val ≤ e^(2:ℝ) := by
    rw [hEpowSplit2]
    have hsmall : e^(p.val-2) ≤ 1 := Real.rpow_le_one (le_of_lt he) he1le (by linarith [hp])
    calc
      e^(2:ℝ)*e^(p.val-2) ≤ e^(2:ℝ)*1 := mul_le_mul_of_nonneg_left hsmall (Real.rpow_nonneg he.le (2:ℝ))
      _ = e^(2:ℝ) := by ring
  have hEpowPminus : e^(p.val-1) = e^(p.val-2)*e := by
    calc
      e^(p.val-1) = e^((p.val-2)+1) := by congr 1; ring
      _ = e^(p.val-2)*e^1 := Real.rpow_add he (p.val-2) 1
      _ = e^(p.val-2)*e := by rw [Real.rpow_one]
  have hEminusLe : e^(p.val-1) ≤ e := by
    rw [hEpowPminus]
    have hsmall : e^(p.val-2) ≤ 1 := Real.rpow_le_one (le_of_lt he) he1le (by linarith [hp])
    calc
      e^(p.val-2)*e ≤ 1*e := mul_le_mul_of_nonneg_right hsmall he.le
      _ = e := by ring
  have hEdenRHS : 0 < e^(p.val-1)*delta := mul_pos hEden1 hdelta
  have hEdelta : e^(p.val-1)*delta ≤ e^(p.val-1) := by
    calc
      e^(p.val-1)*delta ≤ e^(p.val-1)*1 := mul_le_mul_of_nonneg_left hdelta1 (Real.rpow_nonneg he.le _)
      _ = e^(p.val-1) := by ring
  have hEdelta2 : e^(p.val-1)*delta ≤ e*delta :=
    mul_le_mul_of_nonneg_right hEminusLe hdelta.le
  have hrecip1 : 1/e^(p.val-1) ≤ 1/(e^(p.val-1)*delta) :=
    one_div_le_one_div_of_le hEdenRHS hEdelta
  have hrecip2 : 1/(e*delta) ≤ 1/(e^(p.val-1)*delta) :=
    one_div_le_one_div_of_le hEdenRHS hEdelta2
  have hcoeff1cmp : Cneg/e^(p.val-1) ≤ Cneg/(e^(p.val-1)*delta) := by
    calc
      _ = Cneg*(1/e^(p.val-1)) := by ring
      _ ≤ Cneg*(1/(e^(p.val-1)*delta)) := mul_le_mul_of_nonneg_left hrecip1 hCneg.le
      _ = _ := by ring
  have hcoeff2cmp : Cneg/(e*delta) ≤ Cneg/(e^(p.val-1)*delta) := by
    calc
      _ = Cneg*(1/(e*delta)) := by ring
      _ ≤ Cneg*(1/(e^(p.val-1)*delta)) := mul_le_mul_of_nonneg_left hrecip2 hCneg.le
      _ = _ := by ring
  have hKbase0 : 0 ≤ Ccut*Lcut^p.val*hMoment :=
    mul_nonneg (mul_nonneg hCcut.le (Real.rpow_nonneg hLcutpos.le _)) hMoment0
  have hcoeffsum :
      Cneg/e^(p.val-1)*(Ccut*Lcut^p.val*hMoment) +
        Cneg/(e*delta)*(Ccut*Lcut^p.val*hMoment) ≤
      2*Cneg*Ccut*Lcut^p.val*hMoment/(e^(p.val-1)*delta) := by
    calc
      _ ≤ Cneg/(e^(p.val-1)*delta)*(Ccut*Lcut^p.val*hMoment) +
          Cneg/(e^(p.val-1)*delta)*(Ccut*Lcut^p.val*hMoment) :=
        add_le_add (mul_le_mul_of_nonneg_right hcoeff1cmp hKbase0)
          (mul_le_mul_of_nonneg_right hcoeff2cmp hKbase0)
      _ = _ := by ring
  have hRHSBound :
      (ENNReal.ofReal (Cneg/e^(p.val-1))*
          (∫⁻ z in Q, ENNReal.ofReal (v z^alpha*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val))) +
        ENNReal.ofReal (Cneg/(e*delta))*
          (∫⁻ z in Q, ENNReal.ofReal (v z^delta*max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => phi y^p.val) z) 0)) ≤
        ENNReal.ofReal (2*Cneg*Ccut*Lcut^p.val*hMoment/(e^(p.val-1)*delta)) := by
    have hcoeff1 : 0 ≤ Cneg/e^(p.val-1) := div_nonneg hCneg.le (Real.rpow_nonneg he.le _)
    have hcoeff2 : 0 ≤ Cneg/(e*delta) := div_nonneg hCneg.le (mul_nonneg he.le hdelta.le)
    have hcoefout : 0 ≤ 2*Cneg*Ccut*Lcut^p.val*hMoment/(e^(p.val-1)*delta) :=
      div_nonneg (mul_nonneg (by positivity) hMoment0)
        (mul_nonneg (Real.rpow_nonneg he.le _) hdelta.le)
    calc
      _ ≤ ENNReal.ofReal (Cneg/e^(p.val-1))*ENNReal.ofReal (Ccut*Lcut^p.val*hMoment) +
          ENNReal.ofReal (Cneg/(e*delta))*ENNReal.ofReal (Ccut*Lcut^p.val*hMoment) :=
        add_le_add (mul_le_mul_of_nonneg_left hBint bot_le) (mul_le_mul_of_nonneg_left hPint bot_le)
      _ = ENNReal.ofReal (Cneg/e^(p.val-1)*(Ccut*Lcut^p.val*hMoment) +
          Cneg/(e*delta)*(Ccut*Lcut^p.val*hMoment)) := by
        rw [← ENNReal.ofReal_mul hcoeff1, ← ENNReal.ofReal_mul hcoeff2,
          ← ENNReal.ofReal_add (mul_nonneg hcoeff1 hKbase0) (mul_nonneg hcoeff2 hKbase0)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hcoeffsum
  let Ebound : ℝ := 2*Cneg*Ccut*Lcut^p.val*hMoment/(e^(p.val-1)*delta)
  have hEbound0 : 0 ≤ Ebound := by
    dsimp [Ebound]
    exact div_nonneg (mul_nonneg (by positivity) hMoment0)
      (mul_nonneg (Real.rpow_nonneg he.le _) hdelta.le)
  have hAterm : ENNReal.ofReal e *
      (∫⁻ z in Q, ENNReal.ofReal (v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val)) ≤
      ENNReal.ofReal Ebound := by
    have hApart : ENNReal.ofReal e *
        (∫⁻ z in Q, ENNReal.ofReal (v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val)) ≤
        (ENNReal.ofReal e *
          (∫⁻ z in Q, ENNReal.ofReal (v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val))) +
          essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (v (x,t)^(1+epsilon)*phi (x,t)^p.val))
            (volume.restrict (Ioo 0 T)) := le_add_of_nonneg_right bot_le
    exact hApart.trans hNE |>.trans hRHSBound
  have hXterm : essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (v (x,t)^delta*phi (x,t)^p.val)) (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal Ebound := by
    have hXpart : essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (v (x,t)^(1+epsilon)*phi (x,t)^p.val)) (volume.restrict (Ioo 0 T)) ≤
        (ENNReal.ofReal e *
          (∫⁻ z in Q, ENNReal.ofReal (v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val))) +
          essSup (fun t => ∫⁻ x in D, ENNReal.ofReal (v (x,t)^(1+epsilon)*phi (x,t)^p.val))
            (volume.restrict (Ioo 0 T)) := le_add_of_nonneg_left (by positivity)
    have hXbase := hXpart.trans hNE |>.trans hRHSBound
    simpa only [delta] using hXbase
  let AReal : ℝ := ∫ z in Q, v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val
  have hA0' : 0 ≤ᵐ[muQ] (fun z => v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val) := hA0
  have hAReal0 : 0 ≤ AReal := by
    exact integral_nonneg_of_ae (by simpa [AReal,muQ] using hA0')
  have hARealENN : ENNReal.ofReal AReal =
      ∫⁻ z in Q, ENNReal.ofReal (v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val) := by
    simpa [AReal,muQ] using ofReal_integral_eq_lintegral_ofReal hAi hA0
  have hARealBoundENN : ENNReal.ofReal (e*AReal) ≤ ENNReal.ofReal Ebound := by
    calc
      ENNReal.ofReal (e*AReal) = ENNReal.ofReal e*ENNReal.ofReal AReal := by
        rw [← ENNReal.ofReal_mul he.le]
      _ = ENNReal.ofReal e *
          (∫⁻ z in Q, ENNReal.ofReal (v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val)) := by
        rw [hARealENN]
      _ ≤ ENNReal.ofReal Ebound := hAterm
  have hARealBound : e*AReal ≤ Ebound := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hARealBoundENN
    rw [ENNReal.toReal_ofReal (mul_nonneg he.le hAReal0),
      ENNReal.toReal_ofReal hEbound0] at ht
    exact ht
  have hARealBoundDiv : AReal ≤ Ebound/e := by
    apply (le_div_iff₀ he).2
    simpa [mul_comm] using hARealBound
  have hEboundDivEq : Ebound/e =
      2*Cneg*Ccut*Lcut^p.val*hMoment/(e^p.val*delta) := by
    dsimp [Ebound]
    rw [hEpowSplit]
    field_simp
  have hEboundLeDiv : Ebound ≤ Ebound/e := by
    apply (le_div_iff₀ he).2
    calc
      Ebound*e ≤ Ebound*1 := mul_le_mul_of_nonneg_left he1le hEbound0
      _ = Ebound := by ring
  have hARealBoundQ : AReal ≤ 2*Cneg*Ccut*Lcut^p.val*hMoment/(e^p.val*delta) := by
    rw [← hEboundDivEq]
    exact hARealBoundDiv
  have hXboundQ : essSup (fun t => ∫⁻ x in D,
        ENNReal.ofReal (v (x,t)^delta*phi (x,t)^p.val)) (volume.restrict (Ioo 0 T)) ≤
      ENNReal.ofReal (2*Cneg*Ccut*Lcut^p.val*hMoment/(e^p.val*delta)) := by
    rw [← hEboundDivEq]
    exact hXterm.trans (ENNReal.ofReal_le_ofReal hEboundLeDiv)

  let f : ℝ → PParabolic.Space n → ℝ := fun t x =>
    v (x,t)^((p.val-1+epsilon)/p.val) *
      phi (x,t)^((p.val*(p.val-1+epsilon)/(1+epsilon))/p.val)
  have hphi01Q : ∀ z ∈ Q, 0 ≤ phi z ∧ phi z ≤ 1 := by
    intro z _
    exact hphi01 z
  let Ucoef : PParabolic.Space n × ℝ → ℝ := fun z =>
    ((p.val-1+epsilon)/p.val)*v z^((p.val-1+epsilon)/p.val-1)*
      phi z^((p.val-1+epsilon)/(1+epsilon))
  let Vcoef : PParabolic.Space n × ℝ → ℝ := fun z =>
    ((p.val-1+epsilon)/(1+epsilon))*v z^((p.val-1+epsilon)/p.val)*
      phi z^((p.val-1+epsilon)/(1+epsilon)-1)
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    (Ucoef z) • G z + (Vcoef z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
  obtain ⟨B0,hB00,hfbound,hM⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_range_and_moment_from_original p hp he0 he1 hDopen hDbounded
      ⟨L,hL⟩ hQsub hphi01Q
  have hboundProduct : ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo 0 T)),
      0 ≤ f z.2 z.1 ∧ f z.2 z.1 ≤ B0 := by
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using hfbound
  have hboundSections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hboundProduct
  obtain ⟨K,hK,hKD,hKsupport⟩ := hSupport
  have hrangeCylinder : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 T, 1 ≤ v z ∧ v z ≤ L := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod] using hrawRange
  have hKsupportOpen : ∀ t ∈ Ioo 0 T, tsupport (fun x => phi (x,t)) ⊆ K := by
    intro t ht
    exact hKsupport t ⟨ht.1.le,ht.2.le⟩
  have hphiOn : ContDiffOn ℝ 1 phi (univ ×ˢ Ioo 0 T) := hphiC1.contDiffOn
  have hphiNonneg : ∀ x t, t ∈ Ioo 0 T → 0 ≤ phi (x,t) := by
    intro x t _
    exact (hphi01 (x,t)).1
  have hslicesRaw := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_transformed_w10_slices_common_support hn p hp hrawLocal hTpos
      hDopen (by intro x hx; exact hx) hK hKD he0 he1 hrangeCylinder hphiOn hphiNonneg hKsupportOpen
  have hslices : ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      f t =ᵐ[volume.restrict D] u.toW1pFunction.toFun ∧
      (fun x => H (x,t)) =ᵐ[volume.restrict D]
        (fun x => PParabolic.HilbertVec.ofVec (u.toW1pFunction.grad x)) := by
    filter_upwards [hslicesRaw] with t ht
    rcases ht with ⟨u,hu,hgrad⟩
    refine ⟨u, ?_, ?_⟩
    · simpa [f,alpha,delta,hbetaDiv] using hu
    · simpa [H,Ucoef,Vcoef,hbetaDiv] using hgrad
  let Mlow : ℝ≥0∞ := essSup (fun t =>
    ∫⁻ x, ‖f t x‖ₑ^(p.val*(1+epsilon)/(p.val-1+epsilon)) ∂volume.restrict D)
      (volume.restrict (Ioo 0 T))
  have hGN :
      (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ ^ (p.val+p.val*(p.val*(1+epsilon)/(p.val-1+epsilon))/(n:ℝ))
          ∂volume.restrict D ∂volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal Cgn *
          (∫⁻ t, ∫⁻ x, ‖H (x,t)‖ₑ ^ p.val ∂volume.restrict D
            ∂volume.restrict (Ioo 0 T)) * Mlow^(p.val/(n:ℝ)) := by
    simpa [Cgn,Cbase,Mlow] using Wiener.LocalEnergy.Degenerate.proveHCStep3_parabolic_gn_application
      hn p hp hDopen hDbounded r hr1 hrP hrN hrT
      (p.val*(1+epsilon)/(p.val-1+epsilon)) hd (le_of_lt hd2) B0 hB00
      (volume.restrict (Ioo 0 T)) f H hslices hboundSections hM

  let acoef : ℝ := alpha/p.val
  let bcoef : ℝ := beta/p.val
  have hbetaP : p.val ≤ beta := by
    have hbBeta : 1 < beta/p.val := hb
    have hmul := mul_lt_mul_of_pos_right hbBeta p.pos
    have hstrict : p.val < beta := by
      calc
        p.val = 1*p.val := by ring
        _ < (beta/p.val)*p.val := hmul
        _ = beta := div_mul_cancel₀ beta p.pos.ne'
    linarith
  have hcoefA01 : 0 ≤ acoef ∧ acoef ≤ 1 := by
    dsimp [acoef,alpha]
    constructor
    · exact div_nonneg (by linarith [hp,he1]) p.pos.le
    · apply (div_le_one p.pos).2
      linarith [he1]
  have hcoefB0 : 0 ≤ bcoef := div_nonneg (le_of_lt (by linarith [hb] : 0 < beta)) p.pos.le
  have hU0AE : ∀ᵐ z ∂muQ, 0 ≤ Ucoef z := by
    filter_upwards [hrangeR] with z hz
    dsimp [Ucoef]
    exact mul_nonneg (mul_nonneg hcoefA01.1
      (Real.rpow_nonneg (by linarith : 0 ≤ v z) _))
      (Real.rpow_nonneg (hphi01 z).1 _)
  have hV0AE : ∀ᵐ z ∂muQ, 0 ≤ Vcoef z := by
    filter_upwards [hrangeR] with z hz
    dsimp [Vcoef]
    have hc : 0 ≤ (p.val-1+epsilon)/(1+epsilon) := div_nonneg (by linarith [hp,he0]) hdelta.le
    exact mul_nonneg (mul_nonneg hc
      (Real.rpow_nonneg (by linarith : 0 ≤ v z) _)) (Real.rpow_nonneg (hphi01 z).1 _)
  have hUformulaAE : ∀ᵐ z ∂muQ,
      Ucoef z^p.val = acoef^p.val*v z^(epsilon-1)*phi z^beta := by
    filter_upwards [hrangeR] with z hz
    have hv0 : 0 < v z := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hz.1
    have hUformula := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_gradient_power p epsilon beta (v z) (phi z)
      hp he0 hv0.le (hphi01 z).1
    simpa [Ucoef,acoef,alpha,b,beta,delta,hbetaDiv] using hUformula
  have hVformulaAE : ∀ᵐ z ∂muQ,
      Vcoef z^p.val = b^p.val*v z^alpha*phi z^(beta-p.val) := by
    filter_upwards [hrangeR] with z hz
    have hv0 : 0 < v z := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hz.1
    have hVformula := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_cutoff_gradient_power p alpha beta (v z) (phi z)
      (by linarith [hb] : 0 ≤ beta) hv0.le (hphi01 z).1
    simpa [Vcoef,b,alpha,delta,beta,hbetaDiv] using hVformula
  have hdefectAE : ∀ᵐ z ∂muQ,
      b^p.val*(phi z)^(p.val*(b-1))*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val ≤
        Ccut*b*Lcut^p.val := by
    filter_upwards [hcutAE] with z hz
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_reverse_holder_cutoff_defect_derivative_bound p.val b
      (phi z) ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ Ccut Lcut (by linarith [hp]) hb
      (hphi01 z).1 (hphi01 z).2 hCcut.le hLcutpos.le hz.1
  have hGradPoint := Wiener.LocalEnergy.Degenerate.proveHCStep3_gradient_point_bound p hp epsilon alpha beta b acoef bcoef
    Ccut Lcut v G phi H Ucoef Vcoef muQ hbetaP hcoefA01 hphi01
    (hrangeR.mono (by intro z hz; exact hz.1)) hU0AE hV0AE
    (by intro z; rfl) hUformulaAE hVformulaAE hdefectAE (by rw [hbeq,hbetaDiv]) (by rfl : bcoef = b)
  have hGmeas : AEStronglyMeasurable G muQ := by
    simpa only [muQ] using hrawR.1.2.1
  have hvOneAE : ∀ᵐ z ∂muQ, 1 ≤ v z := hrangeR.mono (by intro z hz; exact hz.1)
  have hvAlphaMeas : AEStronglyMeasurable (fun z => v z^alpha) muQ :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hvmeas hvOneAE alpha
  have hvAcoefMeas : AEStronglyMeasurable (fun z => v z^(alpha/p.val-1)) muQ :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hvmeas hvOneAE (alpha/p.val-1)
  have hvVcoefMeas : AEStronglyMeasurable (fun z => v z^(alpha/p.val)) muQ :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hvmeas hvOneAE (alpha/p.val)
  have hphiMeas : AEStronglyMeasurable phi muQ :=
    hphiC1.continuous.aestronglyMeasurable
  have hphiPowMeas (q : ℝ) (hq : 0 ≤ q) :
      AEStronglyMeasurable (fun z => phi z^q) muQ :=
    (Real.continuous_rpow_const hq).comp_aestronglyMeasurable hphiMeas
  have hphiBetaMeas := hphiPowMeas b (le_of_lt (by linarith [hb] : 0 < b))
  have hphiBetaMinusMeas := hphiPowMeas (b-1) (by linarith [hb])
  have hgradPhiMeas : AEStronglyMeasurable (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi) muQ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.continuous_testSpatialGradient_C1 hphiC1).aestronglyMeasurable
  have hUmeas : AEStronglyMeasurable Ucoef muQ := by
    have hmeas := (hvAcoefMeas.mul hphiBetaMeas).const_mul acoef
    apply hmeas.congr (ae_of_all muQ fun z => ?_)
    dsimp [Ucoef,acoef,alpha,b,delta,beta]
    rw [hbetaDiv]
    ring
  have hVmeas : AEStronglyMeasurable Vcoef muQ := by
    have hmeas := (hvVcoefMeas.mul hphiBetaMinusMeas).const_mul bcoef
    apply hmeas.congr (ae_of_all muQ fun z => ?_)
    dsimp [Vcoef,bcoef,alpha,b,delta,beta]
    rw [hbetaDiv]
    ring
  have hHmeas : AEStronglyMeasurable H muQ :=
    (hUmeas.smul hGmeas).add (hVmeas.smul hgradPhiMeas)
  have hHnormMeas : AEMeasurable (fun z => ‖H z‖ₑ) muQ := by
    convert ENNReal.continuous_ofReal.measurable.comp_aemeasurable hHmeas.norm.aemeasurable using 1
    funext z
    simp [enorm]
  have hHpowMeas : AEMeasurable (fun z => ‖H z‖ₑ^p.val) muQ :=
    (ENNReal.continuous_rpow_const (y := p.val)).measurable.comp_aemeasurable hHnormMeas
  have hcutCoef0 : 0 ≤ Ccut*bcoef*Lcut^p.val :=
    mul_nonneg (mul_nonneg hCcut.le hcoefB0) (Real.rpow_nonneg hLcutpos.le _)
  have hGradPointENN : ∀ᵐ z ∂muQ,
      ‖H z‖ₑ^p.val ≤ ENNReal.ofReal ((2:ℝ)^p.val) *
        (ENNReal.ofReal (v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val) +
          ENNReal.ofReal (Ccut*bcoef*Lcut^p.val)*ENNReal.ofReal (v z^alpha)) := by
    filter_upwards [hGradPoint,hA0,hrangeR] with z hz hAz hstate
    have hvpow : 0 ≤ v z^alpha := Real.rpow_nonneg (by linarith [hstate.1]) _
    have hcoef : 0 ≤ (2:ℝ)^p.val := Real.rpow_nonneg (by norm_num) _
    have hsum0 : 0 ≤ v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val +
        Ccut*bcoef*Lcut^p.val*v z^alpha := add_nonneg hAz (mul_nonneg hcutCoef0 hvpow)
    have hnormEq : ‖H z‖ₑ^p.val = ENNReal.ofReal (‖H z‖^p.val) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (H z)) p.pos.le]
      simp only [ofReal_norm]
    calc
      _ = ENNReal.ofReal (‖H z‖^p.val) := hnormEq
      _ ≤ ENNReal.ofReal ((2:ℝ)^p.val *
          (v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val +
            Ccut*bcoef*Lcut^p.val*v z^alpha)) := ENNReal.ofReal_le_ofReal hz
      _ = _ := by
        rw [ENNReal.ofReal_mul hcoef, ENNReal.ofReal_add hAz
          (mul_nonneg hcutCoef0 hvpow), ENNReal.ofReal_mul hcutCoef0]
  have hAENNMeas : AEMeasurable (fun z => ENNReal.ofReal
      (v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val)) muQ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hAi.aestronglyMeasurable.aemeasurable
  have hVpowENNMeas : AEMeasurable (fun z => ENNReal.ofReal (v z^alpha)) muQ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable hMomInt.aestronglyMeasurable.aemeasurable
  have hGradProduct :
      (∫⁻ z, ‖H z‖ₑ^p.val ∂muQ) ≤
        ENNReal.ofReal ((2:ℝ)^p.val) *
          (ENNReal.ofReal AReal + ENNReal.ofReal (Ccut*bcoef*Lcut^p.val)*ENNReal.ofReal hMoment) := by
    calc
      _ ≤ ∫⁻ z in Q, ENNReal.ofReal ((2:ℝ)^p.val) *
            (ENNReal.ofReal (v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val) +
              ENNReal.ofReal (Ccut*bcoef*Lcut^p.val)*ENNReal.ofReal (v z^alpha)) :=
          lintegral_mono_ae hGradPointENN
      _ = ENNReal.ofReal ((2:ℝ)^p.val) *
          ((∫⁻ z in Q, ENNReal.ofReal (v z^(epsilon-1)*‖G z‖^p.val*phi z^p.val)) +
            ENNReal.ofReal (Ccut*bcoef*Lcut^p.val)*
              (∫⁻ z in Q, ENNReal.ofReal (v z^alpha))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hAENNMeas,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ = _ := by rw [hARealENN,hMomentL]
  have hmuProduct : muQ =
      (volume.restrict D).prod (volume.restrict (Ioo 0 T)) := by
    simp only [muQ,Q,Measure.volume_eq_prod,Measure.prod_restrict]
  have hHpowProductMeas : AEMeasurable (fun z => ‖H z‖ₑ^p.val)
      ((volume.restrict D).prod (volume.restrict (Ioo 0 T))) := by
    simpa only [hmuProduct] using hHpowMeas
  have hGradNestedEq :
      (∫⁻ t, ∫⁻ x in D, ‖H (x,t)‖ₑ^p.val ∂volume ∂volume.restrict (Ioo 0 T)) =
        ∫⁻ z, ‖H z‖ₑ^p.val ∂muQ := by
    rw [hmuProduct,MeasureTheory.lintegral_prod_symm _ hHpowProductMeas]
  have hGradNestedBound :
      (∫⁻ t, ∫⁻ x in D, ‖H (x,t)‖ₑ^p.val ∂volume ∂volume.restrict (Ioo 0 T)) ≤
        ENNReal.ofReal (Kgrad*Lcut^p.val*hMoment/(e^p.val*delta)) := by
    rw [hGradNestedEq]
    calc
      _ ≤ ENNReal.ofReal ((2:ℝ)^p.val) *
          (ENNReal.ofReal AReal + ENNReal.ofReal (Ccut*bcoef*Lcut^p.val)*ENNReal.ofReal hMoment) :=
        hGradProduct
      _ ≤ ENNReal.ofReal (Kgrad*Lcut^p.val*hMoment/(e^p.val*delta)) := by
        have hepow0 : 0 ≤ e^p.val := Real.rpow_nonneg he.le _
        have hepowle1 : e^p.val ≤ 1 := Real.rpow_le_one he.le he1le p.pos.le
        have hbcoefBound : bcoef ≤ (p.val-1)/delta := by
          simpa [bcoef,b] using hbsource
        have hbcoefDelta : bcoef*delta ≤ p.val-1 := by
          calc
            bcoef*delta ≤ ((p.val-1)/delta)*delta :=
              mul_le_mul_of_nonneg_right hbcoefBound hdelta.le
            _ = p.val-1 := by rw [div_mul_cancel₀ _ hdelta.ne']
        have hbcoefScaled : bcoef*e^p.val*delta ≤ p.val-1 := by
          calc
            bcoef*e^p.val*delta = e^p.val*(bcoef*delta) := by ring
            _ ≤ 1*(bcoef*delta) := mul_le_mul_of_nonneg_right hepowle1
              (mul_nonneg hcoefB0 hdelta.le)
            _ ≤ p.val-1 := by simpa only [one_mul] using hbcoefDelta
        have hsecondReal : Ccut*bcoef*Lcut^p.val*hMoment ≤
            Ccut*(p.val-1)*Lcut^p.val*hMoment/(e^p.val*delta) := by
          apply (le_div_iff₀ hEden2).2
          calc
            (Ccut*bcoef*Lcut^p.val*hMoment)*(e^p.val*delta) =
                (Ccut*Lcut^p.val*hMoment)*(bcoef*e^p.val*delta) := by ring
            _ ≤ (Ccut*Lcut^p.val*hMoment)*(p.val-1) :=
              mul_le_mul_of_nonneg_left hbcoefScaled
                (mul_nonneg (mul_nonneg hCcut.le (Real.rpow_nonneg hLcutpos.le _)) hMoment0)
            _ = Ccut*(p.val-1)*Lcut^p.val*hMoment := by ring
        have hfactor0 : 0 ≤ Lcut^p.val*hMoment/(e^p.val*delta) :=
          div_nonneg (mul_nonneg (Real.rpow_nonneg hLcutpos.le _) hMoment0) hEden2.le
        have hsumReal : AReal+Ccut*bcoef*Lcut^p.val*hMoment ≤
            Ccut*(2*Cneg+p.val)*Lcut^p.val*hMoment/(e^p.val*delta) := by
          calc
            _ ≤ 2*Cneg*Ccut*Lcut^p.val*hMoment/(e^p.val*delta) +
                Ccut*(p.val-1)*Lcut^p.val*hMoment/(e^p.val*delta) :=
              add_le_add hARealBoundQ hsecondReal
            _ = Ccut*(2*Cneg+(p.val-1))*(Lcut^p.val*hMoment/(e^p.val*delta)) := by ring
            _ ≤ Ccut*(2*Cneg+p.val)*(Lcut^p.val*hMoment/(e^p.val*delta)) := by
              apply mul_le_mul_of_nonneg_right
              · exact mul_le_mul_of_nonneg_left (by linarith) hCcut.le
              · exact hfactor0
            _ = _ := by ring
        have hrealGrad : (2:ℝ)^p.val*(AReal+Ccut*bcoef*Lcut^p.val*hMoment) ≤
            Kgrad*Lcut^p.val*hMoment/(e^p.val*delta) := by
          calc
            _ ≤ (2:ℝ)^p.val*(Ccut*(2*Cneg+p.val)*Lcut^p.val*hMoment/(e^p.val*delta)) :=
              mul_le_mul_of_nonneg_left hsumReal (Real.rpow_nonneg (by norm_num) _)
            _ ≤ Kgrad*Lcut^p.val*hMoment/(e^p.val*delta) := by
              dsimp [Kgrad]
              have hcoef : 0 ≤ Ccut*(2*Cneg+p.val) := by positivity
              calc
                _ = (2:ℝ)^p.val*(Ccut*(2*Cneg+p.val))*(Lcut^p.val*hMoment/(e^p.val*delta)) := by ring
                _ ≤ (2:ℝ)^p.val*(Ccut*(2*Cneg+p.val)+1)*(Lcut^p.val*hMoment/(e^p.val*delta)) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (by linarith)
                      (Real.rpow_nonneg (by norm_num) _)) hfactor0
                _ = _ := by ring
        have htarget0 : 0 ≤ Kgrad*Lcut^p.val*hMoment/(e^p.val*delta) := by
          dsimp [Kgrad]
          exact div_nonneg (mul_nonneg
            (mul_nonneg (mul_nonneg
              (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _)
              (add_nonneg (mul_nonneg hCcut.le (by positivity)) (by positivity)))
              (Real.rpow_nonneg hLcutpos.le _)) hMoment0) hEden2.le
        calc
          _ = ENNReal.ofReal ((2:ℝ)^p.val*(AReal+Ccut*bcoef*Lcut^p.val*hMoment) ) := by
            have houterCoef : 0 ≤ (2:ℝ)^p.val := Real.rpow_nonneg (by norm_num) _
            rw [← ENNReal.ofReal_mul hcutCoef0,
              ← ENNReal.ofReal_add hAReal0 (mul_nonneg hcutCoef0 hMoment0),
              ← ENNReal.ofReal_mul houterCoef]
          _ ≤ _ := ENNReal.ofReal_le_ofReal hrealGrad
  have hrinnerPos : 0 < rinner :=
    lt_of_lt_of_le (by linarith [hrho] : 0 < rho)
      (Wiener.LocalEnergy.Degenerate.coldRadius_bounds_up_to_succ hrho hrho2 (by omega : j+1≤M+1)).1
  have hrinnerR : rinner < R := Wiener.LocalEnergy.Degenerate.coldRadius_next_strict hrho hrho2
  have hrinnerTime : rinner^p.val ≤ T := by
    dsimp [T,R]
    exact Real.rpow_le_rpow hrinnerPos.le (le_of_lt hrinnerR) p.pos.le
  let Qinner : Set (PParabolic.Space n × ℝ) :=
    PParabolic.euclideanBall rinner ×ˢ Ioo 0 (rinner^p.val)
  have hQinnerSub : Qinner ⊆ Q := by
    intro z hz
    rcases hz with ⟨hx,ht0,ht⟩
    refine ⟨?_,ht0,?_⟩
    · change PParabolic.spatialLength z.1 < R
      exact hx.trans_le (le_of_lt hrinnerR)
    · exact ht.trans_le hrinnerTime
  have hrangeProdQ :
      ∀ᵐ z ∂(volume.restrict D).prod (volume.restrict (Ioo 0 T)),
        1≤v z ∧ v z≤L := by
    simpa only [Measure.prod_restrict,← Measure.volume_eq_prod] using hrawRange
  have hrangeSectionsQ := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hrangeProdQ
  have hMlowSliceEq : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫⁻ x in D, ‖f t x‖ₑ^d) =
        (∫⁻ x in D, ENNReal.ofReal (v (x,t)^delta*phi (x,t)^p.val)) := by
    filter_upwards [hrangeSectionsQ] with t ht
    apply lintegral_congr_ae
    filter_upwards [ht] with x hx
    have hv0 : 0≤v (x,t) := by linarith [hx.1]
    simpa [f,d,alpha,beta,delta] using
      (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_lower_enorm p hp epsilon he0 (v (x,t)) (phi (x,t))
        hv0 (hphi01 (x,t)).1)
  have hMlowEq : Mlow = essSup (fun t =>
      ∫⁻ x in D, ENNReal.ofReal (v (x,t)^delta*phi (x,t)^p.val))
        (volume.restrict (Ioo 0 T)) := by
    dsimp [Mlow]
    exact essSup_congr_ae hMlowSliceEq
  have hKlow : 2*Cneg*Ccut ≤ Kgrad := by
    dsimp [Kgrad]
    have hbrace0 : 0≤Ccut*(2*Cneg+p.val)+1 := by positivity
    have hbrace : 2*Cneg*Ccut ≤ Ccut*(2*Cneg+p.val)+1 := by
      calc
        2*Cneg*Ccut ≤ 2*Cneg*Ccut+Ccut*p.val :=
          le_add_of_nonneg_right (mul_nonneg hCcut.le p.pos.le)
        _ = Ccut*(2*Cneg+p.val) := by ring
        _ ≤ Ccut*(2*Cneg+p.val)+1 := le_add_of_nonneg_right (by norm_num)
    have hpow2 : 1≤(2:ℝ)^p.val := by
      calc
        1 ≤ (2:ℝ)^1 := by norm_num [Real.rpow_one]
        _ ≤ (2:ℝ)^p.val :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by linarith [hp])
    calc
      2*Cneg*Ccut ≤ Ccut*(2*Cneg+p.val)+1 := hbrace
      _ = 1*(Ccut*(2*Cneg+p.val)+1) := by ring
      _ ≤ (2:ℝ)^p.val*(Ccut*(2*Cneg+p.val)+1) :=
        mul_le_mul_of_nonneg_right hpow2 hbrace0
  have hfactor0 : 0≤Lcut^p.val*hMoment :=
    mul_nonneg (Real.rpow_nonneg hLcutpos.le _) hMoment0
  have hMlowBound : Mlow ≤
      ENNReal.ofReal (Kgrad*Lcut^p.val*hMoment/(e^p.val*delta)) :=
    Wiener.LocalEnergy.Degenerate.proveHCStep2_mlow_bound p Mlow D T delta e v phi Cneg Ccut Lcut hMoment Kgrad
      hMlowEq hXboundQ hKlow hfactor0 hEden2.le
  have hBgradSource0 : 0≤Kgrad*Lcut^p.val*hMoment/(e^p.val*delta) := by
    have hKgrad0 : 0≤Kgrad := by dsimp [Kgrad]; positivity
    exact div_nonneg
      (mul_nonneg (mul_nonneg hKgrad0 (Real.rpow_nonneg hLcutpos.le _)) hMoment0)
      hEden2.le
  exact Wiener.LocalEnergy.Degenerate.proveHCStep2_finish hn p hp rho hrho hrho2 M j epsilon he0 he1
    R rinner T D Q Qinner rfl rfl rfl rfl hQinnerSub hmuProduct
    v phi L hrangeR hphi01 hinner f H (by intro t x; rfl)
    hvmeas hvVcoefMeas hphiPowMeas Mlow Cgn Kgrad Lcut hMoment C hCgn0
    hGN hGradNestedBound hMlowBound hBgradSource0 (by rfl) hLcutpow (by rfl)
    hkap3 hkap4

end Wiener.LocalEnergy.Degenerate
