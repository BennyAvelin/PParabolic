/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Basic.Restriction
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.Regularity.LocalEnergy.Weak.BoundedDifferenceSource
public import PParabolic.Equation.Weak.Basic.DownwardJump
public import PParabolic.Equation.Weak.PrimitiveDifference.Cutoff
public import PParabolic.Equation.Weak.Renormalized.DiscretePrimitive
public import PParabolic.Equation.Evolution.TruncationDissipativity
public import PParabolic.FunctionSpaces.Sobolev.Poincare.L1Carrier
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.Predicate
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.SingularStartingCylinder
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
public import PParabolic.Regularity.Degenerate.PlateauPersistenceDegenerate
public import PParabolic.Regularity.Degenerate.PersistenceRightTrace
public import PParabolic.Regularity.Degenerate.InitialTraceQuarterExpansion
public import PParabolic.Regularity.Hot.AlternativeGlobalPlateau
public import PParabolic.Regularity.Singular.OscillationExhaustion
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace Wiener.LocalEnergy.Weak

/-! Algebraic and carrier-transfer lemmas for the degenerate oscillation
argument. They establish average decompositions, affine supersolution
properties, pointwise bounds, clock comparisons, and scalar parameter choices.
The Harnack estimate and persistence argument supply the analytic inputs used
by the subsequent oscillation construction. -/

/-! Algebraic and carrier-transfer helpers for the degenerate oscillation proof.
The affine functions are the literal source functions; the estimates use no
Harnack or persistence conclusion. -/

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift {n : ℕ} (u : PParabolic.Space n × ℝ → ℝ)
    (m F s : ℝ) : PParabolic.Space n × ℝ → ℝ :=
  fun z => u z - m + F * (z.2 - s)

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement {n : ℕ} (u : PParabolic.Space n × ℝ → ℝ)
    (M F s : ℝ) : PParabolic.Space n × ℝ → ℝ :=
  fun z => M - u z + F * (z.2 - s)

/-- The average split in the oscillation estimate. Its only slice input is
the source L² datum; both averages are derived from that same slice. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_average_split {n : ℕ} (_hn : 2 ≤ n) (x0 : PParabolic.Space n)
    {R ω m M : ℝ} (hR : 0 < R) (hω : 0 < ω) (hgap : M-m=ω)
    (g : PParabolic.Space n → ℝ)
    (hg : MemLp g 2 (volume.restrict
      {x : PParabolic.Space n | PParabolic.spatialLength (x-x0) < R})) :
    let B : Set (PParabolic.Space n) := {x | PParabolic.spatialLength (x-x0) < R}
    let Aminus := (volume B).toReal⁻¹ * ∫ x in B, g x-m
    let Aplus := (volume B).toReal⁻¹ * ∫ x in B, M-g x
    Aminus + Aplus = ω ∧ (ω/2 ≤ Aminus ∨ ω/2 ≤ Aplus) := by
  let B : Set (PParabolic.Space n) := {x | PParabolic.spatialLength (x-x0) < R}
  let Aminus := (volume B).toReal⁻¹ * ∫ x in B, g x-m
  let Aplus := (volume B).toReal⁻¹ * ∫ x in B, M-g x
  have hB : B = PParabolic.FunctionSpaces.Internal.poincareBall x0 R := by
    ext x
    simp [B, PParabolic.FunctionSpaces.Internal.poincareBall, PParabolic.Analysis.spatialLength_eq_norm]
  have hBfinite : volume B < ⊤ := by
    rw [hB]
    exact PParabolic.FunctionSpaces.Internal.volume_poincareBall_lt_top x0 R
  have hBpos : 0 < volume B := by
    rw [hB]
    exact PParabolic.FunctionSpaces.Internal.volume_poincareBall_pos x0 hR
  have hBreal : 0 < (volume B).toReal :=
    ENNReal.toReal_pos hBpos.ne' hBfinite.ne
  let : IsFiniteMeasure (volume.restrict B) :=
    isFiniteMeasure_restrict.mpr hBfinite.ne
  have hgI : Integrable g (volume.restrict B) := hg.integrable (by norm_num)
  have hmI : Integrable (fun _ : PParabolic.Space n => m) (volume.restrict B) := integrable_const m
  have hMI : Integrable (fun _ : PParabolic.Space n => M) (volume.restrict B) := integrable_const M
  have hminusI : Integrable (fun x => g x-m) (volume.restrict B) := hgI.sub hmI
  have hplusI : Integrable (fun x => M-g x) (volume.restrict B) := hMI.sub hgI
  have hsum : (∫ x in B, g x-m) + (∫ x in B, M-g x) =
      ω * (volume B).toReal := by
    calc
      _ = ∫ x in B, (g x-m)+(M-g x) := by
        rw [← integral_add hminusI hplusI]
      _ = ∫ x in B, ω := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [← hgap]
        ring
      _ = ω * (volume B).toReal := by
        rw [integral_const]
        change ENNReal.toReal ((volume.restrict B) Set.univ) * ω =
          ω * (volume B).toReal
        simp only [Measure.restrict_apply_univ]
        rw [mul_comm]
  have hmeans : Aminus + Aplus = ω := by
    dsimp [Aminus, Aplus]
    rw [← mul_add, hsum]
    field_simp [ne_of_gt hBreal]
  refine ⟨hmeans, ?_⟩
  by_contra hnot
  push Not at hnot
  linarith

/-- The force smallness and first K absorption give the source bound `F H ≤ ω`.
This is the only exponent cancellation used by the affine range estimates. -/
private theorem degenerate_force_clock_le {p : PParabolic.Exponent} {R ω F cf K : ℝ}
    (hω : 0 < ω) (hK : 0 < K)
    (hsmall : F*R^p.val ≤ cf*ω^(p.val-1)) (hcf : cf*K ≤ 1) :
    F*(K*ω^(2-p.val)*R^p.val) ≤ ω := by
  have hpower : ω^(p.val-1)*ω^(2-p.val) = ω := by
    rw [← Real.rpow_add hω]
    have hexp : (p.val-1)+(2-p.val) = 1 := by ring
    rw [hexp, Real.rpow_one]
  calc
    F*(K*ω^(2-p.val)*R^p.val) = K*(F*R^p.val)*ω^(2-p.val) := by ring
    _ ≤ K*(cf*ω^(p.val-1))*ω^(2-p.val) := by
      gcongr
    _ = (cf*K)*ω := by
      calc
        K*(cf*ω^(p.val-1))*ω^(2-p.val) = cf*K*(ω^(p.val-1)*ω^(2-p.val)) := by ring
        _ = cf*K*ω := by rw [hpower]
    _ ≤ 1*ω := mul_le_mul_of_nonneg_right hcf hω.le
    _ = ω := one_mul _

/-- The literal shifted and complemented functions inherit their source range
from the original bounds and the force-clock estimate. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_pointwise_bounds {n : ℕ}
    {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {s H R ω m M F cf K : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} (hD : IsOpen D) (hω : 0 < ω) (hK : 0 < K)
    (hgap : M-m=ω) (hF : 0 ≤ F)
    (hsmall : F*R^p.val ≤ cf*ω^(p.val-1)) (hcf : cf*K ≤ 1)
    (hH : H=K*ω^(2-p.val)*R^p.val)
    (hbound : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s (s+H)),
      m ≤ u z ∧ u z ≤ M) :
    (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s (s+H)),
      0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s z ∧
        PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s z ≤ 2*ω) ∧
    (∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s (s+H)),
      0 ≤ PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s z ∧
        PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s z ≤ 2*ω) := by
  have hmem : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s (s+H)),
      z ∈ D ×ˢ Ioo s (s+H) :=
    ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)
  have hFH : F*H ≤ ω := by
    rw [hH]
    exact Wiener.LocalEnergy.Weak.degenerate_force_clock_le hω hK hsmall hcf
  constructor
  · filter_upwards [hbound, hmem] with z hz hzmem
    have htime : 0 ≤ z.2-s ∧ z.2-s ≤ H := by
      rcases hzmem.2 with ⟨htl, htr⟩
      constructor
      · linarith
      · linarith
    have htimeF0 : 0 ≤ F*(z.2-s) := mul_nonneg hF htime.1
    have htimeFle : F*(z.2-s) ≤ F*H :=
      mul_le_mul_of_nonneg_left htime.2 hF
    constructor
    · change 0 ≤ u z-m+F*(z.2-s)
      linarith
    · change u z-m+F*(z.2-s) ≤ 2*ω
      have hu : u z-m ≤ ω := by rw [← hgap]; linarith
      exact (add_le_add hu (htimeFle.trans hFH)).trans_eq (by ring)
  · filter_upwards [hbound, hmem] with z hz hzmem
    have htime : 0 ≤ z.2-s ∧ z.2-s ≤ H := by
      rcases hzmem.2 with ⟨htl, htr⟩
      constructor
      · linarith
      · linarith
    have htimeF0 : 0 ≤ F*(z.2-s) := mul_nonneg hF htime.1
    have htimeFle : F*(z.2-s) ≤ F*H :=
      mul_le_mul_of_nonneg_left htime.2 hF
    constructor
    · change 0 ≤ M-u z+F*(z.2-s)
      linarith
    · change M-u z+F*(z.2-s) ≤ 2*ω
      have hu0 : 0 ≤ M-u z := sub_nonneg.mpr hz.2
      have huω : M-u z ≤ ω := by rw [← hgap]; linarith
      have hu : 0 ≤ M-u z ∧ M-u z ≤ ω := ⟨hu0, huω⟩
      exact (add_le_add hu.2 (htimeFle.trans hFH)).trans_eq (by ring)

private theorem rpow_antitone_of_nonpos {x y q : ℝ}
    (hx : 0 < x) (hxy : x ≤ y) (hq : q ≤ 0) : y^q ≤ x^q := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hpow : x^(-q) ≤ y^(-q) :=
    Real.rpow_le_rpow hx.le hxy (by linarith)
  have hxrep : x^q = (x^(-q))⁻¹ := by
    calc
      x^q = x^(-(-q)) := by congr 1; ring
      _ = (x^(-q))⁻¹ := by rw [Real.rpow_neg hx.le]
  have hyrep : y^q = (y^(-q))⁻¹ := by
    calc
      y^q = y^(-(-q)) := by congr 1; ring
      _ = (y^(-q))⁻¹ := by rw [Real.rpow_neg hy.le]
  rw [hyrep, hxrep]
  exact (inv_le_inv₀ (Real.rpow_pos_of_pos hy _) (Real.rpow_pos_of_pos hx _)).2 hpow

/-- The source intrinsic clock is comparable to `ω^(2-p) R^p` using only
the two average bounds and the structural Harnack constant. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_clock_comparable {p : PParabolic.Exponent} (hp : 2 < p.val)
    {C1 K R ω A0 : ℝ} (hC1 : 0 < C1) (hK : 0 < K)
    (hR : 0 < R) (hω : 0 < ω) (hA : ω/2 ≤ A0 ∧ A0 ≤ 2*ω)
    (hKc2 : C1*(1/2:ℝ)^(2-p.val)+2 ≤ K) :
    let c1 := min K (C1*2^(2-p.val))
    let c2 := C1*(1/2:ℝ)^(2-p.val)
    let H := K*ω^(2-p.val)*R^p.val
    let τ := min H (C1*R^p.val*A0^(2-p.val))
    0 < c1 ∧ 0 < c2 ∧ c2+2 ≤ K ∧
      c1*ω^(2-p.val)*R^p.val ≤ τ ∧
      τ ≤ c2*ω^(2-p.val)*R^p.val := by
  let q : ℝ := 2-p.val
  let base := ω^q*R^p.val
  let c1 := min K (C1*2^q)
  let c2 := C1*(1/2:ℝ)^q
  let H := K*base
  let τ := min H (C1*R^p.val*A0^q)
  have hq : q < 0 := by dsimp [q]; linarith
  have hhalfω : 0 < ω/2 := by positivity
  have htwiceω : 0 < 2*ω := by positivity
  have hApos : 0 < A0 := by linarith
  have hbase : 0 < base := by
    dsimp [base]
    exact mul_pos (Real.rpow_pos_of_pos hω q) (Real.rpow_pos_of_pos hR p.val)
  have h2pow : 0 < (2:ℝ)^q := Real.rpow_pos_of_pos (by norm_num) q
  have hhalfpow : 0 < (1/2:ℝ)^q := Real.rpow_pos_of_pos (by norm_num) q
  have hc1 : 0 < c1 := by
    dsimp [c1]
    exact lt_min hK (mul_pos hC1 h2pow)
  have hc2 : 0 < c2 := by dsimp [c2]; exact mul_pos hC1 hhalfpow
  have h2mul : (2*ω)^q = (2:ℝ)^q*ω^q :=
    Real.mul_rpow (by norm_num) hω.le
  have hdiv : (ω/2)^q = ω^q/(2:ℝ)^q :=
    Real.div_rpow hω.le (by norm_num) q
  have hhalf : (1/2:ℝ)^q = ((2:ℝ)^q)⁻¹ := by
    rw [Real.div_rpow (by norm_num) (by norm_num)]
    rw [Real.one_rpow]
    exact one_div _
  have hlowPower : (2*ω)^q ≤ A0^q :=
    Wiener.LocalEnergy.Weak.rpow_antitone_of_nonpos hApos hA.2 hq.le
  have hhighPower : A0^q ≤ (ω/2)^q :=
    Wiener.LocalEnergy.Weak.rpow_antitone_of_nonpos hhalfω hA.1 hq.le
  have hlowScaled : C1*2^q*base ≤ C1*R^p.val*A0^q := by
    rw [h2mul] at hlowPower
    dsimp [base]
    nlinarith [mul_le_mul_of_nonneg_left hlowPower hC1.le,
      Real.rpow_pos_of_pos hR p.val]
  have hhighScaled : C1*R^p.val*A0^q ≤ c2*base := by
    dsimp [c2, base]
    have hscaledPower : A0^q ≤ (1/2:ℝ)^q*ω^q := by
      calc
        A0^q ≤ (ω/2)^q := hhighPower
        _ = ω^q/(2:ℝ)^q := hdiv
        _ = (1/2:ℝ)^q*ω^q := by rw [hhalf]; ring
    calc
      C1*R^p.val*A0^q ≤ C1*R^p.val*((1/2:ℝ)^q*ω^q) :=
        mul_le_mul_of_nonneg_left hscaledPower (mul_nonneg hC1.le
          (Real.rpow_nonneg hR.le p.val))
      _ = C1*(1/2:ℝ)^q*(ω^q*R^p.val) := by ring
  have hminLow1 : c1*base ≤ H := by
    dsimp [c1, H]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hbase.le
  have hminLow2 : c1*base ≤ C1*R^p.val*A0^q := by
    have hc1' : c1 ≤ C1*2^q := min_le_right _ _
    exact le_trans (mul_le_mul_of_nonneg_right hc1' hbase.le) hlowScaled
  have hminHigh : C1*R^p.val*A0^q ≤ c2*base := hhighScaled
  have hτlow : c1*base ≤ τ := le_min hminLow1 hminLow2
  have hτhigh : τ ≤ c2*base := le_trans (min_le_right _ _) hminHigh
  refine ⟨hc1, hc2, hKc2, ?_, ?_⟩
  · simpa [c1, base, τ, H, q, mul_assoc] using hτlow
  · simpa [c2, base, τ, H, q, mul_assoc] using hτhigh

/-- Structural scalar choices in the exact source order: first the K
absorption, then the comparable-clock constants and enlarged K, then epsilon,
and finally the force coefficient. -/
private theorem exists_degenerate_scalar_choices {p : PParabolic.Exponent} (hp : 2 < p.val)
    (C1 C2 κ : ℝ) (hC1 : 0 < C1) (hC2 : 0 < C2) (hκ : 0 < κ) :
    ∃ K cf θ ε c0 c1 c2 : ℝ,
      1 < K ∧ 0 < cf ∧ θ ∈ Ioo 0 1 ∧ ε ∈ Ioo 0 1 ∧
      0 < c0 ∧ 0 < c1 ∧ 0 < c2 ∧ c0=(4*C2)⁻¹ ∧ ε<c0 ∧ θ=1-ε/2 ∧
      (C1/K)^(1/(p.val-2)) ≤ 1/4 ∧ K ≥ c2+2 ∧
      cf*K ≤ 1 ∧ cf*K ≤ ε/2 ∧
      κ*ε^(2-p.val)*(4:ℝ)^p.val ≥ K+c2 := by
  let c0 : ℝ := (4*C2)⁻¹
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  let c2 : ℝ := C1*(1/2:ℝ)^(2-p.val)
  have hc2 : 0 < c2 := by
    dsimp [c2]
    exact mul_pos hC1 (Real.rpow_pos_of_pos (by norm_num) _)
  have hexp : 0 < p.val-2 := by linarith
  let a : ℝ := (1/4:ℝ)^(p.val-2)
  have ha : 0 < a := by dsimp [a]; exact Real.rpow_pos_of_pos (by norm_num) _
  let K1 : ℝ := C1/a+1
  have hK1 : 0 < K1 := by dsimp [K1]; positivity
  have hK1need : C1/a ≤ K1 := by dsimp [K1]; linarith
  let K : ℝ := max K1 (c2+2)
  have hK : 0 < K := lt_of_lt_of_le hK1 (le_max_left _ _)
  have hKc2 : c2+2 ≤ K := le_max_right _ _
  have hKneed : C1/a ≤ K := le_trans hK1need (le_max_left _ _)
  have hratio : C1/K ≤ a := by
    apply (div_le_iff₀ hK).2
    calc
      C1 = a*(C1/a) := by field_simp [ne_of_gt ha]
      _ ≤ a*K := mul_le_mul_of_nonneg_left hKneed ha.le
  have hroot : a^(1/(p.val-2)) = 1/4 := by
    dsimp [a]
    rw [← Real.rpow_mul (by norm_num : 0 ≤ (1/4:ℝ))]
    have hpow : (p.val-2)*(1/(p.val-2))=1 := by
      field_simp [ne_of_gt hexp]
    rw [hpow, Real.rpow_one]
  have hKcorrection : (C1/K)^(1/(p.val-2)) ≤ 1/4 := by
    calc
      (C1/K)^(1/(p.val-2)) ≤ a^(1/(p.val-2)) :=
        Real.rpow_le_rpow (by positivity) hratio (by positivity)
      _ = 1/4 := hroot
  let Cthreshold : ℝ := (K+c2)/(κ*(4:ℝ)^p.val)
  have hden : 0 < κ*(4:ℝ)^p.val := by
    exact mul_pos hκ (Real.rpow_pos_of_pos (by norm_num) p.val)
  have hthreshold : 0 < Cthreshold := by
    dsimp [Cthreshold]
    positivity
  have hpowEventually : ∀ᶠ T : ℝ in atTop,
      Cthreshold ≤ T^(p.val-2) :=
    Filter.tendsto_atTop.1 (tendsto_rpow_atTop hexp) Cthreshold
  have hsizeEventually : ∀ᶠ T : ℝ in atTop,
      max (c0⁻¹) 1 + 1 ≤ T := Filter.eventually_ge_atTop _
  obtain ⟨T, hT⟩ := (hpowEventually.and hsizeEventually).exists
  have hTbound : max (c0⁻¹) 1 + 1 ≤ T := hT.2
  have hTpos : 0 < T := by
    have hmax : 1 ≤ max (c0⁻¹) 1 := le_max_right _ _
    linarith
  have hTc0 : c0⁻¹ < T := by
    have hle : c0⁻¹ ≤ max (c0⁻¹) 1 := le_max_left _ _
    linarith
  have hTone : 1 < T := by
    have hle : 1 ≤ max (c0⁻¹) 1 := le_max_right _ _
    linarith
  let ε : ℝ := T⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεc0 : ε < c0 := by
    dsimp [ε]
    have hcinv : 0 < c0⁻¹ := inv_pos.mpr hc0
    have h := (inv_lt_inv₀ hTpos hcinv).2 hTc0
    simpa only [inv_inv] using h
  have hεone : ε < 1 := by
    dsimp [ε]
    have h := (inv_lt_inv₀ hTpos zero_lt_one).2 hTone
    simpa using h
  have hεPower : ε^(2-p.val)=T^(p.val-2) := by
    have hinv : T⁻¹=T^((-1:ℝ)) := by
      rw [Real.rpow_neg hTpos.le (1:ℝ), Real.rpow_one]
    calc
      ε^(2-p.val) = (T⁻¹)^(2-p.val) := by dsimp [ε]
      _ = (T^((-1:ℝ)))^(2-p.val) := by rw [hinv]
      _ = T^((-1)*(2-p.val)) := by
        rw [← Real.rpow_mul hTpos.le (-1:ℝ) (2-p.val)]
      _ = T^(p.val-2) := by
        congr 1
        ring
  have hforce : K+c2 ≤ κ*ε^(2-p.val)*(4:ℝ)^p.val := by
    have hthresholdmul : Cthreshold*(κ*(4:ℝ)^p.val) ≤
        T^(p.val-2)*(κ*(4:ℝ)^p.val) :=
      mul_le_mul_of_nonneg_right hT.1 hden.le
    have hcancel : Cthreshold*(κ*(4:ℝ)^p.val)=K+c2 := by
      dsimp [Cthreshold]
      field_simp [ne_of_gt hden]
    rw [hεPower]
    calc
      K+c2 = Cthreshold*(κ*(4:ℝ)^p.val) := hcancel.symm
      _ ≤ T^(p.val-2)*(κ*(4:ℝ)^p.val) := hthresholdmul
      _ = κ*T^(p.val-2)*(4:ℝ)^p.val := by ring
  let θ : ℝ := 1-ε/2
  have hθ : θ ∈ Ioo 0 1 := by
    constructor
    · dsimp [θ]
      linarith
    · dsimp [θ]
      linarith
  let c1 : ℝ := min K (C1*2^(2-p.val))
  have hc1 : 0 < c1 := by
    dsimp [c1]
    exact lt_min hK (mul_pos hC1 (Real.rpow_pos_of_pos (by norm_num) _))
  let cf : ℝ := min (1/K) (ε/(2*K))
  have hcf : 0 < cf := by
    dsimp [cf]
    exact lt_min (by positivity) (by positivity)
  have hcfK1 : cf*K ≤ 1 := by
    dsimp [cf]
    calc
      min (1/K) (ε/(2*K))*K ≤ (1/K)*K :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hK.le
      _ = 1 := by field_simp
  have hcfKε : cf*K ≤ ε/2 := by
    dsimp [cf]
    calc
      min (1/K) (ε/(2*K))*K ≤ (ε/(2*K))*K :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hK.le
      _ = ε/2 := by field_simp
  refine ⟨K, cf, θ, ε, c0, c1, c2, ?_⟩
  refine ⟨?_, hcf, hθ, ⟨hε, hεone⟩, hc0, hc1, hc2, ?_, hεc0, ?_, hKcorrection,
    hKc2, hcfK1, hcfKε, ?_⟩
  · exact lt_trans (by norm_num : (1:ℝ) < 2) (lt_of_lt_of_le (by linarith [hc2]) hKc2)
  · rfl
  · rfl
  · exact hforce.ge

private theorem cylinderMeasure_eq_restrict {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = volume.restrict (D ×ˢ Ioo a b) := by
  rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, Measure.volume_eq_prod]

/-- A finite-cylinder raw energy carrier gives the corresponding raw carrier on
the open space-time set. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toRawHasEnergyOnOpen {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (D ×ˢ Ioo a b) u G := by
  have hmeasure := Wiener.LocalEnergy.Weak.cylinderMeasure_eq_restrict D a b
  refine ⟨?_, ?_, ?_⟩
  · rw [← hmeasure]
    exact hE.value_memLp.aestronglyMeasurable
  · rw [← hmeasure]
    exact hE.gradient_memLp.aestronglyMeasurable
  · intro U hU hcU c d hcd hUD
    by_cases hUne : U.Nonempty
    · obtain ⟨x, hx⟩ := hUne
      have hspace : U ⊆ D := by
        intro y hy
        have ht : (c + d) / 2 ∈ Icc c d := by constructor <;> linarith
        have hpair : (y, (c+d)/2) ∈ closure U ×ˢ Icc c d :=
          ⟨subset_closure hy, ht⟩
        exact (hUD hpair).1
      have htime : Ioo c d ⊆ Ioo a b := by
        intro t ht
        have hpair : (x, t) ∈ closure U ×ˢ Icc c d :=
          ⟨subset_closure hx, ⟨ht.1.le, ht.2.le⟩⟩
        exact (hUD hpair).2
      exact (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hE) hspace htime)
    · have hUempty : U = ∅ := Set.not_nonempty_iff_eq_empty.mp hUne
      subst U
      constructor
      · simp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
      · simp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure]
      · filter_upwards [] with t
        intro i
        simp [PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn]

private theorem rawEnergy_timeAffine {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (c F s : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun z => c + F * (z.2 - s)) (fun _ => 0) := by
  have hmeas : AEStronglyMeasurable
      (fun z : PParabolic.Space n × ℝ => c + F * (z.2 - s)) (volume.restrict U) := by
    exact (continuous_const.add (continuous_const.mul
      (continuous_snd.sub continuous_const))).aestronglyMeasurable
  refine ⟨hmeas, aestronglyMeasurable_const, ?_⟩
  intro D hD hcD a b hab hDU
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr
    (hcD.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let q : PParabolic.Space n × ℝ → ℝ := fun z => c + F * (z.2 - s)
  have hqmeas : AEStronglyMeasurable q μ := by
    exact (continuous_const.add (continuous_const.mul
      (continuous_snd.sub continuous_const))).aestronglyMeasurable
  have htimeBound (t : ℝ) (ht : t ∈ Ioo a b) :
      |t-s| ≤ |a| + |b| + |s| := by
    have htab : |t| ≤ max |a| |b| := by
      apply abs_le.mpr
      constructor
      · have ha' : -|a| ≤ a := neg_abs_le a
        exact (le_trans (neg_le_neg (le_max_left |a| |b|)) (le_trans ha' ht.1.le))
      · exact le_trans ht.2.le (le_trans (le_abs_self b) (le_max_right |a| |b|))
    calc
      |t-s| ≤ |t| + |s| := abs_sub t s
      _ ≤ max |a| |b| + |s| := add_le_add htab (le_refl _)
      _ ≤ |a| + |b| + |s| := by
        have hmax : max |a| |b| ≤ |a| + |b| := max_le_iff.mpr
          ⟨le_add_of_nonneg_right (abs_nonneg b), le_add_of_nonneg_left (abs_nonneg a)⟩
        linarith
  have hqbound : ∀ᵐ z ∂μ,
      ‖q z‖ ≤ |c| + |F| * (|a| + |b| + |s|) := by
    have hmem : ∀ᵐ z ∂μ, z ∈ D ×ˢ Ioo a b := by
      simpa only [μ, cylinderMeasure_eq_restrict] using
        (ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo))
    filter_upwards [hmem]
      with z hz
    have hq := htimeBound z.2 hz.2
    rw [Real.norm_eq_abs]
    calc
      |c + F * (z.2-s)| ≤ |c| + |F * (z.2-s)| := abs_add_le _ _
      _ = |c| + |F| * |z.2-s| := by rw [abs_mul]
      _ ≤ |c| + |F| * (|a| + |b| + |s|) := by gcongr
  have hqmem : MemLp q p.q μ := MemLp.of_bound hqmeas _ hqbound
  refine ⟨hqmem, MemLp.zero, ?_⟩
  filter_upwards [] with t
  change PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => c + F * (t-s)) (fun _ _ => 0)
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D (c + F * (t-s))

private theorem testTimeDerivative_time_mul {n : ℕ}
    {φ : PParabolic.Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (s : ℝ) :
    ∀ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => φ y * (y.2-s)) z =
      φ z + PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * (z.2-s) := by
  intro ⟨x,t⟩
  let ψ : PParabolic.Space n × ℝ → ℝ := fun y => φ y * (y.2-s)
  have hψ : ContDiff ℝ 1 ψ := hφ.mul (contDiff_snd.sub contDiff_const)
  have hφtime := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasDerivAt_timeSection hφ x t
  have htime := (hasDerivAt_id t).sub_const s
  have hprod := (hφtime.mul htime).deriv
  have hψtime := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.hasDerivAt_timeSection hψ x t
  calc
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ (x,t) = deriv (fun r => φ (x,r) * (r-s)) t :=
      hψtime.deriv.symm
    _ = PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t) * (t-s) + φ (x,t) := by
      have hmul : (fun r : ℝ => φ (x,r) * (r-s)) =
          (fun r => φ (x,r)) * (fun r => id r-s) := by
        funext r
        rfl
      rw [hmul]
      simpa only [id_eq, mul_one] using hprod
    _ = φ (x,t) + PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ (x,t) * (t-s) := by ring

private theorem integrable_timeCoordinate_testDerivative_global {n : ℕ}
    {φ : PParabolic.Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (s : ℝ) : Integrable (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * (z.2-s)) volume := by
  have hderC : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) := PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative hφ
  have hcder : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ) := hcφ.fderiv_apply ℝ (0,1)
  have htimeC : Continuous (fun z : PParabolic.Space n × ℝ => z.2-s) :=
    continuous_snd.sub continuous_const
  have hprodC : Continuous (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * (z.2-s)) :=
    hderC.mul htimeC
  have hprodCompact : HasCompactSupport
      (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * (z.2-s)) := by
    apply HasCompactSupport.intro hcφ.isCompact
    intro z hz
    have hfd := fderiv_of_notMem_tsupport ℝ hz
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hfd, zero_apply, zero_mul]
  exact hprodC.integrable_of_hasCompactSupport hprodCompact

private theorem integral_timeCoordinate_testDerivative_global {n : ℕ}
    {φ : PParabolic.Space n × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ)
    (s : ℝ) :
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * (z.2-s) ∂volume) = -(∫ z, φ z ∂volume) := by
  let ψ : PParabolic.Space n × ℝ → ℝ := fun z => φ z * (z.2-s)
  have hψ : ContDiff ℝ 1 ψ := hφ.mul (contDiff_snd.sub contDiff_const)
  have hcψ : HasCompactSupport ψ := by
    apply HasCompactSupport.intro hcφ.isCompact
    intro z hz
    have hzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    simp [ψ, hzero]
  have hψzero : (∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z ∂volume) = 0 :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.integral_testTimeDerivative_eq_zero hψ hcψ
  have hφI : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hcφ
  have htermI : Integrable (fun z => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * (z.2-s)) volume :=
    integrable_timeCoordinate_testDerivative_global hφ hcφ s
  have htotal : (∫ z, φ z ∂volume) +
      ∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * (z.2-s) ∂volume = 0 := by
    calc
      _ = ∫ z, φ z + PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ z * (z.2-s) ∂volume :=
        (integral_add hφI htermI).symm
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ z ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with z
        exact (testTimeDerivative_time_mul hφ s z).symm
      _ = 0 := hψzero
  apply eq_neg_of_add_eq_zero_left
  simpa only [add_comm] using htotal

private theorem integral_timeCoordinate_testDerivative {n : ℕ}
    {D : Set (PParabolic.Space n)} {a b : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b)) (s : ℝ) :
    (∫ z in D ×ˢ Ioo a b,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * (z.2-s) ∂volume) =
        -(∫ z in D ×ˢ Ioo a b, φ.val z ∂volume) := by
  have hφ : ContDiff ℝ 1 φ.val := φ.property.1.of_le (by norm_num)
  have hcoord : ∫ z in D ×ˢ Ioo a b,
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * (z.2-s) ∂volume =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * (z.2-s) ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hnot : z ∉ tsupport φ.val := fun hs => hz (φ.property.2.2 hs)
    have hfd := fderiv_of_notMem_tsupport ℝ hnot
    simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hfd, zero_apply, zero_mul]
  have hφcorr : ∫ z in D ×ˢ Ioo a b, φ.val z ∂volume = ∫ z, φ.val z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hnot : z ∉ tsupport φ.val := fun hs => hz (φ.property.2.2 hs)
    exact image_eq_zero_of_notMem_tsupport hnot
  rw [hcoord, hφcorr]
  exact integral_timeCoordinate_testDerivative_global hφ φ.property.2.1 s

private theorem integral_affine_test_timeDerivative {n : ℕ}
    {D : Set (PParabolic.Space n)} {a b : ℝ}
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b)) (c d s : ℝ) :
    (∫ z in D ×ˢ Ioo a b,
      (c + d * (z.2-s)) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume) =
        -d * ∫ z in D ×ˢ Ioo a b, φ.val z ∂volume := by
  have hφ : ContDiff ℝ 1 φ.val := φ.property.1.of_le (by norm_num)
  have hderC : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative hφ
  have hcder : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) :=
    φ.property.2.1.fderiv_apply ℝ (0,1)
  have hconstI : Integrable (fun z => c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) volume :=
    (hderC.integrable_of_hasCompactSupport hcder).const_mul c
  have hlinearI : Integrable
      (fun z => d * (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * (z.2-s))) volume :=
    (integrable_timeCoordinate_testDerivative_global hφ φ.property.2.1 s).const_mul d
  have hdecomp : (fun z => (c+d*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) =
      fun z => c*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
        d*(PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z*(z.2-s)) := by
    funext z
    ring
  have hconstQ : (∫ z in D ×ˢ Ioo a b,
      c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume) = 0 := by
    have hconstSupport : ∫ z in D ×ˢ Ioo a b,
        c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume =
        ∫ z, c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      have hnot : z ∉ tsupport φ.val := fun hs => hz (φ.property.2.2 hs)
      have hfd := fderiv_of_notMem_tsupport ℝ hnot
      simp only [PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative, hfd, zero_apply, mul_zero]
    rw [hconstSupport, integral_const_mul,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.integral_testTimeDerivative_eq_zero hφ φ.property.2.1, mul_zero]
  calc
    _ = ∫ z in D ×ˢ Ioo a b,
        c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z + d * (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * (z.2-s))
        ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      exact congrFun hdecomp z
    _ = (∫ z in D ×ˢ Ioo a b, c * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z ∂volume) +
        ∫ z in D ×ˢ Ioo a b,
          d * (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z * (z.2-s)) ∂volume := by
      exact integral_add
        (hconstI.mono_measure Measure.restrict_le_self)
        (hlinearI.mono_measure Measure.restrict_le_self)
    _ = -d * ∫ z in D ×ˢ Ioo a b, φ.val z ∂volume := by
      rw [hconstQ, integral_const_mul,
        integral_timeCoordinate_testDerivative φ s]
      ring

/-- The forced equation's two source-literal affine transforms are raw weak
supersolutions. Their energy carriers and test equations are transferred from
the original raw data; neither Harnack nor persistence is assumed here. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_affine_raw_supersolutions {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {s H : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} {f : PParabolic.Space n × ℝ → ℝ}
    (_hH : 0 < H) (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D s (s+H) u G)
    (m M F : ℝ)
    (hf : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo s (s+H)), |f z| ≤ F)
    (hEq : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo s (s+H)),
      Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val) (volume.restrict (D ×ˢ Ioo s (s+H))) ∧
      Integrable (fun z => f z * φ.val z) (volume.restrict (D ×ˢ Ioo s (s+H))) ∧
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H))) =
        ∫ z, f z * φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H))) :
    PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo s (s+H))
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) G ∧
    PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo s (s+H))
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s) (fun z => -G z) := by
  have hraw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (D ×ˢ Ioo s (s+H)) u G :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toRawHasEnergyOnOpen (hE := hE))
  have hshiftBase : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (D ×ˢ Ioo s (s+H))
      (fun z => m - F*(z.2-s)) (fun _ => 0) :=
    by simpa only [sub_eq_add_neg, neg_mul] using
      (Wiener.LocalEnergy.Weak.rawEnergy_timeAffine (p := p) (U := D ×ˢ Ioo s (s+H)) m (-F) s)
  have hcompBase : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (D ×ˢ Ioo s (s+H))
      (fun z => M + F*(z.2-s)) (fun _ => 0) :=
    Wiener.LocalEnergy.Weak.rawEnergy_timeAffine M F s
  have hshiftE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (D ×ˢ Ioo s (s+H))
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) G := by
    convert hraw.sub hshiftBase using 1
    all_goals
      ext z
      simp [PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift]
      all_goals ring
  have hcompE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (D ×ˢ Ioo s (s+H))
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s) (fun z => -G z) := by
    convert hcompBase.sub hraw using 1
    all_goals
      ext z
      simp [PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement]
      all_goals ring
  have hcorrI (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo s (s+H))) (c d : ℝ) :
      Integrable (fun z => (c+d*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
        (volume.restrict (D ×ˢ Ioo s (s+H))) := by
    have hφ : ContDiff ℝ 1 φ.val := φ.property.1.of_le (by simp)
    have hDφ : Continuous (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.continuous_timeDerivative hφ
    have hcDφ : HasCompactSupport (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) :=
      φ.property.2.1.fderiv_apply ℝ (0,1)
    have hconst : Integrable (fun z => c*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) volume :=
      (hDφ.integrable_of_hasCompactSupport hcDφ).const_mul c
    have hlinear : Integrable
        (fun z => d*(PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z*(z.2-s))) volume :=
      (Wiener.LocalEnergy.Weak.integrable_timeCoordinate_testDerivative_global hφ φ.property.2.1 s).const_mul d
    have hdecomp : (fun z => (c+d*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) =
        fun z => c*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z +
          d*(PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z*(z.2-s)) := by
      funext z
      ring
    have hglob : Integrable (fun z => (c+d*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) volume := by
      rw [hdecomp]
      exact hconst.add hlinear
    exact hglob.mono_measure Measure.restrict_le_self
  have hφI (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo s (s+H))) :
      Integrable φ.val (volume.restrict (D ×ˢ Ioo s (s+H))) := by
    have hglob : Integrable φ.val volume :=
      φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1
    exact hglob.mono_measure Measure.restrict_le_self
  have hshiftWeak (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo s (s+H))) :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) G φ.val z
        ∂volume.restrict (D ×ˢ Ioo s (s+H))) =
      ∫ z, (f z + F) * φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
    have hpoint : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) G φ.val =
        fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z + (m-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
      funext z
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift]
      ring
    have hIcorr := hcorrI φ m (-F)
    have hIcorr : Integrable (fun z => (m-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
        (volume.restrict (D ×ˢ Ioo s (s+H))) := by
      have hsum : (fun z => (m-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) =
          (fun z => (m+(-F)*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) := by
        funext z
        ring
      rw [hsum]
      exact hcorrI φ m (-F)
    have hshiftCorr :
        (∫ z, (m-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
          ∂volume.restrict (D ×ˢ Ioo s (s+H))) =
          F * ∫ z, φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
      calc
        _ = ∫ z, (m+(-F)*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
            ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
          apply integral_congr_ae
          filter_upwards [] with z
          ring
        _ = -(-F) * ∫ z, φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) :=
          Wiener.LocalEnergy.Weak.integral_affine_test_timeDerivative φ m (-F) s
        _ = F * ∫ z, φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by ring
    have hpointAE :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineShift u m F s) G φ.val =ᵐ[
          volume.restrict (D ×ˢ Ioo s (s+H))]
          fun z => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z +
            (m-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
      exact Eventually.of_forall (fun z => congrFun hpoint z)
    calc
      _ = ∫ z, (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z +
          (m-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
            ∂volume.restrict (D ×ˢ Ioo s (s+H)) := integral_congr_ae hpointAE
      _ = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) +
          ∫ z, (m-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
            ∂volume.restrict (D ×ˢ Ioo s (s+H)) := integral_add (hEq φ).1 hIcorr
      _ = ∫ z, f z*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) +
          F * ∫ z, φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
        rw [(hEq φ).2.2, hshiftCorr]
      _ = ∫ z, (f z+F)*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
        calc
          _ = ∫ z, f z*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) +
              ∫ z, F*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
            rw [integral_const_mul]
          _ = ∫ z, f z*φ.val z + F*φ.val z
              ∂volume.restrict (D ×ˢ Ioo s (s+H)) :=
            (integral_add (hEq φ).2.1 ((hφI φ).const_mul F)).symm
          _ = ∫ z, (f z+F)*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
            apply integral_congr_ae
            filter_upwards [] with z
            ring
  have hcompWeak (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo s (s+H))) :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s)
          (fun z => -G z) φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H))) =
      ∫ z, (F-f z) * φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
    have hpoint : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s)
        (fun z => -G z) φ.val =
        fun z => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z + (-M-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
      funext z
      simp [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand, PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement, PParabolic.Equation.Internal.Evolution.pFlux_neg,
        inner_neg_left]
      ring
    have hIcorr : Integrable (fun z => (-M-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
        (volume.restrict (D ×ˢ Ioo s (s+H))) := by
      have hsum : (fun z => (-M-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) =
          (fun z => (-M+(-F)*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) := by
        funext z
        ring
      rw [hsum]
      exact hcorrI φ (-M) (-F)
    have hcompCorr :
        (∫ z, (-M-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
          ∂volume.restrict (D ×ˢ Ioo s (s+H))) =
          F * ∫ z, φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
      calc
        _ = ∫ z, (-M+(-F)*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
            ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
          apply integral_congr_ae
          filter_upwards [] with z
          ring
        _ = -(-F) * ∫ z, φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) :=
          Wiener.LocalEnergy.Weak.integral_affine_test_timeDerivative φ (-M) (-F) s
        _ = F * ∫ z, φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by ring
    have hpointAE :
        PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerateAffineComplement u M F s) (fun z => -G z) φ.val =ᵐ[
          volume.restrict (D ×ˢ Ioo s (s+H))]
          fun z => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z +
            (-M-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z := by
      exact Eventually.of_forall (fun z => congrFun hpoint z)
    calc
      _ = ∫ z, (-PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z +
          (-M-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
            ∂volume.restrict (D ×ˢ Ioo s (s+H)) := integral_congr_ae hpointAE
      _ = ∫ z, -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z
          ∂volume.restrict (D ×ˢ Ioo s (s+H)) +
          ∫ z, (-M-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
            ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
        exact integral_add ((hEq φ).1.neg) hIcorr
      _ = -(∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z
          ∂volume.restrict (D ×ˢ Ioo s (s+H))) +
          ∫ z, (-M-F*(z.2-s))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
            ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by rw [integral_neg]
      _ = ∫ z, (F-f z)*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
        calc
          _ = -(∫ z, f z*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H))) +
              F * ∫ z, φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
            rw [(hEq φ).2.2, hcompCorr]
          _ = ∫ z, F*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) -
              ∫ z, f z*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
            rw [integral_const_mul]
            ring
          _ = ∫ z, F*φ.val z - f z*φ.val z
              ∂volume.restrict (D ×ˢ Ioo s (s+H)) :=
            (integral_sub ((hφI φ).const_mul F) (hEq φ).2.1).symm
          _ = ∫ z, (F-f z)*φ.val z ∂volume.restrict (D ×ˢ Ioo s (s+H)) := by
            apply integral_congr_ae
            filter_upwards [] with z
            ring
  refine ⟨⟨hshiftE, ?_⟩, ⟨hcompE, ?_⟩⟩
  · intro φ hφ
    rw [hshiftWeak]
    apply integral_nonneg_of_ae
    filter_upwards [hf] with z hz
    exact mul_nonneg (by have := (abs_le.mp hz).1; linarith) (hφ z)
  · intro φ hφ
    rw [hcompWeak]
    apply integral_nonneg_of_ae
    filter_upwards [hf] with z hz
    exact mul_nonneg (by have := (abs_le.mp hz).2; linarith) (hφ z)

/-! The lemmas below establish the forcing subtraction estimate, the fixed-top
clock identity, the receiver-cylinder cover, and the assembly of the lower and
upper improved-width bounds. -/

/-- Subtracting the affine forcing after the source persistence interval gives
its stated lower improvement on the source receiver cylinder. -/
private theorem degenerate_force_subtraction_lower {n : ℕ} {B : Set (PParabolic.Space n)}
    {u v : PParabolic.Space n × ℝ → ℝ} {s top bottom H m ε ω F : ℝ}
    (hB : IsOpen B) (hsb : s ≤ bottom) (htop : top-s ≤ H)
    (hF : 0 ≤ F) (hFH : F*H ≤ ε*ω/2)
    (hform : ∀ z, v z = u z-m+F*(z.2-s))
    (hplateau : ∀ᵐ z ∂volume.restrict (B ×ˢ Ioo s top), ε*ω ≤ v z) :
    ∀ᵐ z ∂volume.restrict (B ×ˢ Ioo bottom top), m+ε*ω/2 ≤ u z := by
  have hsub : B ×ˢ Ioo bottom top ⊆ B ×ˢ Ioo s top := by
    rintro ⟨x,t⟩ ⟨hx, hbt, htt⟩
    exact ⟨hx, lt_of_le_of_lt hsb hbt, htt⟩
  have hplateau' : ∀ᵐ z ∂volume.restrict (B ×ˢ Ioo bottom top), ε*ω ≤ v z :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hplateau
  have hmem : ∀ᵐ z ∂volume.restrict (B ×ˢ Ioo bottom top),
      z ∈ B ×ˢ Ioo bottom top :=
    ae_restrict_mem (hB.measurableSet.prod measurableSet_Ioo)
  filter_upwards [hplateau', hmem] with z hv hz
  have hts : 0 ≤ z.2-s := by
    rcases hz.2 with ⟨hleft, _⟩
    linarith
  have htH : z.2-s ≤ H := by
    rcases hz.2 with ⟨_, hright⟩
    linarith
  have hforce : F*(z.2-s) ≤ ε*ω/2 := by
    calc
      F*(z.2-s) ≤ F*H := mul_le_mul_of_nonneg_left htH hF
      _ ≤ ε*ω/2 := hFH
  rw [hform z] at hv
  linarith

/-- The complement branch has the symmetric upper forcing subtraction. -/
private theorem degenerate_force_subtraction_upper {n : ℕ} {B : Set (PParabolic.Space n)}
    {u v : PParabolic.Space n × ℝ → ℝ} {s top bottom H M ε ω F : ℝ}
    (hB : IsOpen B) (hsb : s ≤ bottom) (htop : top-s ≤ H)
    (hF : 0 ≤ F) (hFH : F*H ≤ ε*ω/2)
    (hform : ∀ z, v z = M-u z+F*(z.2-s))
    (hplateau : ∀ᵐ z ∂volume.restrict (B ×ˢ Ioo s top), ε*ω ≤ v z) :
    ∀ᵐ z ∂volume.restrict (B ×ˢ Ioo bottom top), u z ≤ M-ε*ω/2 := by
  have hsub : B ×ˢ Ioo bottom top ⊆ B ×ˢ Ioo s top := by
    rintro ⟨x,t⟩ ⟨hx, hbt, htt⟩
    exact ⟨hx, lt_of_le_of_lt hsb hbt, htt⟩
  have hplateau' : ∀ᵐ z ∂volume.restrict (B ×ˢ Ioo bottom top), ε*ω ≤ v z :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hplateau
  have hmem : ∀ᵐ z ∂volume.restrict (B ×ˢ Ioo bottom top),
      z ∈ B ×ˢ Ioo bottom top :=
    ae_restrict_mem (hB.measurableSet.prod measurableSet_Ioo)
  filter_upwards [hplateau', hmem] with z hv hz
  have hts : 0 ≤ z.2-s := by
    rcases hz.2 with ⟨hleft, _⟩
    linarith
  have htH : z.2-s ≤ H := by
    rcases hz.2 with ⟨_, hright⟩
    linarith
  have hforce : F*(z.2-s) ≤ ε*ω/2 := by
    calc
      F*(z.2-s) ≤ F*H := mul_le_mul_of_nonneg_left htH hF
      _ ≤ ε*ω/2 := hFH
  rw [hform z] at hv
  linarith

/-- The source's shrinking-radius formula keeps the top time fixed exactly. -/
private theorem degenerate_arbitrary_bottom_fixed_top_clock {p : PParabolic.Exponent}
    {t0 tδ top K ω Rpow rpowδ : ℝ}
    (hK : 0 < K) (hω : 0 < ω)
    (hTop : top = t0+K*ω^(2-p.val)*Rpow)
    (hRadius : rpowδ = Rpow-(tδ-t0)/(K*ω^(2-p.val))) :
    tδ+K*ω^(2-p.val)*rpowδ = top := by
  rw [hRadius, hTop]
  have hclock : K*ω^(2-p.val) ≠ 0 := by
    exact ne_of_gt (mul_pos hK (Real.rpow_pos_of_pos hω _))
  field_simp [hclock]
  ring

/-- At each exhaustion stage, the smaller receiver is contained in the
fixed-top receiver of the original radius. -/
private theorem degenerate_fixed_top_receiver_subset {n : ℕ} (x0 : PParabolic.Space n)
    {r R q lam top : ℝ} (hr : r ≤ R) (hp : r^q ≤ R^q) (hlam : 0 ≤ lam) :
    {z : PParabolic.Space n × ℝ | PParabolic.spatialLength (z.1-x0) < 2*r ∧
      z.2 ∈ Ioo (top-lam*r^q) top} ⊆
    {z : PParabolic.Space n × ℝ | PParabolic.spatialLength (z.1-x0) < 2*R ∧
      z.2 ∈ Ioo (top-lam*R^q) top} := by
  intro z hz
  rcases hz with ⟨hx, ht⟩
  have hbottom : top-lam*R^q ≤ top-lam*r^q := by
    nlinarith [mul_le_mul_of_nonneg_left hp hlam]
  exact ⟨lt_of_lt_of_le hx (by nlinarith [hr]),
    ⟨lt_of_le_of_lt hbottom ht.1, ht.2⟩⟩

/-- The open fixed-top receiver is the union of the exhausted receiver
cylinders whenever the radii and their intrinsic powers converge to the target radius. -/
private theorem degenerate_fixed_top_receivers_cover_point {n : ℕ} (x0 : PParabolic.Space n)
    {R q lam top : ℝ} (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 R))
    (hp : Tendsto (fun k => r k^q) atTop (𝓝 (R^q)))
    {x : PParabolic.Space n} {t : ℝ}
    (hx : PParabolic.spatialLength (x-x0) < 2*R)
    (ht : top-lam*R^q < t ∧ t < top) :
    ∃ k : ℕ, PParabolic.spatialLength (x-x0) < 2*r k ∧
      t ∈ Ioo (top-lam*r k^q) top := by
  have hr2 : Tendsto (fun k => 2*r k) atTop (𝓝 (2*R)) := by
    simpa using tendsto_const_nhds.mul hr
  have hclock : Tendsto (fun k => top-lam*(r k^q)) atTop
      (𝓝 (top-lam*R^q)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hp)
  have hspaceEvent : ∀ᶠ k : ℕ in atTop, PParabolic.spatialLength (x-x0) < 2*r k :=
    hr2.eventually (Ioi_mem_nhds hx)
  have htimeEvent : ∀ᶠ k : ℕ in atTop, top-lam*(r k^q) < t :=
    hclock.eventually (Iio_mem_nhds ht.1)
  obtain ⟨k, hspace, htime⟩ := hspaceEvent.and htimeEvent |>.exists
  exact ⟨k, hspace, htime, ht.2⟩

/-- The one-sided improvements from the two source alternatives give the
exact reduced oscillation width, retaining the original outer bound. -/
private theorem degenerate_forced_inner_oscillation_output {n : ℕ} {B : Set (PParabolic.Space n)}
    {u : PParabolic.Space n × ℝ → ℝ} {s top m M ω ε θ : ℝ}
    (hgap : M-m=ω) (hθ : θ=1-ε/2) (hεω : 0 ≤ ε*ω)
    (houter : ∀ᵐ z ∂volume.restrict (B ×ˢ Ioo s top), m ≤ u z ∧ u z ≤ M)
    (hbranch : (∀ᵐ z ∂volume.restrict (B ×ˢ Ioo s top),
        m+ε*ω/2 ≤ u z) ∨
      (∀ᵐ z ∂volume.restrict (B ×ˢ Ioo s top), u z ≤ M-ε*ω/2)) :
    ∃ m' M' : ℝ, m ≤ m' ∧ M' ≤ M ∧ M'-m'=θ*ω ∧
      (∀ᵐ z ∂volume.restrict (B ×ˢ Ioo s top), m' ≤ u z ∧ u z ≤ M') := by
  rcases hbranch with hlo | hup
  · have hwidth : M-(m+ε*ω/2)=θ*ω := by
      calc
        M-(m+ε*ω/2) = (M-m)-ε*ω/2 := by ring
        _ = ω-ε*ω/2 := by rw [hgap]
        _ = (1-ε/2)*ω := by ring
        _ = θ*ω := by rw [hθ]
    refine ⟨m+ε*ω/2, M, ?_, le_rfl, hwidth, ?_⟩
    · linarith
    · filter_upwards [hlo, houter] with z hz ho
      exact ⟨hz, ho.2⟩
  · have hwidth : (M-ε*ω/2)-m=θ*ω := by
      calc
        (M-ε*ω/2)-m = (M-m)-ε*ω/2 := by ring
        _ = ω-ε*ω/2 := by rw [hgap]
        _ = (1-ε/2)*ω := by ring
        _ = θ*ω := by rw [hθ]
    refine ⟨m, M-ε*ω/2, le_rfl, ?_, hwidth, ?_⟩
    · linarith
    · filter_upwards [houter, hup] with z ho hz
      exact ⟨ho.1, hz⟩

end Wiener.LocalEnergy.Weak

/-! These lemmas transfer the good-slice order bound and combine the
fixed-top estimate over arbitrary lower endpoints using singular exhaustion. -/

namespace Wiener.LocalEnergy.Weak

/-- A Harnack good slice above `c0 * omega` is above the selected persistent
level `epsilon * omega` on the same open spatial ball. -/
private theorem degenerate_good_slice_subthreshold {n : ℕ} (hn : 2 ≤ n) (x0 : PParabolic.Space n)
    (R t c0 ε ω : ℝ) (hω : 0 < ω) (hε : ε < c0)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hgood : ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R)),
      c0*ω ≤ v (x,t)) :
    ∀ᵐ x ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (4*R)),
      ε*ω ≤ v (x,t) := by
  have _hn : 2 ≤ n := hn
  have hcoeff : ε*ω ≤ c0*ω := (mul_le_mul_of_nonneg_right hε.le hω.le)
  filter_upwards [hgood] with x hx
  exact hcoeff.trans hx

/-- The receiver cylinders at fixed top time exhaust the full open receiver.
The only limiting data are the source radius and its intrinsic `q`-power; the
almost-everywhere conclusion follows by a countable-union argument. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.degenerate_fixed_top_receiver_ae_of_exhaustion {n : ℕ} (hn : 2 ≤ n)
    (x0 : PParabolic.Space n) {R q lam top : ℝ} (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 R))
    (hp : Tendsto (fun k => r k^q) atTop (𝓝 (R^q)))
    (P : PParabolic.Space n × ℝ → Prop)
    (hP : ∀ k : ℕ, ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (2*r k) ×ˢ
        Ioo (top-lam*r k^q) top), P z) :
    ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (2*R) ×ˢ
        Ioo (top-lam*R^q) top), P z := by
  have _hn : 2 ≤ n := hn
  let receivers : ℕ → Set (PParabolic.Space n × ℝ) := fun k =>
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (2*r k) ×ˢ Ioo (top-lam*r k^q) top
  let target : Set (PParabolic.Space n × ℝ) :=
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (2*R) ×ˢ Ioo (top-lam*R^q) top
  have hmeas : ∀ k, MeasurableSet (receivers k) := by
    intro k
    exact (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall x0 (2*r k)).measurableSet.prod
      measurableSet_Ioo
  have hcover : target ⊆ ⋃ k, receivers k := by
    intro z hz
    rcases hz with ⟨hzx,hzt⟩
    have hx : PParabolic.spatialLength (z.1-x0) < 2*R := by
      change z.1 ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (2*R) at hzx
      exact hzx
    have ht : top-lam*R^q < z.2 ∧ z.2 < top := hzt
    obtain ⟨k,hxk,htk⟩ := Wiener.LocalEnergy.Weak.degenerate_fixed_top_receivers_cover_point
      (n := n) x0 (R := R) (q := q) (lam := lam) (top := top) r hr hp hx ht
    apply mem_iUnion.mpr
    refine ⟨k,?_⟩
    change z.1 ∈ PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (2*r k) ∧
      z.2 ∈ Ioo (top-lam*r k^q) top
    exact ⟨hxk,htk⟩
  have hUnion := PParabolic.Regularity.Internal.LocalEnergy.ae_on_iUnion_of_ae_each
    (μ := volume) receivers hmeas P hP
  exact ae_mono (Measure.restrict_mono hcover le_rfl) hUnion

end Wiener.LocalEnergy.Weak


namespace Wiener.LocalEnergy.Weak

/-- The source persistence clock reaches the fixed top after the epsilon
choice. This is the scalar comparison needed before restricting the persisted
plateau to the final intrinsic receiver. -/
private theorem degenerate_persistence_clock_reaches_top {p : PParabolic.Exponent}
    {t0 s top K κ ε ω R : ℝ}
    (hε : 0 < ε) (hω : 0 < ω) (hR : 0 < R)
    (htop : top = t0+K*ω^(2-p.val)*R^p.val)
    (hchoice : K ≤ κ*ε^(2-p.val)*(4:ℝ)^p.val)
    (hs : t0 ≤ s) :
    top ≤ s+κ*(ε*ω)^(2-p.val)*(4*R)^p.val := by
  let base : ℝ := ω^(2-p.val)*R^p.val
  have hbase : 0 ≤ base := by
    dsimp [base]
    exact mul_nonneg (Real.rpow_nonneg hω.le _) (Real.rpow_nonneg hR.le _)
  have hscale : κ*(ε*ω)^(2-p.val)*(4*R)^p.val =
      (κ*ε^(2-p.val)*(4:ℝ)^p.val)*base := by
    dsimp [base]
    rw [Real.mul_rpow hε.le hω.le,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hR.le]
    ring
  have hduration : K*base ≤ κ*(ε*ω)^(2-p.val)*(4*R)^p.val := by
    rw [hscale]
    exact mul_le_mul_of_nonneg_right hchoice hbase
  rw [htop]
  nlinarith [hduration, hs]

end Wiener.LocalEnergy.Weak
