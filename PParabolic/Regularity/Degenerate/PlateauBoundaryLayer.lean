/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.RawOpen
public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
public import PParabolic.Analysis.Geometry.EuclideanBall
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Prod
import PParabolic.Existence.Rothe.Variational.GelfandEulerEstimate
import PParabolic.FunctionSpaces.TimeDependent.HPathJointRepresentatives
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import PParabolic.Equation.Evolution.CellReaction
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Degenerate

@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth (p K b s t : ℝ) : ℝ :=
  (K*b^(p-2)*(t-s))^(1/p)
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile (p z : ℝ) : ℝ :=
  (1-z^2)^((p-1)/(p-2))
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope (p z : ℝ) : ℝ :=
  2*((p-1)/(p-2))*z*(1-z^2)^((p-1)/(p-2)-1)
/-- Exactly the closed spatial ball and the positive source lifetime, including
width=R/2. Parameter validity is part of the source carrier, not a fallback. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerDomain {n : ℕ} (p K b s R : ℝ) : Set (PParabolic.Space n × ℝ) :=
  {y | 2 < p ∧ 0 < K ∧ 0 < b ∧ 0 < R ∧ PParabolic.spatialLength y.1 ≤ R ∧
    s < y.2 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s y.2 ≤ R/2}
/-- Literal moving profile on its entire source carrier; the lateral value is
included by z=0. There is no off-carrier ambient value in this definition. -/
@[expose] def _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayer {n : ℕ} (p K b s R : ℝ)
    (y : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerDomain (n := n) p K b s R) : ℝ :=
  if R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s y.val.2 < PParabolic.spatialLength y.val.1 then
    b*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p ((R-PParabolic.spatialLength y.val.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s y.val.2)
  else 0

/-- Positivity of the literal width inside its positive-time carrier. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos {p K b s t : ℝ} (hK : 0 < K) (hb : 0 < b) (ht : s < t) :
    0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s t :=
  Real.rpow_pos_of_pos (mul_pos (mul_pos hK (Real.rpow_pos_of_pos hb _)) (sub_pos.mpr ht)) _

/-- The lifetime includes precisely the endpoint where the front width is R/2. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_layer_lifetime {p K b R : ℝ} (hp : 0 < p)
    (hK : 0 < K) (hb : 0 < b) (hR : 0 < R) (s : ℝ) :
    let S := s+(R/2)^p/(K*b^(p-2))
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s S = R/2 ∧
      ∀ t : ℝ, s < t → (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s t ≤ R/2 ↔ t ≤ S) := by
  let c := K*b^(p-2)
  have hc : 0 < c := mul_pos hK (Real.rpow_pos_of_pos hb _)
  have hr : 0 < R/2 := by positivity
  dsimp only
  constructor
  · unfold PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne', one_div,
      Real.rpow_rpow_inv hr.le hp.ne']
  · intro t ht
    unfold PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth
    rw [one_div, Real.rpow_inv_le_iff_of_pos (mul_nonneg hc.le (sub_pos.mpr ht).le) hr.le hp]
    exact ⟨fun h => by
      have hh := (le_div_iff₀ hc).mpr (by simpa only [mul_comm c] using h)
      linarith only [hh], fun h => by
      rw [mul_comm c]
      apply (le_div_iff₀ hc).mp
      linarith only [h]⟩

/-- The scalar boundary profile has the source's negative slope. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_plateauLayerProfile {p z : ℝ} (hz : z ∈ Ioo 0 1) :
    HasDerivAt (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p) (-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z) z := by
  have hbase : 0 < 1-z^2 := by nlinarith only [hz.1, hz.2]
  have h := ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).pow 2)).rpow_const
    (p := (p-1)/(p-2)) (Or.inl hbase.ne')
  dsimp at h
  unfold PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope
  convert h using 1
  ring

/-- Exact scalar differentiation of the widening front away from the initial time. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_plateauLayerWidth {p K b s t : ℝ}
    (hK : 0 < K) (hb : 0 < b) (ht : s < t) :
    HasDerivAt (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s)
      ((1/p)*(K*b^(p-2)*(t-s))^(1/p-1)*(K*b^(p-2))) t := by
  have hc : 0 < K*b^(p-2) := mul_pos hK (Real.rpow_pos_of_pos hb _)
  have hbase : 0 < K*b^(p-2)*(t-s) := mul_pos hc (sub_pos.mpr ht)
  have h := (((hasDerivAt_id t).sub_const s).const_mul (K*b^(p-2))).rpow_const
    (p := 1/p) (Or.inl hbase.ne')
  dsimp at h
  unfold PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth
  convert h using 1
  ring

/-- The exact intrinsic clock identity used to compare time and p-Laplacian
coefficients in the moving annulus. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_clock {p K b s t : ℝ} (hp : 0 < p)
    (hK : 0 < K) (hb : 0 < b) (ht : s < t) :
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s t)^(p-1)*deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s) t =
      K*b^(p-2)/p := by
  have hc : 0 < K*b^(p-2)*(t-s) :=
    mul_pos (mul_pos hK (Real.rpow_pos_of_pos hb _)) (sub_pos.mpr ht)
  rw [(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_plateauLayerWidth hK hb ht).deriv]
  unfold PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth
  rw [← Real.rpow_mul hc.le]
  have he : (1/p)*(p-1)+(1/p-1) = 0 := by field_simp [hp.ne']; ring
  calc
    (K*b^(p-2)*(t-s))^((1/p)*(p-1)) *
      ((1/p)*(K*b^(p-2)*(t-s))^(1/p-1)*(K*b^(p-2))) =
      (1/p)*(K*b^(p-2))*((K*b^(p-2)*(t-s))^((1/p)*(p-1)) *
        (K*b^(p-2)*(t-s))^(1/p-1)) := by ring
    _ = _ := by rw [← Real.rpow_add hc, he, Real.rpow_zero]; ring

/-- The source slope is strictly positive on the open transition interval. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope_pos {p z : ℝ} (hp : 2 < p) (hz : z ∈ Ioo 0 1) :
    0 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z := by
  unfold PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope
  have hbase : 0 < 1-z^2 := by nlinarith only [hz.1, hz.2]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (div_pos (by linarith) (by linarith))) hz.1)
    (Real.rpow_pos_of_pos hbase _)

/-- The p-flux of the scalar slope has a simpler exact product form. -/
private theorem plateauLayerSlope_rpow {p z : ℝ} (hp : 2 < p) (hz : z ∈ Ioo 0 1) :
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z)^(p-1) =
      (2*((p-1)/(p-2)))^(p-1)*z^(p-1)*(1-z^2)^((p-1)/(p-2)) := by
  have hA : 0 ≤ 2*((p-1)/(p-2)) := mul_nonneg (by norm_num)
    (div_pos (by linarith) (by linarith)).le
  have hbase : 0 < 1-z^2 := by nlinarith only [hz.1, hz.2]
  unfold PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope
  rw [Real.mul_rpow (mul_nonneg hA hz.1.le) (Real.rpow_nonneg hbase.le _),
    Real.mul_rpow hA hz.1.le, ← Real.rpow_mul hbase.le]
  congr 2
  field_simp [ne_of_gt (sub_pos.mpr hp)]
  ring

/-- Exact derivative of the scalar flux, factored on the transition interval. -/
private theorem deriv_plateauLayerSlope_rpow {p z : ℝ} (hp : 2 < p) (hz : z ∈ Ioo 0 1) :
    deriv (fun z => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z)^(p-1)) z =
      (2*((p-1)/(p-2)))^(p-1)*z^(p-2)*(1-z^2)^((p-1)/(p-2)-1)*
        ((p-1)-p*((p-1)/(p-2))*z^2) := by
  let gamma := (p-1)/(p-2)
  let A := 2*gamma
  have hbase : 0 < 1-z^2 := by nlinarith only [hz.1, hz.2]
  have hpowz := (hasDerivAt_id z).rpow_const (p := p-1) (Or.inl hz.1.ne')
  have hpowx := ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).pow 2)).rpow_const
    (p := gamma) (Or.inl hbase.ne')
  have h := (hpowz.mul hpowx).const_mul (A^(p-1))
  have heq : (fun x => A^(p-1)*x^(p-1)*(1-x^2)^gamma) =ᶠ[𝓝 z]
      (fun x => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p x)^(p-1)) := by
    filter_upwards [Ioo_mem_nhds hz.1 hz.2] with x hx
    exact (plateauLayerSlope_rpow hp hx).symm
  dsimp at h
  have hd := h.congr_of_eventuallyEq (heq.symm.mono fun _ hx => by simpa only [mul_assoc] using hx)
  rw [hd.deriv]
  have hxpow : (1-z^2)^gamma = (1-z^2)^(gamma-1)*(1-z^2) := by
    calc
      _ = (1-z^2)^((((p-1)/(p-2))-1)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hbase, Real.rpow_one]
  have hzpow : z^(p-1) = z^(p-2)*z := by
    calc
      _ = z^((p-2)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hz.1, Real.rpow_one]
  have hgamma : (p-1)+2*gamma = p*gamma := by
    dsimp only [gamma]
    field_simp [ne_of_gt (sub_pos.mpr hp)]
    ring
  change A^(p-1)*((1*(p-1)*z^(p-1-1))*(1-z^2)^gamma+
    z^(p-1)*((0-2*z^(2-1)*1)*gamma*(1-z^2)^(gamma-1))) = _
  rw [show p-1-1 = p-2 by ring, hxpow, hzpow]
  calc
    _ = A^(p-1)*z^(p-2)*(1-z^2)^(gamma-1)*((p-1)-((p-1)+2*gamma)*z^2) := by ring
    _ = _ := by rw [hgamma]

/-- The whole scalar bracket has the exact literal factorization in the source. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_layer_bracket_factor {p z a : ℝ} (n : ℕ)
    (hp : 2 < p) (hz : z ∈ Ioo 0 1) :
    -deriv (fun z => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z)^(p-1)) z +
        (n-1 : ℝ)*a*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z)^(p-1) =
      (2*((p-1)/(p-2)))^(p-1)*z^(p-2)*(1-z^2)^((p-1)/(p-2)-1)*
        (p*((p-1)/(p-2))*z^2-(p-1)+(n-1 : ℝ)*a*z*(1-z^2)) := by
  have hbase : 0 < 1-z^2 := by nlinarith only [hz.1, hz.2]
  rw [Wiener.LocalEnergy.Degenerate.deriv_plateauLayerSlope_rpow hp hz, Wiener.LocalEnergy.Degenerate.plateauLayerSlope_rpow hp hz]
  have hxpow : (1-z^2)^((p-1)/(p-2)) =
      (1-z^2)^((p-1)/(p-2)-1)*(1-z^2) := by
    calc
      _ = (1-z^2)^((((p-1)/(p-2))-1)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hbase, Real.rpow_one]
  have hzpow : z^(p-1) = z^(p-2)*z := by
    calc
      _ = z^((p-2)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hz.1, Real.rpow_one]
  rw [hxpow, hzpow]
  ring

/-- Uniform real-power bound on a positive closed subinterval of (0,1]. -/
private theorem rpow_le_max_one_rpow {c z e : ℝ} (hc : 0 < c) (hz : c ≤ z) (hz1 : z ≤ 1) :
    z^e ≤ max 1 (c^e) := by
  by_cases he : 0 ≤ e
  · have h := Real.rpow_le_rpow (hc.le.trans hz) hz1 he
    rw [Real.one_rpow] at h
    exact h.trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hc hz (le_of_not_ge he)).trans (le_max_right _ _)

/-- The scalar bracket's positive part is bounded by z*g(z), with a
constant selected before both the transition coordinate and curvature ratio. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_plateau_scalar_bound (n : ℕ) (p : ℝ) (hp : 2 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z a : ℝ, z ∈ Ioo 0 1 → a ∈ Icc 0 1 →
      max (-deriv (fun z => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z)^(p-1)) z +
        (n-1 : ℝ)*a*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z)^(p-1)) 0 ≤ C*z*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z := by
  let gamma := (p-1)/(p-2)
  let A := 2*gamma
  let D := p*gamma+(n : ℝ)
  let c := (p-1)/D
  let M := max 1 (c^(p-4))
  have hgamma : 0 < gamma := div_pos (by linarith) (by linarith)
  have hA : 0 < A := mul_pos (by norm_num) hgamma
  have hD : 0 < D := add_pos_of_pos_of_nonneg (mul_pos (by linarith) hgamma) (Nat.cast_nonneg n)
  have hc : 0 < c := div_pos (by linarith) hD
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C := A^(p-2)*M*D
  have hC : 0 < C := mul_pos (mul_pos (Real.rpow_pos_of_pos hA _) hM) hD
  refine ⟨C, hC, ?_⟩
  intro z a hz ha
  have hbase : 0 < 1-z^2 := by nlinarith only [hz.1, hz.2]
  have hzg : 0 < z*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z := mul_pos hz.1 (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope_pos hp hz)
  let H := p*gamma*z^2-(p-1)+(n-1 : ℝ)*a*z*(1-z^2)
  have hcurv : (n-1 : ℝ)*a*z*(1-z^2) ≤ (n : ℝ)*z := by
    have hax : a*(1-z^2) ≤ 1 := by nlinarith only [ha.1, ha.2, hbase, sq_nonneg z]
    by_cases hn : (1 : ℝ) ≤ n
    · have h := mul_le_mul_of_nonneg_left hax (by linarith : 0 ≤ (n-1 : ℝ))
      have h' := mul_le_mul_of_nonneg_right h hz.1.le
      nlinarith only [h', hz.1]
    · have hneg : (n-1 : ℝ)*a*z*(1-z^2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) ha.1) hz.1.le) hbase.le
      exact hneg.trans (mul_nonneg (Nat.cast_nonneg n) hz.1.le)
  have hH : H ≤ D*z-(p-1) := by
    have hzz : z^2 ≤ z := by nlinarith only [hz.1, hz.2]
    have hmul := mul_le_mul_of_nonneg_left hzz
      (show 0 ≤ p*gamma from mul_nonneg (by linarith) hgamma.le)
    dsimp only [H, D]
    nlinarith only [hcurv, hmul]
  have hfactor : -deriv (fun z => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z)^(p-1)) z +
      (n-1 : ℝ)*a*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z)^(p-1) =
      (A^(p-2)*z^(p-4))*(z*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z)*H := by
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_layer_bracket_factor n hp hz]
    have hApow : A^(p-1) = A^(p-2)*A := by
      calc
        _ = A^((p-2)+1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hA, Real.rpow_one]
    have hzpow : z^(p-2) = z^(p-4)*z^2 := by
      calc
        _ = z^((p-4)+2) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hz.1, Real.rpow_two]
    change A^(p-1)*z^(p-2)*(1-z^2)^(gamma-1)*H = _
    rw [hApow, hzpow]
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope]
    change A^(p-2)*A*(z^(p-4)*z^2)*(1-z^2)^(gamma-1)*H =
      (A^(p-2)*z^(p-4))*(z*(A*z*(1-z^2)^(gamma-1)))*H
    ring
  rw [hfactor]
  by_cases hH0 : H ≤ 0
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hz.1.le _)) hzg.le) hH0)]
    exact (mul_pos (mul_pos hC hz.1) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope_pos hp hz)).le
  · have hHpos : 0 < H := lt_of_not_ge hH0
    have hcz : c ≤ z := by
      apply (div_le_iff₀ hD).mpr
      dsimp only [c] at *
      nlinarith only [hH, hHpos]
    have hpow : z^(p-4) ≤ M := Wiener.LocalEnergy.Degenerate.rpow_le_max_one_rpow hc hcz hz.2.le
    have hHD : H ≤ D := by
      have h := mul_le_mul_of_nonneg_left hz.2.le hD.le
      dsimp only [H] at hH ⊢
      nlinarith only [hH, h, hp]
    have hrat : (A^(p-2)*z^(p-4))*H ≤ C :=
      mul_le_mul (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hA.le _)) hHD
        hHpos.le (mul_nonneg (Real.rpow_nonneg hA.le _) hM.le)
    rw [max_eq_left (mul_pos (mul_pos
      (mul_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hz.1 _)) hzg) hHpos).le]
    calc
      _ = ((A^(p-2)*z^(p-4))*H)*(z*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z) := by ring
      _ ≤ C*(z*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z) := mul_le_mul_of_nonneg_right hrat hzg.le
      _ = _ := by ring

/-- The positive-part formula vanishes on the literal inactive radial interval. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_zero {gamma l d : ℝ} (hgamma : 0 < gamma)
    (hl : 0 < l) (hd : l ≤ d) : (max (1-(d/l)^2) 0)^gamma = 0 := by
  have hz : 1 ≤ d/l := (le_div_iff₀ hl).mpr (by simpa only [one_mul] using hd)
  have hx : 1-(d/l)^2 ≤ 0 := by nlinarith only [hz]
  rw [max_eq_right hx, Real.zero_rpow hgamma.ne']

/-- The positive-part formula is the literal source profile in the annulus,
including its lateral endpoint. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_active {p l d : ℝ} (hl : 0 < l)
    (hd : 0 ≤ d) (hdl : d < l) :
    (max (1-(d/l)^2) 0)^((p-1)/(p-2)) = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p (d/l) := by
  have hz0 : 0 ≤ d/l := div_nonneg hd hl.le
  have hz1 : d/l < 1 := (div_lt_iff₀ hl).mpr (by simpa only [one_mul] using hdl)
  rw [max_eq_left (by nlinarith only [hz0,hz1] : 0 ≤ 1-(d/l)^2)]
  rfl

/-- The literal front width tends to zero at the initial time. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_plateauLayerWidth_initial {p : ℝ} (hp : 0 < p) (K b s : ℝ) :
    Tendsto (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s) (𝓝 s) (𝓝 0) := by
  have hc : Continuous (fun t : ℝ => (K*b^(p-2)*(t-s))^(1/p)) :=
    ((continuous_const.mul (continuous_id.sub continuous_const))).rpow_const
      (fun _ => Or.inr (one_div_pos.mpr hp).le)
  change Tendsto (fun t : ℝ => (K*b^(p-2)*(t-s))^(1/p)) (𝓝 s) (𝓝 0)
  simpa only [sub_self, mul_zero,
    Real.zero_rpow (one_div_pos.mpr hp).ne'] using hc.tendsto s

/-- The positive real power has zero derivative at its gluing point. This
makes the moving front flat without assigning a derivative by convention. -/
private theorem hasDerivAt_positive_rpow_zero {gamma : ℝ} (hg : 1 < gamma) :
    HasDerivAt (fun v : ℝ => (max v 0)^gamma) 0 0 := by
  have hr : HasDerivAt (fun v : ℝ => v^gamma) 0 0 := by
    simpa only [Real.zero_rpow (sub_pos.mpr hg).ne', mul_zero] using
      (Real.hasDerivAt_rpow_const (x := 0) (p := gamma) (Or.inr hg.le))
  have hp : HasDerivWithinAt (fun v : ℝ => (max v 0)^gamma) 0 (Ici 0) 0 :=
    hr.hasDerivWithinAt.congr (fun v hv => by rw [max_eq_left hv]) (by rw [max_self])
  have hn : HasDerivWithinAt (fun v : ℝ => (max v 0)^gamma) 0 (Iic 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
      (fun v hv => by rw [max_eq_right hv, Real.zero_rpow (lt_trans zero_lt_one hg).ne'])
      (by rw [max_self, Real.zero_rpow (lt_trans zero_lt_one hg).ne'])
  have h := hp.union hn
  rw [Ici_union_Iic] at h
  exact h.hasDerivAt (by simp)

/-- A differentiable argument vanishing at a moving interface produces a
zero joint derivative after the positive-power extension. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_positive_rpow_flat {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hx : f x = 0)
    {gamma : ℝ} (hg : 1 < gamma) :
    HasFDerivAt (fun y => (max (f y) 0)^gamma) (0 : E →L[ℝ] ℝ) x := by
  have ho : HasDerivAt (fun v : ℝ => (max v 0)^gamma) 0 (f x) := by
    rw [hx]
    exact Wiener.LocalEnergy.Degenerate.hasDerivAt_positive_rpow_zero hg
  have h := ho.comp_hasFDerivAt x hf.hasFDerivAt
  simpa only [Function.comp_apply, zero_smul] using! h

/-- The literal annular time identity, proved for a differentiable radial
coordinate and width before substituting Euclidean distance. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_profile_time_identity {n : ℕ} (p b R : ℝ) (r : PParabolic.Space n → ℝ)
    (ell : ℝ → ℝ) (x : PParabolic.Space n) (t ld : ℝ) (hr : DifferentiableAt ℝ r x)
    (hl : HasDerivAt ell ld t) (hl0 : 0 < ell t) (hd : 0 < R-r x) (hdl : R-r x < ell t) :
    let F := fun y : PParabolic.Space n × ℝ => b*(max (1-((R-r y.1)/ell y.2)^2) 0)^((p-1)/(p-2))
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative F (x,t) = b*ld/ell t*((R-r x)/ell t)*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p ((R-r x)/ell t) := by
  let F := fun y : PParabolic.Space n × ℝ => b*(max (1-((R-r y.1)/ell y.2)^2) 0)^((p-1)/(p-2))
  let q := fun y : PParabolic.Space n × ℝ => (R-r y.1)/ell y.2
  let A := fun y : PParabolic.Space n × ℝ => 1-(q y)^2
  have hz0 : 0 < (R-r x)/ell t := div_pos hd hl0
  have hz1 : (R-r x)/ell t < 1 := (div_lt_iff₀ hl0).mpr (by simpa only [one_mul] using hdl)
  have hA0 : 0 < A (x,t) := by dsimp only [A,q]; nlinarith only [hz0,hz1]
  have hrj : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => r y.1) (x,t) := by
    simpa only [Function.comp_apply] using! hr.comp (x,t) differentiableAt_fst
  have hlj : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => ell y.2) (x,t) := by
    simpa only [Function.comp_apply] using! hl.differentiableAt.comp (x,t) differentiableAt_snd
  have hnum : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => R-r y.1) (x,t) := by
    simpa only [Pi.sub_apply] using! (differentiableAt_const R).sub hrj
  have hden : (fun y : PParabolic.Space n × ℝ => ell y.2) (x,t) ≠ 0 := hl0.ne'
  have hq : DifferentiableAt ℝ q (x,t) := by
    simpa only [q, Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv] using! hnum.mul (hlj.inv hden)
  have hA : DifferentiableAt ℝ A (x,t) := by
    simpa only [A,Pi.sub_apply,Pi.pow_apply] using! (differentiableAt_const (1 : ℝ)).sub (hq.pow 2)
  have heq : F =ᶠ[𝓝 (x,t)] (fun y => b*(A y)^((p-1)/(p-2))) := by
    filter_upwards [hA.continuousAt.eventually (Ioi_mem_nhds hA0)] with y hy
    exact congrArg (fun v : ℝ => b*v^((p-1)/(p-2))) (max_eq_left hy.le)
  have hraw := (hA.rpow_const (p := (p-1)/(p-2)) (Or.inl hA0.ne')).const_mul b
  have hF : DifferentiableAt ℝ F (x,t) := hraw.congr_of_eventuallyEq heq
  have hdq := (hasDerivAt_const t (R-r x)).div hl hl0.ne'
  have hprof := ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_plateauLayerProfile (p := p) ⟨hz0,hz1⟩).comp t hdq).const_mul b
  have hsec : (fun a : ℝ => F (x,a)) =ᶠ[𝓝 t]
      (fun a => b*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p ((R-r x)/ell a)) := by
    have hz := hdq.continuousAt.eventually (Ioo_mem_nhds hz0 hz1)
    filter_upwards [hz] with a ha
    have ha0 : 0 < (R-r x)/ell a := ha.1
    have ha1 : (R-r x)/ell a < 1 := ha.2
    dsimp only [F,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile]
    rw [max_eq_left (by nlinarith only [ha0,ha1] : 0 ≤ 1-((R-r x)/ell a)^2)]
  have hdsec := hprof.congr_of_eventuallyEq hsec
  have hj := hF.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t))
  have htime : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative F (x,t) = deriv (fun a => F (x,a)) t := hj.deriv.symm
  dsimp only
  change PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative F (x,t) = _
  rw [htime, hdsec.deriv]
  field_simp [hl0.ne']
  ring

/-- The derivative of the Euclidean coordinate length away from the centre. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_spatialLength {n : ℕ} {x : PParabolic.Space n} (hx : 0 < PParabolic.spatialLength x) :
    HasFDerivAt (fun y : PParabolic.Space n => PParabolic.spatialLength y)
      ((PParabolic.spatialLength x)⁻¹ • (innerSL ℝ (PParabolic.HilbertVec.ofVec x)).comp (PParabolic.HilbertVec.ofVecL n)) x := by
  have hn : 0 < ‖PParabolic.HilbertVec.ofVec x‖ := by simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hx
  have hd := ((PParabolic.HilbertVec.ofVecL n).hasFDerivAt.norm_sq).sqrt (pow_ne_zero 2 hn.ne')
  have he : (fun y : PParabolic.Space n => Real.sqrt (‖PParabolic.HilbertVec.ofVec y‖^2)) =
      (fun y : PParabolic.Space n => PParabolic.spatialLength y) := by
    funext y
    rw [Real.sqrt_sq (norm_nonneg _),PParabolic.Analysis.spatialLength_eq_norm]
  simp only [PParabolic.HilbertVec.ofVecL_apply] at hd
  rw [he] at hd
  convert! hd using 1
  ext v
  simp only [ContinuousLinearMap.comp_apply,FunLike.coe_smul,Pi.smul_apply,
    smul_eq_mul,two_smul,add_apply,innerSL_apply_apply,
    PParabolic.HilbertVec.ofVecL_apply,Real.sqrt_sq (norm_nonneg _),PParabolic.Analysis.spatialLength_eq_norm]
  field_simp
  ring

/-- Coordinate evaluation of the Euclidean length derivative. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.fderiv_spatialLength_basis {n : ℕ} {x : PParabolic.Space n}
    (hx : 0 < PParabolic.spatialLength x) (i : Fin n) :
    fderiv ℝ (fun y : PParabolic.Space n => PParabolic.spatialLength y) x (PParabolic.FunctionSpaces.Internal.basisVec i) = x i / PParabolic.spatialLength x := by
  rw [(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_spatialLength hx).fderiv]
  change (PParabolic.spatialLength x)⁻¹ * inner ℝ (PParabolic.HilbertVec.ofVec x) (PParabolic.HilbertVec.ofVec (PParabolic.FunctionSpaces.Internal.basisVec i)) = _
  rw [← PParabolic.Analysis.Internal.spatialPairing_eq_inner]
  simp only [PParabolic.Analysis.Internal.spatialPairing,PParabolic.FunctionSpaces.Internal.basisVec_apply,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact (div_eq_inv_mul _ _).symm

/-- Divergence of an arbitrary differentiable radial multiple of x. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.divergence_radial_coefficient {n : ℕ} {A : ℝ → ℝ} {ad : ℝ} {x : PParabolic.Space n}
    (hx : 0 < PParabolic.spatialLength x) (hA : HasDerivAt A ad (PParabolic.spatialLength x)) :
    (∑ i : Fin n, fderiv ℝ (fun y : PParabolic.Space n => A (PParabolic.spatialLength y) * y i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      ad * PParabolic.spatialLength x + (n : ℝ) * A (PParabolic.spatialLength x) := by
  have hr := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_spatialLength hx
  have he (i : Fin n) :
      fderiv ℝ (fun y : PParabolic.Space n => A (PParabolic.spatialLength y)*y i) x (PParabolic.FunctionSpaces.Internal.basisVec i) =
        ad * (x i / PParabolic.spatialLength x) * x i + A (PParabolic.spatialLength x) := by
    have hdA : HasFDerivAt (fun y : PParabolic.Space n => A (PParabolic.spatialLength y))
        (ad • fderiv ℝ (fun y : PParabolic.Space n => PParabolic.spatialLength y) x) x := by
      simpa only [Function.comp_apply,hr.fderiv] using! hA.comp_hasFDerivAt x hr
    have hd := hdA.mul (hasFDerivAt_apply i x)
    have hi := congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec i)) hd.fderiv
    change (fderiv ℝ (fun y : PParabolic.Space n => A (PParabolic.spatialLength y)*y i) x) (PParabolic.FunctionSpaces.Internal.basisVec i) =
      A (PParabolic.spatialLength x) * PParabolic.FunctionSpaces.Internal.basisVec i i +
      x i * (ad * (fderiv ℝ (fun y : PParabolic.Space n => PParabolic.spatialLength y) x (PParabolic.FunctionSpaces.Internal.basisVec i))) at hi
    rw [hi]
    change A (PParabolic.spatialLength x) * PParabolic.FunctionSpaces.Internal.basisVec i i +
      x i * (ad * (fderiv ℝ (fun y : PParabolic.Space n => PParabolic.spatialLength y) x (PParabolic.FunctionSpaces.Internal.basisVec i))) = _
    rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.fderiv_spatialLength_basis hx]
    simp only [PParabolic.FunctionSpaces.Internal.basisVec_apply,ite_true,mul_one]
    ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  congr 1
  calc
    (∑ i : Fin n, ad * (x i / PParabolic.spatialLength x) * x i) =
        ad / PParabolic.spatialLength x * ∑ i : Fin n, x i ^ 2 := by rw [Finset.mul_sum]; congr 1; funext i; ring
    _ = ad / PParabolic.spatialLength x * PParabolic.spatialLength x ^ 2 := by
      rw [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.norm_sq_eq_sum_sq]
    _ = _ := by field_simp
/-- Euclidean divergence of a radial scalar times the unit radial vector. -/
private theorem divergence_unit_radial {n : ℕ} {q : ℝ → ℝ} {qd : ℝ} {x : PParabolic.Space n}
    (hx : 0 < PParabolic.spatialLength x) (hq : HasDerivAt q qd (PParabolic.spatialLength x)) :
    (∑ i : Fin n, fderiv ℝ (fun y : PParabolic.Space n => q (PParabolic.spatialLength y) / PParabolic.spatialLength y * y i)
      x (PParabolic.FunctionSpaces.Internal.basisVec i)) = qd + ((n : ℝ)-1) / PParabolic.spatialLength x * q (PParabolic.spatialLength x) := by
  have hh := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.divergence_radial_coefficient hx (hq.div (hasDerivAt_id (PParabolic.spatialLength x)) hx.ne')
  change (∑ i : Fin n, fderiv ℝ (fun y : PParabolic.Space n => q (PParabolic.spatialLength y) / PParabolic.spatialLength y * y i)
    x (PParabolic.FunctionSpaces.Internal.basisVec i)) = _ at hh
  rw [hh]
  simp only [id_eq,Pi.div_apply]
  field_simp
  ring

/-- The scalar flux profile is differentiable at every strict annular parameter. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.differentiableAt_plateauLayerSlope_rpow {p z : ℝ}
    (hp : 2 < p) (hz : z ∈ Ioo 0 1) :
    DifferentiableAt ℝ (fun v => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p v)^(p-1)) z := by
  have hbase : 0 < 1-z^2 := by nlinarith only [hz.1,hz.2]
  have ha := ((differentiableAt_const (1 : ℝ)).sub (differentiableAt_id.pow 2)).rpow_const
    (p := (p-1)/(p-2)-1) (Or.inl hbase.ne')
  have hs : DifferentiableAt ℝ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p) z := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope,Pi.mul_apply,Pi.pow_apply,Pi.sub_apply] using!
      ((differentiableAt_const (2*((p-1)/(p-2)))).mul differentiableAt_id).mul ha
  exact hs.rpow_const (p := p-1) (Or.inl (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope_pos hp hz).ne')

/-- Exact annular divergence of the radial flux formula, before identification
with the actual derivative-defined spatial gradient. -/
private theorem plateau_annular_radial_divergence {n : ℕ} {p b R l : ℝ}
    (hp : 2 < p) (hl : 0 < l) {x : PParabolic.Space n}
    (hx : 0 < PParabolic.spatialLength x) (hz : (R-PParabolic.spatialLength x)/l ∈ Ioo 0 1) :
    (∑ i : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
      (b^(p-1)/l^(p-1)*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p ((R-PParabolic.spatialLength y)/l))^(p-1)) /
        PParabolic.spatialLength y * y i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
    b^(p-1)/l^p * (-deriv (fun z => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p z)^(p-1)) ((R-PParabolic.spatialLength x)/l) +
      ((n : ℝ)-1)*l/PParabolic.spatialLength x*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p ((R-PParabolic.spatialLength x)/l))^(p-1)) := by
  have hq := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.differentiableAt_plateauLayerSlope_rpow hp hz).hasDerivAt
  have hlin := ((hasDerivAt_id (PParabolic.spatialLength x)).const_sub R).div_const l
  have hd := (hq.comp (PParabolic.spatialLength x) hlin).const_mul (b^(p-1)/l^(p-1))
  have hh := divergence_unit_radial hx hd
  simp only [Function.comp_apply] at hh
  change (∑ i : Fin n, fderiv ℝ (fun y : PParabolic.Space n =>
    (b^(p-1)/l^(p-1)*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p ((R-PParabolic.spatialLength y)/l))^(p-1)) /
      PParabolic.spatialLength y * y i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) = _ at hh
  rw [hh]
  have hpow : l^p = l^(p-1)*l := by
    calc
      l^p = l^((p-1)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hl,Real.rpow_one]
  rw [hpow]
  simp only [id_eq]
  field_simp
/-- Joint differentiability of the positive-part profile inside its active
annulus. No differentiability at an out-of-source centre is used. -/
private theorem differentiableAt_positive_profile {n : ℕ} (p b R : ℝ) (ell : ℝ → ℝ)
    {x : PParabolic.Space n} {t : ℝ} (hx : 0 < PParabolic.spatialLength x)
    (hl : DifferentiableAt ℝ ell t) (hl0 : 0 < ell t)
    (hz : (R-PParabolic.spatialLength x)/ell t ∈ Ioo 0 1) :
    DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ =>
      b*(max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p-1)/(p-2))) (x,t) := by
  have hf : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => y.1) (x,t) := differentiableAt_fst
  have hs : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => y.2) (x,t) := differentiableAt_snd
  have hr : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) (x,t) := by
    simpa only [Function.comp_apply] using! (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_spatialLength hx).differentiableAt.comp (x,t) hf
  have hw : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => ell y.2) (x,t) := by
    simpa only [Function.comp_apply] using! hl.comp (x,t) hs
  have hn := (differentiableAt_const R).sub hr
  have hq := hn.mul (hw.inv hl0.ne')
  have hA : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ =>
      1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) (x,t) := by
    simpa only [Function.comp_apply,Pi.sub_apply,Pi.mul_apply,Pi.inv_apply,Pi.pow_apply,div_eq_mul_inv]
      using! (differentiableAt_const (1 : ℝ)).sub (hq.pow 2)
  have hpos : 0 < 1-((R-PParabolic.spatialLength x)/ell t)^2 := by nlinarith only [hz.1,hz.2]
  have he : (fun y : PParabolic.Space n × ℝ => b*(max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p-1)/(p-2))) =ᶠ[𝓝 (x,t)]
      (fun y => b*(1-((R-PParabolic.spatialLength y.1)/ell y.2)^2)^((p-1)/(p-2))) := by
    filter_upwards [hA.continuousAt.eventually (Ioi_mem_nhds hpos)] with y hy
    rw [max_eq_left hy.le]
  exact ((hA.rpow_const (p := (p-1)/(p-2)) (Or.inl hpos.ne')).const_mul b).congr_of_eventuallyEq he

/-- The actual derivative-defined spatial gradient in the source annulus. -/
private theorem positive_profile_spatialGradient {n : ℕ} (p b R : ℝ) (ell : ℝ → ℝ)
    {x : PParabolic.Space n} {t : ℝ} (hx : 0 < PParabolic.spatialLength x)
    (hl : DifferentiableAt ℝ ell t) (hl0 : 0 < ell t)
    (hz : (R-PParabolic.spatialLength x)/ell t ∈ Ioo 0 1) :
    let F := fun y : PParabolic.Space n × ℝ => b*(max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p-1)/(p-2))
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F (x,t) =
      (b/ell t*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p ((R-PParabolic.spatialLength x)/ell t)/PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x := by
  let F := fun y : PParabolic.Space n × ℝ => b*(max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p-1)/(p-2))
  have hF : DifferentiableAt ℝ F (x,t) := differentiableAt_positive_profile p b R ell hx hl hl0 hz
  have hr := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_spatialLength hx
  have hq := (hr.const_sub R).mul_const (ell t)⁻¹
  have hq' : HasFDerivAt (fun y : PParabolic.Space n => (R-PParabolic.spatialLength y)/ell t)
      ((ell t)⁻¹ • (-fderiv ℝ (fun y : PParabolic.Space n => PParabolic.spatialLength y) x)) x := by
    simpa only [div_eq_mul_inv,hr.fderiv,smul_eq_mul] using! hq
  have hprof := ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_plateauLayerProfile (p := p) hz).comp_hasFDerivAt x hq').const_mul b
  have hsec : (fun y : PParabolic.Space n => F (y,t)) =ᶠ[𝓝 x]
      (fun y => b*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile p ((R-PParabolic.spatialLength y)/ell t)) := by
    filter_upwards [hq'.continuousAt.eventually (Ioo_mem_nhds hz.1 hz.2)] with y hy
    dsimp only [F,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerProfile]
    rw [max_eq_left (by nlinarith only [hy.1,hy.2] : 0 ≤ 1-((R-PParabolic.spatialLength y)/ell t)^2)]
  have hdsec := hprof.congr_of_eventuallyEq hsec
  have hincl : HasFDerivAt (fun y : PParabolic.Space n => (y,t))
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ)) x := by
    simpa only [id_eq] using! ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x))
  have hj : HasFDerivAt (fun y : PParabolic.Space n => F (y,t))
      ((fderiv ℝ F (x,t)).comp ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ))) x := by
    simpa only [Function.comp_apply] using! hF.hasFDerivAt.comp x hincl
  apply PiLp.ext
  intro i
  have hh := congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec i)) (hj.unique hdsec)
  change PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F (x,t) i = _
  change PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F (x,t) i =
    b * (-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p ((R-PParabolic.spatialLength x)/ell t) *
      ((ell t)⁻¹ * (-fderiv ℝ (fun y : PParabolic.Space n => PParabolic.spatialLength y) x (PParabolic.FunctionSpaces.Internal.basisVec i)))) at hh
  rw [hh,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.fderiv_spatialLength_basis hx]
  change b * (-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p ((R-PParabolic.spatialLength x)/ell t) * ((ell t)⁻¹ * (-(x i / PParabolic.spatialLength x)))) =
    (b/ell t*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p ((R-PParabolic.spatialLength x)/ell t)/PParabolic.spatialLength x)*x i
  ring
/-- Exact Euclidean p-flux of a positive radial gradient. -/
private theorem pFlux_unit_radial {n : ℕ} (p : PParabolic.Exponent) {x : PParabolic.Space n} {c : ℝ}
    (hx : 0 < PParabolic.spatialLength x) (hc : 0 < c) :
    PParabolic.Equation.pFlux p ((c/PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x) =
      (c^(p.val-1)/PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x := by
  have hnorm : ‖(c/PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x‖ = c := by
    rw [norm_smul,Real.norm_of_nonneg (div_pos hc hx).le,← PParabolic.Analysis.spatialLength_eq_norm]
    exact div_mul_cancel₀ c hx.ne'
  rw [PParabolic.Equation.pFlux,hnorm,smul_smul]
  congr 1
  have hpow : c^(p.val-2)*c = c^(p.val-1) := by
    calc
      _ = c^(p.val-2)*c^(1 : ℝ) := by rw [Real.rpow_one]
      _ = c^((p.val-2)+1) := (Real.rpow_add hc _ _).symm
      _ = _ := by congr 1; ring
  rw [← mul_div_assoc,hpow]

/-- Identification of the actual spatial p-flux throughout the source annulus. -/
private theorem positive_profile_pFlux {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    {b R : ℝ} (hb : 0 < b) (ell : ℝ → ℝ)
    {x : PParabolic.Space n} {t : ℝ} (hx : 0 < PParabolic.spatialLength x)
    (hl : DifferentiableAt ℝ ell t) (hl0 : 0 < ell t)
    (hz : (R-PParabolic.spatialLength x)/ell t ∈ Ioo 0 1) :
    let F := fun y : PParabolic.Space n × ℝ => b*(max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p.val-1)/(p.val-2))
    PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F (x,t)) =
      (b^(p.val-1)/(ell t)^(p.val-1)*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val ((R-PParabolic.spatialLength x)/ell t))^(p.val-1)/
        PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x := by
  dsimp only
  rw [positive_profile_spatialGradient p.val b R ell hx hl hl0 hz,
    pFlux_unit_radial p hx (mul_pos (div_pos hb hl0) (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope_pos hp hz)),
    Real.mul_rpow (div_pos hb hl0).le (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope_pos hp hz).le,
    Real.div_rpow hb.le hl0.le]

/-- The full derivative-defined radial p-Laplacian identity on the exact
annulus; local equality is used before taking a derivative of the flux. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_profile_pLaplacian {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    {b R : ℝ} (hb : 0 < b) (ell : ℝ → ℝ)
    {x : PParabolic.Space n} {t : ℝ} (hx : 0 < PParabolic.spatialLength x)
    (hl : DifferentiableAt ℝ ell t) (hl0 : 0 < ell t)
    (hz : (R-PParabolic.spatialLength x)/ell t ∈ Ioo 0 1) :
    let F := fun y : PParabolic.Space n × ℝ => b*(max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p.val-1)/(p.val-2))
    (∑ i : Fin n, fderiv ℝ (fun y : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F (y,t)) i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      b^(p.val-1)/(ell t)^p.val *
        (-deriv (fun z => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val z)^(p.val-1)) ((R-PParabolic.spatialLength x)/ell t) +
          ((n : ℝ)-1)*ell t/PParabolic.spatialLength x*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val ((R-PParabolic.spatialLength x)/ell t))^(p.val-1)) := by
  let F := fun y : PParabolic.Space n × ℝ => b*(max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p.val-1)/(p.val-2))
  have he (i : Fin n) : (fun y : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F (y,t)) i) =ᶠ[𝓝 x]
      (fun y : PParabolic.Space n => (b^(p.val-1)/(ell t)^(p.val-1)*
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val ((R-PParabolic.spatialLength y)/ell t))^(p.val-1))/PParabolic.spatialLength y*y i) := by
    have hrad := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_spatialLength hx).continuousAt
    have hq := ((hrad.const_sub R).div_const (ell t)).eventually (Ioo_mem_nhds hz.1 hz.2)
    filter_upwards [hrad.eventually (Ioi_mem_nhds hx),hq] with y hy hzy
    have hf := Wiener.LocalEnergy.Degenerate.positive_profile_pFlux p hp hb ell hy hl hl0 hzy
    exact congrArg (fun v : PParabolic.HilbertVec n => v i) hf
  dsimp only
  change (∑ i : Fin n, fderiv ℝ (fun y : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F (y,t)) i) x (PParabolic.FunctionSpaces.Internal.basisVec i)) = _
  simp_rw [(he _).fderiv_eq]
  exact Wiener.LocalEnergy.Degenerate.plateau_annular_radial_divergence hp hl0 hx hz
/-- The intrinsic clock converts the actual time prefactor into exactly the
same positive coefficient as the annular p-Laplacian. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_time_coefficient {p K b s t : ℝ}
    (hp : 0 < p) (hK : 0 < K) (hb : 0 < b) (ht : s < t) :
    b*deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s) t / PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s t =
      b^(p-1)/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s t)^p*(K/p) := by
  let l := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s t
  have hl : 0 < l := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb ht
  have hclock := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_clock hp hK hb ht
  have hbp : b^(p-1) = b^(p-2)*b := by
    calc
      _ = b^((p-2)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hb,Real.rpow_one]
  have hlp : l^p = l^(p-1)*l := by
    calc
      _ = l^((p-1)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hl,Real.rpow_one]
  change b*deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s) t/l = b^(p-1)/l^p*(K/p)
  rw [hbp,hlp]
  have hprod := congrArg (fun v : ℝ => v*(b/l)) hclock
  change (l^(p-1)*deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s) t)*(b/l) = K*b^(p-2)/p*(b/l) at hprod
  apply (mul_left_cancel₀ (Real.rpow_pos_of_pos hl (p-1)).ne')
  calc
    l^(p-1)*(b*deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s) t/l) =
        (l^(p-1)*deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s) t)*(b/l) := by ring
    _ = K*b^(p-2)/p*(b/l) := hprod
    _ = _ := by field_simp
/-- Derivative of the positive-power extension on both sides of its interface. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_positive_rpow {gamma v : ℝ} (hg : 1 < gamma) :
    HasDerivAt (fun a : ℝ => (max a 0)^gamma)
      (gamma*(max v 0)^(gamma-1)) v := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have he : (fun a : ℝ => (max a 0)^gamma) =ᶠ[𝓝 v] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hv] with a ha
      rw [max_eq_right ha.le,Real.zero_rpow (lt_trans zero_lt_one hg).ne']
    rw [max_eq_right hv.le,Real.zero_rpow (sub_pos.mpr hg).ne',mul_zero]
    exact (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq he
  · simpa only [max_self,Real.zero_rpow (sub_pos.mpr hg).ne',mul_zero] using
      Wiener.LocalEnergy.Degenerate.hasDerivAt_positive_rpow_zero hg
  · have he : (fun a : ℝ => (max a 0)^gamma) =ᶠ[𝓝 v] (fun a => a^gamma) := by
      filter_upwards [Ioi_mem_nhds hv] with a ha
      rw [max_eq_left ha.le]
    rw [max_eq_left hv.le]
    exact (Real.hasDerivAt_rpow_const (Or.inl hv.ne')).congr_of_eventuallyEq he

/-- The positive-power extension is genuinely C1 across its flat interface. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiff_positive_rpow {gamma : ℝ} (hg : 1 < gamma) :
    ContDiff ℝ 1 (fun a : ℝ => (max a 0)^gamma) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun v => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_positive_rpow hg).differentiableAt,?_⟩
  have he : deriv (fun a : ℝ => (max a 0)^gamma) =
      fun a => gamma*(max a 0)^(gamma-1) := funext (fun _ => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_positive_rpow hg).deriv)
  rw [he]
  exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inr (sub_pos.mpr hg).le))

/-- Local C1 regularity of the actual ambient profile throughout the valid
positive-time range, including the centre and moving interface. -/
private theorem contDiffAt_positive_profile {n : ℕ} {p b R : ℝ} (hp : 2 < p)
    (ell : ℝ → ℝ) {x : PParabolic.Space n} {t : ℝ}
    (hl : ContDiffAt ℝ 1 ell t) (hl0 : 0 < ell t) (hlR : ell t < R) :
    ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ =>
      b*(max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p-1)/(p-2))) (x,t) := by
  have hg : 1 < (p-1)/(p-2) := by
    apply (lt_div_iff₀ (sub_pos.mpr hp)).mpr
    linarith only []
  have hw : ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ => ell y.2) (x,t) := by
    simpa only [Function.comp_apply] using! hl.comp (x,t) contDiffAt_snd
  by_cases hx : PParabolic.HilbertVec.ofVec x = 0
  · have hx0 : PParabolic.spatialLength x = 0 := by rw [PParabolic.Analysis.spatialLength_eq_norm,hx,norm_zero]
    have hr : Continuous (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) := by
      simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
      exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp continuous_fst).norm
    have hnear := (hr.continuousAt.add hw.continuousAt).eventually
      (Iio_mem_nhds (show PParabolic.spatialLength x+ell t < R by rw [hx0,zero_add]; exact hlR))
    have he : (fun y : PParabolic.Space n × ℝ =>
        b*(max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p-1)/(p-2))) =ᶠ[𝓝 (x,t)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [hnear,hw.continuousAt.eventually (Ioi_mem_nhds hl0)] with y hy hwy
      change PParabolic.spatialLength y.1+ell y.2 < R at hy
      rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_zero (lt_trans zero_lt_one hg) hwy (by linarith only [hy]),mul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hr : ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) (x,t) := by
      simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
      have hv : ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec y.1) (x,t) :=
        ((PParabolic.HilbertVec.ofVecL n).contDiff.comp contDiff_fst).contDiffAt
      exact hv.norm ℝ hx
    have hnum := (contDiffAt_const (c := R)).sub hr
    have hq := hnum.mul (hw.inv hl0.ne')
    have harg : ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ => 1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) (x,t) := by
      simpa only [Pi.sub_apply,Pi.mul_apply,Pi.inv_apply,Pi.pow_apply,div_eq_mul_inv] using!
        (contDiffAt_const (c := (1 : ℝ))).sub (hq.pow 2)
    have hpow : ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ =>
        (max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p-1)/(p-2))) (x,t) := by
      simpa only [Function.comp_apply] using! (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiff_positive_rpow hg).contDiffAt.comp (x,t) harg
    exact contDiffAt_const.mul hpow
/-- Local regularity on a test's closed support suffices for continuity of
its product; no value regularity is required outside that support. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.continuous_mul_of_continuousAt_tsupport {E : Type*} [TopologicalSpace E]
    (f g : E → ℝ) (hg : Continuous g) (hf : ∀ x ∈ tsupport g, ContinuousAt f x) :
    Continuous (fun x => f x*g x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport g
  · exact (hf x hx).mul hg.continuousAt
  · have hz : (fun y => f y*g y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change g y = 0 at hy
      rw [hy,mul_zero]
    exact continuousAt_const.congr_of_eventuallyEq hz

/-- Integration by parts needs C1 regularity only at the compact test's
support. This applies across a C1 moving front without imposing regularity
at the initial lateral corner outside the test support. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.compact_test_local_integration_by_parts {n : ℕ}
    (f φ : PParabolic.Space n × ℝ → ℝ)
    (hf : ∀ z ∈ tsupport φ, ContDiffAt ℝ 1 f z)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (v : PParabolic.Space n × ℝ) :
    Integrable (fun z => f z*fderiv ℝ φ z v) volume ∧
    Integrable (fun z => fderiv ℝ f z v*φ z) volume ∧
    (∫ z, f z*fderiv ℝ φ z v) = -(∫ z, fderiv ℝ f z v*φ z) := by
  let : (volume : Measure (PParabolic.Space n × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure (PParabolic.Space n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have hfc : ∀ z ∈ tsupport φ, ContinuousAt f z := fun z hz => (hf z hz).continuousAt
  have hdc : ∀ z ∈ tsupport φ, ContinuousAt (fun y => fderiv ℝ f y v) z := by
    intro z hz
    exact ((hf z hz).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hφd : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hprod := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.continuous_mul_of_continuousAt_tsupport f φ hφ.continuous hfc
  have hdprod := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.continuous_mul_of_continuousAt_tsupport (fun z => fderiv ℝ f z v) φ hφ.continuous hdc
  have hleft := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.continuous_mul_of_continuousAt_tsupport f (fun z => fderiv ℝ φ z v) hφd
    (fun z hz => hfc z (tsupport_fderiv_apply_subset ℝ v hz))
  have hi : Integrable (fun z => f z*fderiv ℝ φ z v) volume :=
    hleft.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v).mul_left
  have hj : Integrable (fun z => fderiv ℝ f z v*φ z) volume :=
    hdprod.integrable_of_hasCompactSupport hc.mul_left
  refine ⟨hi,hj,?_⟩
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hj hi
    (hprod.integrable_of_hasCompactSupport hc.mul_left)
    (fun z hz => (hf z hz).differentiableAt one_ne_zero)
    (fun z _ => hφ.differentiable (by simp) z)
/-- Spatial compact-test integration by parts under local C1 regularity. -/
private theorem compact_spatial_test_local_integration_by_parts {n : ℕ}
    (f φ : PParabolic.Space n → ℝ) (hf : ∀ x ∈ tsupport φ, ContDiffAt ℝ 1 f x)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) (v : PParabolic.Space n) :
    (∫ x, f x*fderiv ℝ φ x v) = -(∫ x, fderiv ℝ f x v*φ x) := by
  have hfc : ∀ x ∈ tsupport φ, ContinuousAt f x := fun x hx => (hf x hx).continuousAt
  have hdc : ∀ x ∈ tsupport φ, ContinuousAt (fun y => fderiv ℝ f y v) x := by
    intro x hx
    exact ((hf x hx).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hφd : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hprod := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.continuous_mul_of_continuousAt_tsupport f φ hφ.continuous hfc
  have hdprod := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.continuous_mul_of_continuousAt_tsupport (fun x => fderiv ℝ f x v) φ hφ.continuous hdc
  have hleft := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.continuous_mul_of_continuousAt_tsupport f (fun x => fderiv ℝ φ x v) hφd
    (fun x hx => hfc x (tsupport_fderiv_apply_subset ℝ v hx))
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hdprod.integrable_of_hasCompactSupport hc.mul_left)
    (hleft.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v).mul_left)
    (hprod.integrable_of_hasCompactSupport hc.mul_left)
    (fun x hx => (hf x hx).differentiableAt one_ne_zero)
    (fun x _ => hφ.differentiable (by simp) x)

/-- Local C1 spatial functions have their actual derivative as weak gradient
on the original open spatial domain. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.local_contDiff_hasWeakGradient {n : ℕ} (D : Set (PParabolic.Space n)) (f : PParabolic.Space n → ℝ)
    (hf : ∀ x ∈ D, ContDiffAt ℝ 1 f x) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D f (fun x i => fderiv ℝ f x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
  intro i φ hφ hc hs
  have hh := Wiener.LocalEnergy.Degenerate.compact_spatial_test_local_integration_by_parts f φ
    (fun x hx => hf x (hs hx)) hφ hc (PParabolic.FunctionSpaces.Internal.basisVec i)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact hh
  · intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)),mul_zero]
  · intro x hx
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hs h)),zero_apply,mul_zero]

/-- A locally C1 joint function has a continuous actual spatial gradient
at each point of its C1 domain. -/
private theorem local_contDiff_continuousAt_spatialGradient {n : ℕ} {f : PParabolic.Space n × ℝ → ℝ}
    {z : PParabolic.Space n × ℝ} (hf : ContDiffAt ℝ 1 f z) :
    ContinuousAt (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) z := by
  change ContinuousAt (fun y => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ f y (PParabolic.FunctionSpaces.Internal.basisVec i,0))) z
  apply (PParabolic.HilbertVec.ofVecL n).continuous.continuousAt.comp
  apply continuousAt_pi.mpr
  intro i
  exact (hf.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

/-- Continuity on an actual compact set supplies honest Lp membership on
that set, with no global extension requirement. -/
private theorem continuousOn_memLp_compact {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [SecondCountableTopology E]
    (q : ℝ≥0∞) {K : Set (PParabolic.Space n × ℝ)} (hK : IsCompact K)
    {f : PParabolic.Space n × ℝ → E} (hf : ContinuousOn f K) : MemLp f q (volume.restrict K) := by
  let : IsFiniteMeasure ((volume : Measure (PParabolic.Space n × ℝ)).restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable hK.measurableSet) C
    ((ae_restrict_mem hK.measurableSet).mono (fun z hz => hC z hz))

/-- Raw local energy follows from local C1 regularity on exactly the given
open set; no regularity at an excluded source boundary is imposed. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.local_contDiff_hasEnergyOnOpen {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ∀ z ∈ U, ContDiffAt ℝ 1 f z) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U f (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) := by
  have hfc : ContinuousOn f U := fun z hz => (hf z hz).continuousAt.continuousWithinAt
  have hgc : ContinuousOn (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) U :=
    fun z hz => (Wiener.LocalEnergy.Degenerate.local_contDiff_continuousAt_spatialGradient (hf z hz)).continuousWithinAt
  refine ⟨hfc.aestronglyMeasurable hU.measurableSet,hgc.aestronglyMeasurable hU.measurableSet,?_⟩
  intro D _hD hc a b _hab hDU
  let K := closure D ×ˢ Icc a b
  have hK : IsCompact K := hc.prod isCompact_Icc
  have hmono : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume.restrict K := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    exact Measure.restrict_mono (Set.prod_mono subset_closure Ioo_subset_Icc_self) le_rfl
  refine ⟨(Wiener.LocalEnergy.Degenerate.continuousOn_memLp_compact p.q hK (hfc.mono hDU)).mono_measure hmono,
    (Wiener.LocalEnergy.Degenerate.continuousOn_memLp_compact p.q hK (hgc.mono hDU)).mono_measure hmono,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hsec : ∀ x ∈ D, ContDiffAt ℝ 1 (fun y : PParabolic.Space n => f (y,t)) x := by
    intro x hx
    have hz := hf (x,t) (hDU ⟨subset_closure hx,Ioo_subset_Icc_self ht⟩)
    have hi : ContDiff ℝ 1 (fun y : PParabolic.Space n => (y,t)) := contDiff_id.prodMk contDiff_const
    simpa only [Function.comp_apply] using! hz.comp x hi.contDiffAt
  have hh := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.local_contDiff_hasWeakGradient D (fun x => f (x,t)) hsec
  have he : (fun x i => fderiv ℝ (fun y : PParabolic.Space n => f (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) =ᵐ[volume.restrict D]
      (fun x i => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x,t) i) := by
    filter_upwards [ae_restrict_mem _hD.measurableSet] with x hx
    funext i
    have hd := (hf (x,t) (hDU ⟨subset_closure hx,Ioo_subset_Icc_self ht⟩)).differentiableAt one_ne_zero
    have hincl : HasFDerivAt (fun y : PParabolic.Space n => (y,t))
        ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ)) x := by
      simpa only [id_eq] using! ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x))
    have hj : HasFDerivAt (fun y : PParabolic.Space n => f (y,t))
        ((fderiv ℝ f (x,t)).comp ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ))) x := by
      simpa only [Function.comp_apply] using! hd.hasFDerivAt.comp x hincl
    rw [hj.fderiv]
    rfl
  exact (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hh) (Eventually.of_forall (fun _ => rfl))
    (fun i => he.mono (fun _ hx => congrFun hx i)))
/-- Local C1 regularity of the fixed width/profile formula at every valid
positive-time source point, including the lifetime endpoint. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateau_layer_formula {n : ℕ} {p K b s R t : ℝ}
    (hp : 2 < p) (hK : 0 < K) (hb : 0 < b) (ht : s < t)
    (hw : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s t < R) (x : PParabolic.Space n) :
    ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ =>
      b*(max (1-((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s y.2)^2) 0)^((p-1)/(p-2))) (x,t) := by
  have hbase : 0 < K*b^(p-2)*(t-s) :=
    mul_pos (mul_pos hK (Real.rpow_pos_of_pos hb _)) (sub_pos.mpr ht)
  have hl : ContDiffAt ℝ 1 (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s) t := by
    exact ((contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).rpow_const_of_ne hbase.ne')
  exact Wiener.LocalEnergy.Degenerate.contDiffAt_positive_profile hp (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s) hl
    (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb ht) hw
/-- Scalar derivative of the extended profile, including its zero region. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_extended_plateau_profile {p z : ℝ} (hp : 2 < p) :
    HasDerivAt (fun a : ℝ => (max (1-a^2) 0)^((p-1)/(p-2)))
      (-(2*((p-1)/(p-2))*z*(max (1-z^2) 0)^((p-1)/(p-2)-1))) z := by
  have hg : 1 < (p-1)/(p-2) := by
    apply (lt_div_iff₀ (sub_pos.mpr hp)).mpr
    linarith only []
  have h := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_positive_rpow hg).comp z
    ((hasDerivAt_const z (1 : ℝ)).sub ((hasDerivAt_id z).pow 2))
  convert! h using 1
  simp only [id_eq,Pi.sub_apply,Pi.pow_apply]
  ring

/-- The actual spatial gradient formula holds across the front and in the
zero region, wherever the radial coordinate is nonzero. -/
private theorem extended_plateau_spatialGradient {n : ℕ} {p b R : ℝ} (hp : 2 < p)
    (ell : ℝ → ℝ) {x : PParabolic.Space n} {t : ℝ} (hx : 0 < PParabolic.spatialLength x)
    (hl : ContDiffAt ℝ 1 ell t) (hl0 : 0 < ell t) (hlR : ell t < R) :
    let F := fun y : PParabolic.Space n × ℝ => b*(max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p-1)/(p-2))
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F (x,t) =
      ((2*b*((p-1)/(p-2))/ell t)*((R-PParabolic.spatialLength x)/ell t)*
        (max (1-((R-PParabolic.spatialLength x)/ell t)^2) 0)^((p-1)/(p-2)-1)/PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x := by
  let F := fun y : PParabolic.Space n × ℝ => b*(max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p-1)/(p-2))
  have hF : DifferentiableAt ℝ F (x,t) :=
    (contDiffAt_positive_profile hp ell hl hl0 hlR).differentiableAt one_ne_zero
  have hr := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_spatialLength hx
  have hq := (hr.const_sub R).mul_const (ell t)⁻¹
  have hq' : HasFDerivAt (fun y : PParabolic.Space n => (R-PParabolic.spatialLength y)/ell t)
      ((ell t)⁻¹ • (-fderiv ℝ (fun y : PParabolic.Space n => PParabolic.spatialLength y) x)) x := by
    simpa only [div_eq_mul_inv,hr.fderiv,smul_eq_mul] using! hq
  have hprof := ((PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_extended_plateau_profile hp).comp_hasFDerivAt x hq').const_mul b
  have hdsec : HasFDerivAt (fun y : PParabolic.Space n => F (y,t))
      (b • (-(2*((p-1)/(p-2))*((R-PParabolic.spatialLength x)/ell t)*
        (max (1-((R-PParabolic.spatialLength x)/ell t)^2) 0)^((p-1)/(p-2)-1))) •
        (ell t)⁻¹ • (-fderiv ℝ (fun y : PParabolic.Space n => PParabolic.spatialLength y) x)) x := by
    simpa only [Function.comp_apply,F] using! hprof
  have hincl : HasFDerivAt (fun y : PParabolic.Space n => (y,t))
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ)) x := by
    simpa only [id_eq] using! ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x))
  have hj : HasFDerivAt (fun y : PParabolic.Space n => F (y,t))
      ((fderiv ℝ F (x,t)).comp ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ))) x := by
    simpa only [Function.comp_apply] using! hF.hasFDerivAt.comp x hincl
  apply PiLp.ext
  intro i
  have hh := congrArg (fun L : PParabolic.Space n →L[ℝ] ℝ => L (PParabolic.FunctionSpaces.Internal.basisVec i)) (hj.unique hdsec)
  change PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F (x,t) i = _
  change PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F (x,t) i =
    b * (-(2*((p-1)/(p-2))*((R-PParabolic.spatialLength x)/ell t)*
        (max (1-((R-PParabolic.spatialLength x)/ell t)^2) 0)^((p-1)/(p-2)-1)) *
      ((ell t)⁻¹ * (-fderiv ℝ (fun y : PParabolic.Space n => PParabolic.spatialLength y) x (PParabolic.FunctionSpaces.Internal.basisVec i)))) at hh
  rw [hh,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.fderiv_spatialLength_basis hx]
  change _ = ((2*b*((p-1)/(p-2))/ell t)*((R-PParabolic.spatialLength x)/ell t)*
    (max (1-((R-PParabolic.spatialLength x)/ell t)^2) 0)^((p-1)/(p-2)-1)/PParabolic.spatialLength x)*x i
  ring

/-- Nonnegative radial flux formula includes the zero-gradient case. -/
private theorem pFlux_unit_radial_nonneg {n : ℕ} (p : PParabolic.Exponent) {x : PParabolic.Space n} {c : ℝ}
    (hx : 0 < PParabolic.spatialLength x) (hc : 0 ≤ c) :
    PParabolic.Equation.pFlux p ((c/PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x) =
      (c^(p.val-1)/PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x := by
  rcases eq_or_lt_of_le hc with h | h
  · rw [← h,zero_div,zero_smul,PParabolic.Equation.Internal.pFlux_zero,Real.zero_rpow (sub_pos.mpr p.one_lt).ne',zero_div,zero_smul]
  · exact pFlux_unit_radial p hx h

/-- A single explicit flux formula crosses the moving front. The exponent
of its positive part is gamma>1, so no spatial interface measure is hidden. -/
private theorem extended_plateau_pFlux {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    {b R : ℝ} (hb : 0 < b) (ell : ℝ → ℝ) {x : PParabolic.Space n} {t : ℝ}
    (hx : 0 < PParabolic.spatialLength x) (hxR : PParabolic.spatialLength x < R)
    (hl : ContDiffAt ℝ 1 ell t) (hl0 : 0 < ell t) (hlR : ell t < R) :
    let F := fun y : PParabolic.Space n × ℝ => b*(max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p.val-1)/(p.val-2))
    PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F (x,t)) =
      ((2*b*((p.val-1)/(p.val-2))/ell t)^(p.val-1)*((R-PParabolic.spatialLength x)/ell t)^(p.val-1)*
        (max (1-((R-PParabolic.spatialLength x)/ell t)^2) 0)^((p.val-1)/(p.val-2))/PParabolic.spatialLength x) • PParabolic.HilbertVec.ofVec x := by
  have hg : 0 < (p.val-1)/(p.val-2) := div_pos (sub_pos.mpr p.one_lt) (sub_pos.mpr hp)
  have hc : 0 < 2*b*((p.val-1)/(p.val-2))/ell t := div_pos (mul_pos (mul_pos (by norm_num) hb) hg) hl0
  have hz : 0 < (R-PParabolic.spatialLength x)/ell t := div_pos (sub_pos.mpr hxR) hl0
  have he : (((p.val-1)/(p.val-2))-1)*(p.val-1) = (p.val-1)/(p.val-2) := by
    field_simp [(sub_pos.mpr hp).ne']
    ring
  dsimp only
  rw [extended_plateau_spatialGradient hp ell hx hl hl0 hlR,
    pFlux_unit_radial_nonneg p hx (mul_nonneg (mul_pos hc hz).le (Real.rpow_nonneg (le_max_right _ _) _)),
    Real.mul_rpow (mul_pos hc hz).le (Real.rpow_nonneg (le_max_right _ _) _),
    Real.mul_rpow hc.le hz.le,← Real.rpow_mul (le_max_right _ _),he]
/-- The Euclidean radial coordinate is smooth off the centre in joint space. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_joint_spatialLength {n : ℕ} {x : PParabolic.Space n} {t : ℝ}
    (hx : 0 < PParabolic.spatialLength x) :
    ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) (x,t) := by
  have hxv : PParabolic.HilbertVec.ofVec x ≠ 0 := by
    intro he
    have hz : PParabolic.spatialLength x = 0 := by rw [PParabolic.Analysis.spatialLength_eq_norm,he,norm_zero]
    exact hx.ne' hz
  simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
  have hv : ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec y.1) (x,t) :=
    ((PParabolic.HilbertVec.ofVecL n).contDiff.comp contDiff_fst).contDiffAt
  exact hv.norm ℝ hxv

/-- The actual flux is C1 through the moving front at every noncentral
interior source point. This follows from its positive-power formula. -/
private theorem contDiffAt_extended_plateau_pFlux {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    {b R : ℝ} (hb : 0 < b) (ell : ℝ → ℝ) {x : PParabolic.Space n} {t : ℝ}
    (hx : 0 < PParabolic.spatialLength x) (hxR : PParabolic.spatialLength x < R)
    (hl : ContDiffAt ℝ 1 ell t) (hl0 : 0 < ell t) (hlR : ell t < R) :
    let F := fun y : PParabolic.Space n × ℝ => b*(max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p.val-1)/(p.val-2))
    ContDiffAt ℝ 1 (fun y => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F y)) (x,t) := by
  let F := fun y : PParabolic.Space n × ℝ => b*(max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p.val-1)/(p.val-2))
  let r := fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1
  let w := fun y : PParabolic.Space n × ℝ => ell y.2
  let z := fun y : PParabolic.Space n × ℝ => (R-r y)/w y
  let gamma := (p.val-1)/(p.val-2)
  have hg : 1 < gamma := by
    apply (lt_div_iff₀ (sub_pos.mpr hp)).mpr
    linarith only []
  have hr : ContDiffAt ℝ 1 r (x,t) := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_joint_spatialLength hx
  have hw : ContDiffAt ℝ 1 w (x,t) := by
    simpa only [Function.comp_apply] using! hl.comp (x,t) contDiffAt_snd
  have hz : ContDiffAt ℝ 1 z (x,t) := by
    simpa only [z,div_eq_mul_inv] using! (contDiffAt_const (c := R)).sub hr |>.mul (hw.inv hl0.ne')
  have hz0 : 0 < z (x,t) := div_pos (sub_pos.mpr hxR) hl0
  have hc0 : 0 < 2*b*gamma/w (x,t) := div_pos (mul_pos (mul_pos (by norm_num) hb) (lt_trans zero_lt_one hg)) hl0
  have hcoef : ContDiffAt ℝ 1 (fun y => (2*b*gamma/w y)^(p.val-1)) (x,t) := by
    have hh := (contDiffAt_const (c := 2*b*gamma)).mul (hw.inv hl0.ne')
    simpa only [div_eq_mul_inv] using! hh.rpow_const_of_ne hc0.ne'
  have harg : ContDiffAt ℝ 1 (fun y => 1-(z y)^2) (x,t) :=
    contDiffAt_const.sub (hz.pow 2)
  have hpow : ContDiffAt ℝ 1 (fun y => (max (1-(z y)^2) 0)^gamma) (x,t) := by
    simpa only [Function.comp_apply] using! (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiff_positive_rpow hg).contDiffAt.comp (x,t) harg
  have hscalar : ContDiffAt ℝ 1 (fun y =>
      (2*b*gamma/w y)^(p.val-1)*(z y)^(p.val-1)*(max (1-(z y)^2) 0)^gamma/r y) (x,t) := by
    simpa only [div_eq_mul_inv] using!
      ((hcoef.mul (hz.rpow_const_of_ne hz0.ne')).mul hpow).mul (hr.inv hx.ne')
  have hvec : ContDiffAt ℝ 1 (fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec y.1) (x,t) :=
    ((PParabolic.HilbertVec.ofVecL n).contDiff.comp contDiff_fst).contDiffAt
  have hformula := hscalar.smul hvec
  have hlnear : ∀ᶠ y : PParabolic.Space n × ℝ in 𝓝 (x,t), ContDiffAt ℝ 1 ell y.2 :=
    (show ContinuousAt (fun y : PParabolic.Space n × ℝ => y.2) (x,t) from continuous_snd.continuousAt).eventually
      (hl.eventually (by simp))
  have heq : (fun y => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F y)) =ᶠ[𝓝 (x,t)]
      (fun y => ((2*b*gamma/w y)^(p.val-1)*(z y)^(p.val-1)*
        (max (1-(z y)^2) 0)^gamma/r y) • PParabolic.HilbertVec.ofVec y.1) := by
    filter_upwards [hlnear,hr.continuousAt.eventually (Ioo_mem_nhds hx hxR),
      hw.continuousAt.eventually (Ioo_mem_nhds hl0 hlR)] with y hly hry hwy
    exact extended_plateau_pFlux p hp hb ell hry.1 hry.2 hly hwy.1 hwy.2
  exact hformula.congr_of_eventuallyEq heq
/-- The actual ambient profile is locally zero strictly behind its front. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.extended_plateau_eventually_zero {n : ℕ} {p b R : ℝ} (hp : 2 < p)
    (ell : ℝ → ℝ) {x : PParabolic.Space n} {t : ℝ} (hl : ContinuousAt ell t)
    (hl0 : 0 < ell t) (hcore : PParabolic.spatialLength x+ell t < R) :
    (fun y : PParabolic.Space n × ℝ => b*(max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p-1)/(p-2))) =ᶠ[𝓝 (x,t)]
      (fun _ => (0 : ℝ)) := by
  have hr : Continuous (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) := by
    simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp continuous_fst).norm
  have hw : ContinuousAt (fun y : PParabolic.Space n × ℝ => ell y.2) (x,t) := hl.comp continuous_snd.continuousAt
  have hnear := (hr.continuousAt.add hw).eventually (Iio_mem_nhds hcore)
  have hg : 0 < (p-1)/(p-2) := div_pos (by linarith only [hp]) (sub_pos.mpr hp)
  filter_upwards [hnear,hw.eventually (Ioi_mem_nhds hl0)] with y hy hwy
  change PParabolic.spatialLength y.1+ell y.2 < R at hy
  rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_zero hg hwy (by linarith only [hy]),mul_zero]

/-- Local equality to zero transfers to the actual spatial flux. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.eventually_zero_spatial_pFlux {n : ℕ} (p : PParabolic.Exponent)
    {f : PParabolic.Space n × ℝ → ℝ} {y : PParabolic.Space n × ℝ}
    (hf : f =ᶠ[𝓝 y] (fun _ => (0 : ℝ))) :
    (fun z => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z)) =ᶠ[𝓝 y] (fun _ => (0 : PParabolic.HilbertVec n)) := by
  have hd := hf.fderiv (𝕜 := ℝ)
  filter_upwards [hd] with z hz
  have hg : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z = 0 := by
    apply PiLp.ext
    intro i
    change fderiv ℝ f z (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
    rw [hz]
    exact (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) z).fderiv ▸ rfl
  rw [hg,PParabolic.Equation.Internal.pFlux_zero]

/-- Flux C1 regularity on the whole interior source ball, including its
centre and moving front, follows from the exact extended flux formula. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateau_flux {n : ℕ} (p : PParabolic.Exponent) (hp : 2 < p.val)
    {b R : ℝ} (hb : 0 < b) (ell : ℝ → ℝ) {x : PParabolic.Space n} {t : ℝ}
    (hxR : PParabolic.spatialLength x < R) (hl : ContDiffAt ℝ 1 ell t)
    (hl0 : 0 < ell t) (hlR : ell t < R) :
    let F := fun y : PParabolic.Space n × ℝ => b*(max (1-((R-PParabolic.spatialLength y.1)/ell y.2)^2) 0)^((p.val-1)/(p.val-2))
    ContDiffAt ℝ 1 (fun y => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient F y)) (x,t) := by
  by_cases hx : PParabolic.spatialLength x = 0
  · have he := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.extended_plateau_eventually_zero (b := b) hp ell hl.continuousAt hl0 (by rw [hx,zero_add]; exact hlR)
    exact contDiffAt_const.congr_of_eventuallyEq (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.eventually_zero_spatial_pFlux p he)
  · have hx0 : 0 < PParabolic.spatialLength x := lt_of_le_of_ne (by rw [PParabolic.Analysis.spatialLength_eq_norm]; exact norm_nonneg _) (Ne.symm hx)
    exact Wiener.LocalEnergy.Degenerate.contDiffAt_extended_plateau_pFlux p hp hb ell hx0 hxR hl hl0 hlR
/-- The moving front is a genuine space-time null set: every spatial point
meets the strictly increasing positive-time width at most once. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_front_volume_zero {n : ℕ} {p K b : ℝ}
    (hp : 0 < p) (hK : 0 < K) (hb : 0 < b) (R s : ℝ) :
    volume {y : PParabolic.Space n × ℝ | s < y.2 ∧ PParabolic.spatialLength y.1 = R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s y.2} = 0 := by
  have hc : 0 < K*b^(p-2) := mul_pos hK (Real.rpow_pos_of_pos hb _)
  have hw : Continuous (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s) :=
    (continuous_const.mul (continuous_id.sub continuous_const)).rpow_const
      (fun _ => Or.inr (one_div_pos.mpr hp).le)
  have hr : Continuous (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) := by
    simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact ((PParabolic.HilbertVec.ofVecL n).continuous.comp continuous_fst).norm
  have hm : MeasurableSet {y : PParabolic.Space n × ℝ | s < y.2 ∧ PParabolic.spatialLength y.1 = R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s y.2} :=
    (isOpen_lt continuous_const continuous_snd).measurableSet.inter
      (isClosed_eq hr (continuous_const.sub (hw.comp continuous_snd))).measurableSet
  rw [Measure.volume_eq_prod,Measure.measure_prod_null hm]
  apply Eventually.of_forall
  intro x
  apply Set.Subsingleton.measure_zero
  intro t ht u hu
  have he : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s t = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s u := by
    change s < t ∧ PParabolic.spatialLength x = R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s t at ht
    change s < u ∧ PParabolic.spatialLength x = R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s u at hu
    linarith only [ht.2,hu.2]
  have ht0 : 0 ≤ K*b^(p-2)*(t-s) := (mul_pos hc (sub_pos.mpr ht.1)).le
  have hu0 : 0 ≤ K*b^(p-2)*(u-s) := (mul_pos hc (sub_pos.mpr hu.1)).le
  have he' := (Real.rpow_left_inj ht0 hu0 (one_div_ne_zero hp.ne')).mp he
  have hsub := mul_left_cancel₀ hc.ne' he'
  linarith only [hsub]
/-- Joint differentiation and differentiation of the fixed-time spatial
section agree when the joint function is differentiable. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.fderiv_spatial_section_apply {n : ℕ} {f : PParabolic.Space n × ℝ → ℝ}
    {y : PParabolic.Space n × ℝ} (hf : DifferentiableAt ℝ f y) (v : PParabolic.Space n) :
    fderiv ℝ (fun x => f (x,y.2)) y.1 v = fderiv ℝ f y (v,0) := by
  have hi : HasFDerivAt (fun x : PParabolic.Space n => (x,y.2))
      ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ)) y.1 := by
    simpa only [id_eq] using! ((hasFDerivAt_id (𝕜 := ℝ) y.1).prodMk (hasFDerivAt_const y.2 y.1))
  have hh : HasFDerivAt (fun x : PParabolic.Space n => f (x,y.2))
      ((fderiv ℝ f y).comp ((ContinuousLinearMap.id ℝ (PParabolic.Space n)).prod (0 : PParabolic.Space n →L[ℝ] ℝ))) y.1 := by
    simpa only [Function.comp_apply,Prod.mk.eta] using! hf.hasFDerivAt.comp y.1 hi
  rw [hh.fderiv]
  rfl

/-- A genuine local classical supersolution with C1 spatial flux satisfies
the original Raw weak sign. The pointwise sign may hold almost everywhere. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.raw_supersolution_of_local_classical {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : ∀ y ∈ U, ContDiffAt ℝ 1 f y)
    (hflux : ∀ y ∈ U, ContDiffAt ℝ 1 (fun z => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z)) y)
    (hsign : ∀ᵐ y ∂volume.restrict U,
      0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f y - ∑ i : Fin n,
        fderiv ℝ (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f (x,y.2)) i) y.1 (PParabolic.FunctionSpaces.Internal.basisVec i)) :
    PParabolic.IsWeakSupersolutionWith p U f (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) := by
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.local_contDiff_hasEnergyOnOpen p U hU f hf,?_⟩
  intro φ hn
  let psi : PParabolic.Space n × ℝ → ℝ := φ.val
  let J := fun z => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f z)
  let Ji := fun i : Fin n => fun z : PParabolic.Space n × ℝ => J z i
  have hpsi := φ.property.1
  have hc := φ.property.2.1
  have hs := φ.property.2.2
  have hfi : ∀ i : Fin n, ∀ y ∈ U, ContDiffAt ℝ 1 (Ji i) y := by
    intro i y hy
    exact (contDiffAt_piLp 2).mp (hflux y hy) i
  have htime := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.compact_test_local_integration_by_parts f psi
    (fun y hy => hf y (hs hy)) hpsi hc (0,1)
  change Integrable (fun y => f y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative psi y) volume ∧
    Integrable (fun y => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f y*psi y) volume ∧
    (∫ y, f y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative psi y) = -(∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f y*psi y) at htime
  have hspace (i : Fin n) := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.compact_test_local_integration_by_parts (Ji i) psi
    (fun y hy => hfi i y (hs hy)) hpsi hc (PParabolic.FunctionSpaces.Internal.basisVec i,0)
  have heqG (y : PParabolic.Space n × ℝ) : inner ℝ (J y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient psi y) =
      ∑ i : Fin n, Ji i y*fderiv ℝ psi y (PParabolic.FunctionSpaces.Internal.basisVec i,0) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply,conj_trivial,PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  have hgrad : Integrable (fun y => ∑ i : Fin n, Ji i y*fderiv ℝ psi y (PParabolic.FunctionSpaces.Internal.basisVec i,0)) volume :=
    integrable_finsetSum Finset.univ (fun i _ => (hspace i).1)
  have hdiv : Integrable (fun y => ∑ i : Fin n, fderiv ℝ (Ji i) y (PParabolic.FunctionSpaces.Internal.basisVec i,0)*psi y) volume :=
    integrable_finsetSum Finset.univ (fun i _ => (hspace i).2.1)
  have ht : (∫ y, -f y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative psi y) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f y*psi y := by
    simp_rw [neg_mul]
    rw [integral_neg,htime.2.2,neg_neg]
  have hneg : Integrable (fun y => -f y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative psi y) volume := by
    simpa only [neg_mul] using! htime.1.neg
  have hid : (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) psi y) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f y*psi y-
        ∑ i : Fin n, fderiv ℝ (Ji i) y (PParabolic.FunctionSpaces.Internal.basisVec i,0)*psi y := by
    change (∫ y, -f y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative psi y+inner ℝ (J y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient psi y)) = _
    simp_rw [heqG]
    rw [integral_add hneg hgrad,ht,
      integral_finsetSum _ (fun i _ => (hspace i).1)]
    simp_rw [(hspace _).2.2]
    rw [integral_sub htime.2.1 hdiv,integral_finsetSum _ (fun i _ => (hspace i).2.1)]
    simp only [Finset.sum_neg_distrib,sub_eq_add_neg]
  have hwhole : ∀ᵐ y ∂(volume : Measure (PParabolic.Space n × ℝ)), y ∈ U →
      0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f y-∑ i : Fin n,
        fderiv ℝ (fun x : PParabolic.Space n => J (x,y.2) i) y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) :=
    (ae_restrict_iff' hU.measurableSet).mp hsign
  have hnon : ∀ᵐ y ∂(volume : Measure (PParabolic.Space n × ℝ)),
      0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f y*psi y-
        ∑ i : Fin n, fderiv ℝ (Ji i) y (PParabolic.FunctionSpaces.Internal.basisVec i,0)*psi y := by
    filter_upwards [hwhole] with y hy
    by_cases hyU : y ∈ U
    · have he (i : Fin n) : fderiv ℝ (Ji i) y (PParabolic.FunctionSpaces.Internal.basisVec i,0) =
          fderiv ℝ (fun x : PParabolic.Space n => J (x,y.2) i) y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) :=
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.fderiv_spatial_section_apply ((hfi i y hyU).differentiableAt one_ne_zero) (PParabolic.FunctionSpaces.Internal.basisVec i)).symm
      rw [← Finset.sum_mul,← sub_mul]
      simp_rw [he]
      exact mul_nonneg (hy hyU) (hn y)
    · have hz : psi y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hyU (hs h))
      simp only [hz,mul_zero,Finset.sum_const_zero,sub_self,le_refl]
  change 0 ≤ ∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p f (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f) psi y
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [hid]
    exact integral_nonneg_of_ae hnon
  · intro y hy
    have hd : fderiv ℝ psi y = 0 := fderiv_of_notMem_tsupport ℝ (fun h => hy (hs h))
    have ht0 : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative psi y = 0 := by
      change fderiv ℝ psi y (0,1) = 0
      rw [hd,zero_apply]
    have hg0 : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient psi y = 0 := by
      apply PiLp.ext
      intro i
      change fderiv ℝ psi y (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
      rw [hd,zero_apply]
    rw [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,ht0,hg0,mul_zero,inner_zero_right,zero_add]
/-- Smoothness of the width at every strictly positive source time. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateauLayerWidth {p K b s t : ℝ}
    (hK : 0 < K) (hb : 0 < b) (ht : s < t) :
    ContDiffAt ℝ 1 (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p K b s) t := by
  have hbase : 0 < K*b^(p-2)*(t-s) :=
    mul_pos (mul_pos hK (Real.rpow_pos_of_pos hb _)) (sub_pos.mpr ht)
  exact (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).rpow_const_of_ne hbase.ne'
/-- Uniformly bounded pointwise-continuous measurable families give continuous
actual finite-p Lp classes on a finite measure space. -/
private theorem continuous_bounded_toLp {α T E : Type*} [MeasurableSpace α]
    [TopologicalSpace T] [FirstCountableTopology T] [NormedAddCommGroup E]
    (mu : Measure α) [IsFiniteMeasure mu] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    (hq0 : q ≠ 0) (hqtop : q ≠ ∞) (f : T → α → E)
    (hm : ∀ t, AEStronglyMeasurable (f t) mu)
    (hc : ∀ᵐ x ∂mu, Continuous (fun t => f t x)) (B : ℝ)
    (hb : ∀ t, ∀ᵐ x ∂mu, ‖f t x‖ ≤ B) :
    Continuous (fun t => (MemLp.of_bound (p := q) (hm t) B (hb t)).toLp (f t)) := by
  have hqpos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  apply continuous_iff_continuousAt.mpr
  intro t
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f
    (fun t => MemLp.of_bound (p := q) (hm t) B (hb t)) (f t) (MemLp.of_bound (p := q) (hm t) B (hb t))).mpr
  have hmeas : ∀ᶠ v in 𝓝 t, AEMeasurable (fun x => ‖f v x-f t x‖ₑ^q.toReal) mu :=
    Eventually.of_forall (fun v => ((hm v).sub (hm t)).enorm.pow_const _)
  have hbound : ∀ᶠ v in 𝓝 t, ∀ᵐ x ∂mu,
      ‖f v x-f t x‖ₑ^q.toReal ≤ (ENNReal.ofReal (2*B))^q.toReal := by
    apply Eventually.of_forall
    intro v
    filter_upwards [hb v,hb t] with x hv ht
    apply ENNReal.rpow_le_rpow _ ENNReal.toReal_nonneg
    rw [← ofReal_norm]
    apply ENNReal.ofReal_le_ofReal
    exact (norm_sub_le _ _).trans (by linarith only [hv,ht])
  have hfin : (∫⁻ _ : α, (ENNReal.ofReal (2*B))^q.toReal ∂mu) ≠ ∞ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
      (measure_ne_top _ _)
  have hlim : ∀ᵐ x ∂mu, Tendsto (fun v => ‖f v x-f t x‖ₑ^q.toReal) (𝓝 t) (𝓝 0) := by
    filter_upwards [hc] with x hx
    have hcx : ContinuousAt (fun v => f v x-f t x) t := hx.continuousAt.sub continuousAt_const
    have hh := hcx.enorm.tendsto.ennrpow_const q.toReal
    simpa only [sub_self,enorm_zero,ENNReal.zero_rpow_of_pos hqpos] using hh
  have hi := tendsto_lintegral_filter_of_dominated_convergence'
    (fun _ : α => (ENNReal.ofReal (2*B))^q.toReal) hmeas hbound hfin hlim
  simp only [lintegral_zero] at hi
  have hh := hi.ennrpow_const (1/q.toReal)
  simp only [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hqpos)] at hh
  have heq (v : T) := eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop ((hm v).sub (hm t))
  simpa only [heq, Pi.sub_apply] using hh
/-- The literal positive-power profile has the global height bound b. -/
private theorem extended_plateau_height_bound {p b z : ℝ} (hp : 2 < p) (hb : 0 ≤ b) :
    ‖b*(max (1-z^2) 0)^((p-1)/(p-2))‖ ≤ b := by
  have hg : 0 < (p-1)/(p-2) := div_pos (by linarith only [hp]) (sub_pos.mpr hp)
  have ha : max (1-z^2) 0 ≤ 1 := max_le (by linarith only [sq_nonneg z]) zero_le_one
  have hpow := Real.rpow_le_one (le_max_right _ _) ha hg.le
  rw [Real.norm_of_nonneg (mul_nonneg hb (Real.rpow_nonneg (le_max_right _ _) _))]
  exact mul_le_of_le_one_right hb hpow
/-- The actual joint time derivative satisfies the scalar compact-time-test
identity at each spatial point through both closed time endpoints. -/
private theorem integral_time_pairing_local_c1 {n : ℕ} (f : PParabolic.Space n × ℝ → ℝ)
    {a c : ℝ} (hac : a < c)
    (hf : ∀ x : PParabolic.Space n, ∀ t ∈ Icc a c, ContDiffAt ℝ 1 f (x,t))
    (phi : ℝ → ℝ) (hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
    (hs : tsupport phi ⊆ Ioo a c) (x : PParabolic.Space n) :
    (∫ t in Ioo a c, f (x,t)*deriv phi t) =
      -(∫ t in Ioo a c, PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f (x,t)*phi t) := by
  have hfc : ContinuousOn (fun t => f (x,t)) (Icc a c) := by
    intro t ht
    have hh : ContinuousAt f (x,t) := (hf x t ht).continuousAt
    exact (ContinuousAt.comp (f := fun u : ℝ => (x,u)) hh
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hdc : ContinuousOn (fun t => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f (x,t)) (Icc a c) := by
    intro t ht
    have hh : ContinuousAt (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f) (x,t) :=
      ((hf x t ht).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
    exact (ContinuousAt.comp (f := fun u : ℝ => (x,u)) hh
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have hd : ∀ t ∈ Ioo a c, HasDerivAt (fun u => f (x,u)) (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative f (x,t)) t := by
    intro t ht
    have hi : HasDerivAt (fun u : ℝ => (x,u)) (0,1) t := by
      simpa only [id_eq] using! (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hh := (hf x t (Ioo_subset_Icc_self ht)).differentiableAt one_ne_zero |>.hasFDerivAt
    simpa only [Function.comp_apply,PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative] using! hh.comp_hasDerivAt t hi
  have hphi' : Continuous (deriv phi) := hphi.continuous_deriv (by simp)
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by rw [uIcc_of_le hac.le]; exact hfc)
    hphi.continuous.continuousOn
    (by simpa only [min_eq_left hac.le,max_eq_right hac.le] using hd)
    (fun t _ => (hphi.differentiable (by simp) t).hasDerivAt)
    (hdc.intervalIntegrable_of_Icc hac.le) (hphi'.intervalIntegrable a c)
  have ha0 : phi a = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (lt_irrefl a) (hs ht).1)
  have hc0 : phi c = 0 := image_eq_zero_of_notMem_tsupport (fun ht => (lt_irrefl c) (hs ht).2)
  rw [ha0,hc0,mul_zero,mul_zero,sub_self,zero_sub,
    intervalIntegral.integral_of_le hac.le,intervalIntegral.integral_of_le hac.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at hh
  exact hh
/-- A representative of the literal source object, with weak and energy-path
control through the lifetime endpoint, and differential identities only in
its valid annulus. Ambient values are not a second source definition. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_plateau_boundary_layer (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
      (∀ z a : ℝ, z ∈ Ioo 0 1 → a ∈ Icc 0 1 →
        let g := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val
        let bracket := -deriv (fun z => (g z)^(p.val-1)) z +
          (n-1 : ℝ)*a*(g z)^(p.val-1)
        bracket = (2*((p.val-1)/(p.val-2)))^(p.val-1) *
          z^(p.val-2)*(1-z^2)^((p.val-1)/(p.val-2)-1) *
          (p.val*((p.val-1)/(p.val-2))*z^2-(p.val-1)+(n-1 : ℝ)*a*z*(1-z^2)) ∧
        max bracket 0 ≤ C*z*g z) ∧
      ∀ b R s : ℝ, 0 < b → 0 < R →
        let S := s+(R/2)^p.val/(K*b^(p.val-2))
        PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s S = R/2 ∧
        (∀ t : ℝ, s < t → (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t ≤ R/2 ↔ t ≤ S)) ∧
        ∃ B : PParabolic.Space n × ℝ → ℝ,
        (∀ y : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerDomain (n := n) p.val K b s R,
          B y.val = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayer p.val K b s R y) ∧
        PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S)
          B (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B) ∧
        (∀ t ∈ Ioc s S, ∀ x : PParabolic.Space n, PParabolic.spatialLength x = R → B (x,t) = b) ∧
        (∀ x ∈ PParabolic.euclideanBall (n := n) R,
          Tendsto (fun t => B (x,t)) (𝓝[>] s) (𝓝 0)) ∧
        (∀ t ∈ Ioc s S, ∀ x : PParabolic.Space n,
          PParabolic.spatialLength x ≤ R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t → B (x,t) = 0) ∧
        (∀ y : PParabolic.Space n × ℝ,
          s < y.2 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 ≤ R/2 →
          PParabolic.spatialLength y.1 ∈ Ioo (R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) R →
          let l := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2
          let z := (R-PParabolic.spatialLength y.1)/l
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative B y =
            b * deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) y.2 / l * z *
              PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val z ∧
          (∑ i : Fin n, fderiv ℝ
            (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,y.2)) i) y.1 (PParabolic.FunctionSpaces.Internal.basisVec i)) =
            b^(p.val-1)/l^p.val *
              (-deriv (fun z => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val z)^(p.val-1)) z +
                (n-1 : ℝ)*l/PParabolic.spatialLength y.1*(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val z)^(p.val-1))) ∧
        (∀ t ∈ Ioc s S, ∀ x : PParabolic.Space n,
          PParabolic.spatialLength x = R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t →
            B (x,t) = 0 ∧ PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,t)) = 0) ∧
        (∀ a : ℝ, s < a → a < S →
          ∃ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) R) a S,
            (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime a S,
              (P t : PParabolic.Space n → ℝ) =ᵐ[volume.restrict (PParabolic.euclideanBall (n := n) R)]
                fun x => B (x,t.val)) ∧
            ∃ (z : PParabolic.FunctionSpaces.Evolution.Time a S → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R))
              (d : PParabolic.FunctionSpaces.Evolution.Time a S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
                (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)),
              PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
                (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) P z d) := by
  obtain ⟨C,hC,hscalar⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_plateau_scalar_bound n p.val hp
  let K := p.val*(C+1)
  have hK : 0 < K := mul_pos (lt_trans (by norm_num) hp) (by linarith only [hC])
  refine ⟨K,C,hK,hC,?_,?_⟩
  · intro z a hz ha
    exact ⟨PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_layer_bracket_factor n hp hz, hscalar z a hz ha⟩
  · intro b R s hb hR
    have hlife := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_layer_lifetime (lt_trans (by norm_num) hp) hK hb hR s
    refine ⟨hlife.1, hlife.2, ?_⟩
    let S := s+(R/2)^p.val/(K*b^(p.val-2))
    let B := fun y : PParabolic.Space n × ℝ =>
      b*(max (1-((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)^2) 0)^((p.val-1)/(p.val-2))
    have hgamma : 0 < (p.val-1)/(p.val-2) := div_pos (by linarith only [hp]) (by linarith only [hp])
    have hzero : ∀ t : ℝ, s < t → ∀ x : PParabolic.Space n,
        PParabolic.spatialLength x ≤ R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t → B (x,t) = 0 := by
      intro t ht x hx
      dsimp only [B]
      rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_zero hgamma (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb ht)
        (by linarith only [hx] : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t ≤ R-PParabolic.spatialLength x), mul_zero]
    have hagree : ∀ y : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerDomain (n := n) p.val K b s R,
        B y.val = PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayer p.val K b s R y := by
      intro y
      obtain ⟨_,_,_,_,hyR,hyt,_⟩ := y.property
      have hw := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos (p := p.val) hK hb hyt
      unfold PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayer
      split_ifs with hf
      · dsimp only [B]
        rw [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_positive_profile_active hw (sub_nonneg.mpr hyR)
          (by linarith only [hf] : R-PParabolic.spatialLength y.val.1 < PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.val.2)]
      · exact hzero y.val.2 hyt y.val.1 (le_of_not_gt hf)
    have hlateral : ∀ t ∈ Ioc s S, ∀ x : PParabolic.Space n, PParabolic.spatialLength x = R → B (x,t) = b := by
      intro t _ x hx
      dsimp only [B]
      rw [hx]
      norm_num
    have hinitial : ∀ x ∈ PParabolic.euclideanBall (n := n) R,
        Tendsto (fun t => B (x,t)) (𝓝[>] s) (𝓝 0) := by
      intro x hx
      have hxR : PParabolic.spatialLength x < R := hx
      have hwidth := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.tendsto_plateauLayerWidth_initial (lt_trans (by norm_num) hp) K b s).mono_left
        (show 𝓝[>] s ≤ 𝓝 s from nhdsWithin_le_nhds)
      have heq : (fun t => B (x,t)) =ᶠ[𝓝[>] s] (fun _ => (0 : ℝ)) := by
        filter_upwards [self_mem_nhdsWithin, hwidth.eventually (gt_mem_nhds (sub_pos.mpr hxR))] with t ht hw
        exact hzero t ht x (by linarith only [hw])
      exact tendsto_const_nhds.congr' heq.symm
    have hregular : ∀ y : PParabolic.Space n × ℝ, s < y.2 → PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 ≤ R/2 →
        ContDiffAt ℝ 1 B y := by
      intro y hyt hyw
      exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateau_layer_formula hp hK hb hyt (by linarith only [hyw,hR]) y.1
    refine ⟨B,hagree,?_,hlateral,hinitial,?_,?_,?_,?_⟩
    · have henergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S)
          B (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B) := by
        apply PParabolic.Regularity.Internal.LocalEnergy.Degenerate.local_contDiff_hasEnergyOnOpen p _ ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo) B
        intro y hy
        exact hregular y hy.2.1 ((hlife.2 y.2 hy.2.1).mpr hy.2.2.le)
      refine ⟨henergy,?_⟩
      have hannular : ∀ y : PParabolic.Space n × ℝ, y ∈ PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S →
          R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < PParabolic.spatialLength y.1 →
          0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative B y -
            ∑ i : Fin n, fderiv ℝ (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,y.2)) i)
              y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
        intro y hy hfront
        have hwle := (hlife.2 y.2 hy.2.1).mpr hy.2.2.le
        have hw := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos (p := p.val) hK hb hy.2.1
        have hrpos : 0 < PParabolic.spatialLength y.1 := by linarith only [hfront,hwle,hR]
        have hz : (R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 ∈ Ioo 0 1 :=
          ⟨div_pos (sub_pos.mpr hy.1) hw,(div_lt_one hw).mpr (by linarith only [hfront])⟩
        have ha : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2/PParabolic.spatialLength y.1 ∈ Icc 0 1 :=
          ⟨(div_pos hw hrpos).le,(div_le_one hrpos).mpr (by linarith only [hwle,hfront])⟩
        have hlen := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_spatialLength hrpos).differentiableAt
        have hwidth := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_plateauLayerWidth (p := p.val) hK hb hy.2.1).differentiableAt
        have htime := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_profile_time_identity p.val b R PParabolic.spatialLength (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s)
          y.1 y.2 (deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) y.2) hlen hwidth.hasDerivAt hw
          (sub_pos.mpr hy.1) (by linarith only [hfront])
        have hspace := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_profile_pLaplacian p hp hb (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s)
          hrpos hwidth hw hz
        change PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative B y = _ at htime
        change (∑ i : Fin n, fderiv ℝ (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,y.2)) i)
          y.1 (PParabolic.FunctionSpaces.Internal.basisVec i)) = _ at hspace
        rw [htime,hspace,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_time_coefficient (lt_trans (by norm_num) hp) hK hb hy.2.1]
        have hKp : C ≤ K/p.val := by
          dsimp only [K]
          rw [mul_div_cancel_left₀ _ (lt_trans (by norm_num) hp).ne']
          linarith only []
        have hscalar' := hscalar _ _ hz ha
        have hzg : 0 ≤ ((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)*
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val ((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) :=
          mul_nonneg hz.1.le (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope_pos hp hz).le
        have hbnd := (le_max_left _ (0 : ℝ)).trans hscalar'
        have hmul := mul_le_mul_of_nonneg_right hKp hzg
        have hcpos : 0 ≤ b^(p.val-1)/(PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)^p.val :=
          (div_pos (Real.rpow_pos_of_pos hb _) (Real.rpow_pos_of_pos hw _)).le
        have hbnd' :
            -deriv (fun z => (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val z)^(p.val-1))
                ((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) +
              (n-1 : ℝ)*PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2/PParabolic.spatialLength y.1*
                (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val ((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2))^(p.val-1) ≤
              K/p.val*((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)*
                PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val ((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) := by
          calc
            _ ≤ C*((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)*
                PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerSlope p.val ((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) := by
              simpa only [mul_div_assoc] using hbnd
            _ ≤ _ := by simpa only [mul_assoc] using hmul
        exact sub_nonneg.mpr (by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hbnd' hcpos)
      have hfluxreg : ∀ y ∈ PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S,
          ContDiffAt ℝ 1 (fun z => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B z)) y := by
        intro y hy
        have hwl := (hlife.2 y.2 hy.2.1).mpr hy.2.2.le
        exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateau_flux p hp hb (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) hy.1
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateauLayerWidth hK hb hy.2.1)
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb hy.2.1) (by linarith only [hwl,hR])
      have hfrontnull := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateau_front_volume_zero (n := n) (lt_trans (by norm_num) hp) hK hb R s
      have havoid := (measure_eq_zero_iff_ae_notMem).mp hfrontnull
      have hsign : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S),
          0 ≤ PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative B y-∑ i : Fin n,
            fderiv ℝ (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,y.2)) i) y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) := by
        filter_upwards [ae_restrict_of_ae havoid,
          ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo).measurableSet] with y hyfront hy
        by_cases hann : R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < PParabolic.spatialLength y.1
        · exact hannular y hy hann
        · have hcore : PParabolic.spatialLength y.1+PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < R := by
            have hne : PParabolic.spatialLength y.1 ≠ R-PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 := by
              intro he
              exact hyfront ⟨hy.2.1,he⟩
            have hh := lt_of_le_of_ne (le_of_not_gt hann) hne
            linarith only [hh]
          have hezero : B =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
            PParabolic.Regularity.Internal.LocalEnergy.Degenerate.extended_plateau_eventually_zero hp (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s)
              (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateauLayerWidth hK hb hy.2.1).continuousAt
              (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb hy.2.1) hcore
          have hdf : fderiv ℝ B y = 0 :=
            ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq hezero).fderiv
          have hdt : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative B y = 0 := by
            change fderiv ℝ B y (0,1) = 0
            rw [hdf,zero_apply]
          have hfzero := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.eventually_zero_spatial_pFlux p hezero
          have hsec : (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,y.2))) =ᶠ[𝓝 y.1]
              (fun _ => (0 : PParabolic.HilbertVec n)) :=
            (show ContinuousAt (fun x : PParabolic.Space n => (x,y.2)) y.1 from
              continuousAt_id.prodMk continuousAt_const).eventually hfzero
          have hdiv (i : Fin n) :
              fderiv ℝ (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,y.2)) i) y.1 (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
            have hcoord : (fun x : PParabolic.Space n => PParabolic.Equation.pFlux p (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,y.2)) i) =ᶠ[𝓝 y.1]
                (fun _ => (0 : ℝ)) := hsec.mono (fun _ he => congrArg (fun v : PParabolic.HilbertVec n => v i) he)
            rw [((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y.1).congr_of_eventuallyEq hcoord).fderiv,zero_apply]
          rw [hdt]
          simp only [hdiv,Finset.sum_const_zero,sub_self,le_refl]
      have hweak := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.raw_supersolution_of_local_classical p (PParabolic.euclideanBall (n := n) R ×ˢ Ioo s S)
        ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo) B
        (fun y hy => hregular y hy.2.1 ((hlife.2 y.2 hy.2.1).mpr hy.2.2.le)) hfluxreg hsign
      exact hweak.2
    · intro t ht x hx
      exact hzero t ht.1 x hx
    · intro y hyt hywidth hyann
      dsimp only
      refine ⟨?_,?_⟩
      · have hrpos : 0 < PParabolic.spatialLength y.1 := by linarith only [hyann.1,hywidth,hR]
        have hxvec : PParabolic.HilbertVec.ofVec y.1 ≠ 0 := by
          intro he
          have hz : PParabolic.spatialLength y.1 = 0 := by rw [PParabolic.Analysis.spatialLength_eq_norm, he, norm_zero]
          linarith only [hrpos,hz]
        have hlen : DifferentiableAt ℝ (fun x : PParabolic.Space n => PParabolic.spatialLength x) y.1 := by
          simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
          exact (PParabolic.HilbertVec.ofVecL n).differentiableAt.norm ℝ hxvec
        have hl : HasDerivAt (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s)
            (deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) y.2) y.2 :=
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_plateauLayerWidth (p := p.val) hK hb hyt).differentiableAt.hasDerivAt
        exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_profile_time_identity p.val b R PParabolic.spatialLength (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s)
          y.1 y.2 (deriv (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) y.2) hlen hl
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos hK hb hyt) (sub_pos.mpr hyann.2) (by linarith only [hyann.1])
      · have hrpos : 0 < PParabolic.spatialLength y.1 := by linarith only [hyann.1,hywidth,hR]
        have hw := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos (p := p.val) hK hb hyt
        have hz : (R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 ∈ Ioo 0 1 :=
          ⟨div_pos (sub_pos.mpr hyann.2) hw,
            (div_lt_one hw).mpr (by linarith only [hyann.1])⟩
        exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.positive_profile_pLaplacian p hp hb (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) hrpos
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_plateauLayerWidth (p := p.val) hK hb hyt).differentiableAt hw hz
    · intro t ht x hx
      refine ⟨hzero t ht.1 x (by rw [hx]),?_⟩
      have hw := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth_pos (p := p.val) hK hb ht.1
      have hwle : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t ≤ R/2 := hlife.2 t ht.1 |>.mpr ht.2
      have hr0 : 0 < PParabolic.spatialLength x := by rw [hx]; linarith only [hwle,hR]
      have hxvec : PParabolic.HilbertVec.ofVec x ≠ 0 := by
        intro he
        have hz : PParabolic.spatialLength x = 0 := by rw [PParabolic.Analysis.spatialLength_eq_norm, he, norm_zero]
        linarith only [hr0,hz]
      have hvec : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec y.1) (x,t) :=
        (PParabolic.HilbertVec.ofVecL n).differentiableAt.comp (x,t) differentiableAt_fst
      have hlen : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength y.1) (x,t) := by
        simp_rw [PParabolic.Analysis.spatialLength_eq_norm]
        exact hvec.norm ℝ hxvec
      have hwidth : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) (x,t) := by
        have hdw : DifferentiableAt ℝ (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) t :=
          (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_plateauLayerWidth (p := p.val) hK hb ht.1).differentiableAt
        have hds : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => y.2) (x,t) := differentiableAt_snd
        simpa only [Function.comp_apply] using! hdw.comp (x,t) hds
      have hnum : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ => R-PParabolic.spatialLength y.1) (x,t) := by
        simpa only [Pi.sub_apply] using! (differentiableAt_const R).sub hlen
      have hden : (fun y : PParabolic.Space n × ℝ => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2) (x,t) ≠ 0 := hw.ne'
      have hquot := hnum.mul (hwidth.inv hden)
      have hin : DifferentiableAt ℝ (fun y : PParabolic.Space n × ℝ =>
          1-((R-PParabolic.spatialLength y.1)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)^2) (x,t) := by
        simpa only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Pi.inv_apply, div_eq_mul_inv] using!
          (differentiableAt_const (1 : ℝ)).sub (hquot.pow 2)
      have hin0 : 1-((R-PParabolic.spatialLength x)/PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t)^2 = 0 := by
        rw [hx, sub_sub_cancel, div_self hw.ne']
        norm_num
      have hg1 : 1 < (p.val-1)/(p.val-2) := by
        apply (lt_div_iff₀ (sub_pos.mpr hp)).mpr
        linarith only []
      have hflat := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasFDerivAt_positive_rpow_flat hin hin0 hg1).const_mul b
      have hfder : fderiv ℝ B (x,t) = 0 := by
        have hf := hflat.fderiv
        change fderiv ℝ (fun y : PParabolic.Space n × ℝ => b*(max (1-((R-PParabolic.spatialLength y.1)/
          PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2)^2) 0)^((p.val-1)/(p.val-2))) (x,t) = 0
        simpa only [smul_zero] using hf
      have hgzero : PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient B (x,t) = 0 := by
        apply PiLp.ext
        intro i
        change fderiv ℝ B (x,t) (PParabolic.FunctionSpaces.Internal.basisVec i,0) = 0
        rw [hfder, zero_apply]
      rw [hgzero, PParabolic.Equation.Internal.pFlux_zero]
    · intro a hsa haS
      let D := PParabolic.euclideanBall (n := n) R
      let mu : Measure (PParabolic.Space n) := volume.restrict D
      let : IsFiniteMeasure mu := isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
      have htimes (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a S) : s < t.val ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s t.val ≤ R/2 :=
        ⟨hsa.trans_le t.property.1,(hlife.2 t.val (hsa.trans_le t.property.1)).mpr t.property.2⟩
      let f := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a S => fun x : PParabolic.Space n => B (x,t.val)
      have hbnd : ∀ t, ∀ᵐ x ∂mu, ‖f t x‖ ≤ b := by
        intro t
        exact Eventually.of_forall (fun _ => Wiener.LocalEnergy.Degenerate.extended_plateau_height_bound hp hb.le)
      have hm : ∀ t, AEStronglyMeasurable (f t) mu := by
        intro t
        have hcont : Continuous (f t) := by
          apply continuous_iff_continuousAt.mpr
          intro x
          have hr : ContinuousAt B (x,t.val) := (hregular (x,t.val) (htimes t).1 (htimes t).2).continuousAt
          have hi : ContinuousAt (fun y : PParabolic.Space n => (y,t.val)) x := continuousAt_id.prodMk continuousAt_const
          simpa only [Function.comp_apply,f] using! ContinuousAt.comp (f := fun y : PParabolic.Space n => (y,t.val)) (g := B) hr hi
        exact hcont.aestronglyMeasurable
      have hc : ∀ᵐ x ∂mu, Continuous (fun t => f t x) := by
        apply Eventually.of_forall
        intro x
        apply continuous_iff_continuousAt.mpr
        intro t
        have hr : ContinuousAt B (x,t.val) := (hregular (x,t.val) (htimes t).1 (htimes t).2).continuousAt
        have hi : ContinuousAt (fun u : PParabolic.FunctionSpaces.Evolution.ClosedTime a S => (x,u.val)) t :=
          continuousAt_const.prodMk continuous_subtype_val.continuousAt
        simpa only [Function.comp_apply,f] using! ContinuousAt.comp (f := fun u : PParabolic.FunctionSpaces.Evolution.ClosedTime a S => (x,u.val)) (g := B) hr hi
      let P : PParabolic.FunctionSpaces.Evolution.HPath D a S :=
        ⟨fun t => (MemLp.of_bound (p := 2) (hm t) b (hbnd t)).toLp (f t),
          Wiener.LocalEnergy.Degenerate.continuous_bounded_toLp mu 2 (by norm_num) (by norm_num) f hm hc b hbnd⟩
      have hP (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a S) :
          (P t : PParabolic.Space n → ℝ) =ᵐ[mu] fun x => B (x,t.val) :=
        (MemLp.of_bound (p := 2) (hm t) b (hbnd t)).coeFn_toLp
      refine ⟨P,hP,?_⟩
      let V : Set (PParabolic.Space n × ℝ) := {y | s < y.2 ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s y.2 < R}
      have hwcont : Continuous (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.plateauLayerWidth p.val K b s) :=
        (continuous_const.mul (continuous_id.sub continuous_const)).rpow_const
          (fun _ => Or.inr (one_div_pos.mpr (lt_trans (by norm_num) hp)).le)
      have hV : IsOpen V :=
        (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt (hwcont.comp continuous_snd) continuous_const)
      have hEV := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.local_contDiff_hasEnergyOnOpen p V hV B
        (fun y hy => PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiffAt_plateau_layer_formula hp hK hb hy.1 hy.2 y.1)
      have hsub : closure D ×ˢ Icc a S ⊆ V := by
        intro y hy
        have ht : s < y.2 := hsa.trans_le hy.2.1
        have hw := (hlife.2 y.2 ht).mpr hy.2.2
        exact ⟨ht,by linarith only [hw,hR]⟩
      have hE := hEV.2.2 D (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R).isCompact_closure a S haS hsub
      obtain ⟨z0,hz0,hzraw⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := hE) (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
      let z := fun t : PParabolic.FunctionSpaces.Evolution.Time a S => z0 t.val
      have htmap : MeasurePreserving (Subtype.val : PParabolic.FunctionSpaces.Evolution.Time a S → ℝ)
          (PParabolic.FunctionSpaces.Evolution.timeMeasure a S) (volume.restrict (Ioo a S)) :=
        ⟨measurable_subtype_coe,map_comap_subtype_coe measurableSet_Ioo volume⟩
      have hz : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a S) := hz0.comp_measurePreserving htmap
      have hraw : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a S,
          ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[mu] fun x => B (x,t.val) := by
        exact ((ae_restrict_iff_subtype measurableSet_Ioo).mp hzraw).mono (fun _ ht => ht.1)
      have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a S,
          ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[mu] (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ) := by
        filter_upwards [hraw] with t ht
        exact ht.trans (hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)).symm
      have hdual : ∃ d : PParabolic.FunctionSpaces.Evolution.Time a S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
          (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
          MemLp d (ENNReal.ofReal p.conjugate) (PParabolic.FunctionSpaces.Evolution.timeMeasure a S) ∧
          PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) P d := by
        let Dt := PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative B
        let QK := closure D ×ˢ Icc a S
        have hQK : IsCompact QK := (PParabolic.Analysis.isBounded_euclideanBall R).isCompact_closure.prod isCompact_Icc
        have hdcAt (y : PParabolic.Space n × ℝ) (hy : y.2 ∈ Icc a S) : ContinuousAt Dt y := by
          have ht : s < y.2 := hsa.trans_le hy.1
          have hw := (hlife.2 y.2 ht).mpr hy.2
          exact ((hregular y ht hw).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
        have hdc : ContinuousOn Dt QK := fun y hy => (hdcAt y hy.2).continuousWithinAt
        obtain ⟨M,hM⟩ := hQK.exists_bound_of_continuousOn hdc
        let g := fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime a S => fun x : PParabolic.Space n => Dt (x,t.val)
        have hgm : ∀ t, AEStronglyMeasurable (g t) mu := by
          intro t
          have hh : ContinuousOn (g t) D := by
            intro x _hx
            have hr : ContinuousAt Dt (x,t.val) := hdcAt (x,t.val) t.property
            exact (ContinuousAt.comp (f := fun y : PParabolic.Space n => (y,t.val)) hr
              (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
          exact hh.aestronglyMeasurable (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet
        have hgb : ∀ t, ∀ᵐ x ∂mu, ‖g t x‖ ≤ M := by
          intro t
          filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx
          exact hM (x,t.val) ⟨subset_closure hx,t.property⟩
        have hgc : ∀ᵐ x ∂mu, Continuous (fun t => g t x) := by
          apply Eventually.of_forall
          intro x
          apply continuous_iff_continuousAt.mpr
          intro t
          have hr : ContinuousAt Dt (x,t.val) := hdcAt (x,t.val) t.property
          have hi : ContinuousAt (fun u : PParabolic.FunctionSpaces.Evolution.ClosedTime a S => (x,u.val)) t :=
            continuousAt_const.prodMk continuous_subtype_val.continuousAt
          simpa only [g,Function.comp_apply] using!
            ContinuousAt.comp (f := fun u : PParabolic.FunctionSpaces.Evolution.ClosedTime a S => (x,u.val)) hr hi
        let Q : PParabolic.FunctionSpaces.Evolution.HPath D a S :=
          ⟨fun t => (MemLp.of_bound (p := 2) (hgm t) M (hgb t)).toLp (g t),
            Wiener.LocalEnergy.Degenerate.continuous_bounded_toLp mu 2 (by norm_num) (by norm_num) g hgm hgc M hgb⟩
        have hQ (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a S) :
            (Q t : PParabolic.Space n → ℝ) =ᵐ[mu] fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative B (x,t.val) :=
          (MemLp.of_bound (p := 2) (hgm t) M (hgb t)).coeFn_toLp
        let d : PParabolic.FunctionSpaces.Evolution.Time a S → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
            (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) := fun t =>
          PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) (PParabolic.FunctionSpaces.Evolution.HPath.interior Q t)
        have hd : MemLp d (ENNReal.ofReal p.conjugate) (PParabolic.FunctionSpaces.Evolution.timeMeasure a S) :=
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.hToDual (hn := hn) (ho := PParabolic.Analysis.isOpen_euclideanBall R)
            (hb := PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)).comp_memLp'
              (Q.memLp_interior (ENNReal.ofReal p.conjugate))
        refine ⟨d,hd,?_⟩
        intro v phi hphi _hcphi hsphi
        let vh := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) v
        let nu : Measure ℝ := volume.restrict (Ioo a S)
        let : IsFiniteMeasure nu := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
        have hv : MemLp (fun x => vh x) 2 mu := Lp.memLp vh
        have hvi : Integrable (fun y : PParabolic.Space n × ℝ => vh y.1) (mu.prod nu) :=
          (hv.integrable (by norm_num)).comp_fst nu
        have hmeas : mu.prod nu ≤ (volume : Measure (PParabolic.Space n × ℝ)).restrict QK := by
          dsimp only [mu,nu]
          rw [Measure.prod_restrict,← Measure.volume_eq_prod]
          exact Measure.restrict_mono (Set.prod_mono subset_closure Ioo_subset_Icc_self) le_rfl
        have hbc : ContinuousOn B QK := by
          intro y hy
          have ht : s < y.2 := hsa.trans_le hy.2.1
          exact (hregular y ht ((hlife.2 y.2 ht).mpr hy.2.2)).continuousAt.continuousWithinAt
        have hBm : MemLp B ∞ (mu.prod nu) := (Wiener.LocalEnergy.Degenerate.continuousOn_memLp_compact ∞ hQK hbc).mono_measure hmeas
        have hDtm : MemLp Dt ∞ (mu.prod nu) := (Wiener.LocalEnergy.Degenerate.continuousOn_memLp_compact ∞ hQK hdc).mono_measure hmeas
        have hphim : MemLp (fun y : PParabolic.Space n × ℝ => phi y.2) ∞ (mu.prod nu) :=
          (Wiener.LocalEnergy.Degenerate.continuousOn_memLp_compact ∞ hQK (hphi.continuous.comp continuous_snd).continuousOn).mono_measure hmeas
        have hphidm : MemLp (fun y : PParabolic.Space n × ℝ => deriv phi y.2) ∞ (mu.prod nu) :=
          (Wiener.LocalEnergy.Degenerate.continuousOn_memLp_compact ∞ hQK
            ((hphi.continuous_deriv (by simp)).comp continuous_snd).continuousOn).mono_measure hmeas
        have hFint : Integrable (fun y : PParabolic.Space n × ℝ => B y*vh y.1*deriv phi y.2) (mu.prod nu) := by
          apply ((hvi.smul_of_top_right hBm).smul_of_top_right hphidm).congr
          filter_upwards with y
          change deriv phi y.2*(B y*vh y.1) = _
          ring
        have hGint : Integrable (fun y : PParabolic.Space n × ℝ => Dt y*vh y.1*phi y.2) (mu.prod nu) := by
          apply ((hvi.smul_of_top_right hDtm).smul_of_top_right hphim).congr
          filter_upwards with y
          change phi y.2*(Dt y*vh y.1) = _
          ring
        have hpoint (x : PParabolic.Space n) :
            (∫ t in Ioo a S, B (x,t)*vh x*deriv phi t) =
              -(∫ t in Ioo a S, Dt (x,t)*vh x*phi t) := by
          have hh := Wiener.LocalEnergy.Degenerate.integral_time_pairing_local_c1 B haS
            (fun x t ht => hregular (x,t) (hsa.trans_le ht.1)
              ((hlife.2 t (hsa.trans_le ht.1)).mpr ht.2)) phi hphi hsphi x
          calc
            _ = ∫ t in Ioo a S, (B (x,t)*deriv phi t)*vh x := by
              apply integral_congr_ae
              filter_upwards with t
              ring
            _ = -(∫ t in Ioo a S, (Dt (x,t)*phi t)*vh x) := by
              rw [integral_mul_const,integral_mul_const,hh,neg_mul]
            _ = _ := by
              congr 1
              apply integral_congr_ae
              filter_upwards with t
              ring
        have hinter : (∫ t in Ioo a S, ∫ x, B (x,t)*vh x*deriv phi t ∂mu) =
            -(∫ t in Ioo a S, ∫ x, Dt (x,t)*vh x*phi t ∂mu) := by
          have hFswap := integral_integral_swap (f := fun x : PParabolic.Space n => fun t : ℝ => B (x,t)*vh x*deriv phi t) hFint
          have hGswap := integral_integral_swap (f := fun x : PParabolic.Space n => fun t : ℝ => Dt (x,t)*vh x*phi t) hGint
          rw [← hFswap,← hGswap]
          calc
            _ = ∫ x, -(∫ t in Ioo a S, Dt (x,t)*vh x*phi t) ∂mu :=
              integral_congr_ae (Eventually.of_forall hpoint)
            _ = _ := integral_neg _
        have hIP (t : PParabolic.FunctionSpaces.Evolution.Time a S) :
            inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior P t) vh = ∫ x, B (x,t.val)*vh x ∂mu := by
          rw [L2.inner_def]
          apply integral_congr_ae
          filter_upwards [hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
          change (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ) x = B (x,t.val) at hx
          simp only [Real.inner_apply]
          rw [hx]
        have hID (t : PParabolic.FunctionSpaces.Evolution.Time a S) : d t v = ∫ x, Dt (x,t.val)*vh x ∂mu := by
          change inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior Q t) vh = _
          rw [L2.inner_def]
          apply integral_congr_ae
          filter_upwards [hQ (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx
          change (PParabolic.FunctionSpaces.Evolution.HPath.interior Q t : PParabolic.Space n → ℝ) x = Dt (x,t.val) at hx
          simp only [Real.inner_apply]
          rw [hx]
        have hleft : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a S,
            inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior P t) vh*deriv phi t.val
              ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a S) =
            ∫ t in Ioo a S, ∫ x, B (x,t)*vh x*deriv phi t ∂mu := by
          calc
            _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a S, (∫ x, B (x,t.val)*vh x ∂mu)*deriv phi t.val
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a S := by simp_rw [hIP]
            _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a S, (∫ x, B (x,t.val)*vh x*deriv phi t.val ∂mu)
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a S := by simp_rw [integral_mul_const]
            _ = _ := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := a) (T := S)
              (fun t : ℝ => ∫ x, B (x,t)*vh x*deriv phi t ∂mu)
        have hright : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a S, d t v*phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a S) =
            ∫ t in Ioo a S, ∫ x, Dt (x,t)*vh x*phi t ∂mu := by
          calc
            _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a S, (∫ x, Dt (x,t.val)*vh x ∂mu)*phi t.val
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a S := by simp_rw [hID]
            _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a S, (∫ x, Dt (x,t.val)*vh x*phi t.val ∂mu)
                ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a S := by simp_rw [integral_mul_const]
            _ = _ := PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp (b := a) (T := S)
              (fun t : ℝ => ∫ x, Dt (x,t)*vh x*phi t ∂mu)
        rw [hleft,hright]
        exact hinter
      obtain ⟨d,hd,hder⟩ := hdual
      exact ⟨z,d,hz,hd,hshare,hder⟩
end Wiener.LocalEnergy.Degenerate
