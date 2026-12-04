/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.Cold.LiteralDefinitions
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Moser.Cutoff.Product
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

private def refinedPositivePower (p x : ℝ) : ℝ := (max x 0)^p

private def refinedCutoffTransform (p s : ℝ) : ℝ :=
  1 - refinedPositivePower p (1-s)

private theorem refinedPositivePower_contDiff {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (refinedPositivePower p) := by
  change ContDiff ℝ 1 (fun x : ℝ => (max x 0)^p)
  exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.contDiff_positive_rpow hp

private theorem refinedPositivePower_deriv {p : ℝ} (hp : 1 < p) (x : ℝ) :
    deriv (refinedPositivePower p) x = p * (max x 0)^(p-1) := by
  exact (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_positive_rpow
    (gamma := p) (v := x) hp).deriv

private theorem refinedCutoffTransform_contDiff {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (refinedCutoffTransform p) := by
  have hinner : ContDiff ℝ 1 (fun s : ℝ => 1-s) := by
    exact contDiff_const.sub (contDiff_id : ContDiff ℝ 1 (fun s : ℝ => s))
  change ContDiff ℝ 1 (fun s : ℝ => 1-refinedPositivePower p (1-s))
  exact contDiff_const.sub ((refinedPositivePower_contDiff hp).comp hinner)

private theorem refinedCutoffTransform_deriv (p s : ℝ) (hp : 1 < p)
    (hs : s ≤ 1) :
    deriv (refinedCutoffTransform p) s = p * (1-s)^(p-1) := by
  have hinner : HasDerivAt (fun t : ℝ => 1-t) (-1) s := by
    exact (hasDerivAt_id s).const_sub (1 : ℝ)
  have hpow := (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.hasDerivAt_positive_rpow
    (gamma := p) (v := 1-s) hp).comp s hinner
  have h := hpow.const_sub 1
  have hderiv : deriv (fun t : ℝ => 1-(max (1-t) 0)^p) s =
      -(p*(max (1-s) 0)^(p-1)*(-1)) := by
    simpa only [Function.comp_apply] using h.deriv
  change deriv (fun t : ℝ => 1-(max (1-t) 0)^p) s = p*(1-s)^(p-1)
  rw [hderiv, max_eq_left (sub_nonneg.mpr hs)]
  ring

private theorem refined_scalar_fderiv_apply (F : ℝ → ℝ) (x y : ℝ) :
    fderiv ℝ F x y = deriv F x * y := by
  calc
    fderiv ℝ F x y = fderiv ℝ F x (y • (1 : ℝ)) := by congr 1; simp
    _ = y • fderiv ℝ F x 1 := map_smul _ _ _
    _ = y * deriv F x := by rw [fderiv_apply_one_eq_deriv, smul_eq_mul]
    _ = deriv F x * y := by ring

private theorem refined_fderiv_comp_scalar_apply {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] (F : ℝ → ℝ) (g : X → ℝ)
    (x : X) (v : X) (hF : DifferentiableAt ℝ F (g x))
    (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => F (g y)) x v = deriv F (g x) * fderiv ℝ g x v := by
  change fderiv ℝ (F ∘ g) x v = _
  rw [fderiv_comp x hF hg]
  change fderiv ℝ F (g x) (fderiv ℝ g x v) = _
  exact refined_scalar_fderiv_apply F (g x) (fderiv ℝ g x v)

private theorem refined_testSpatialGradient_comp {n : ℕ} {F : ℝ → ℝ}
    {g : PParabolic.Space n × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hg : ContDiff ℝ 1 g) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (fun y => F (g y)) z =
      deriv F (g z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient g z := by
  apply PiLp.ext
  intro i
  unfold PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
  simp only [PParabolic.HilbertVec.ofVec, PiLp.smul_apply, smul_eq_mul]
  have hF' : DifferentiableAt ℝ F (g z) :=
    ((hF.differentiable (by norm_num)).differentiableAt)
  have hg' : DifferentiableAt ℝ g z :=
    (hg.differentiable (by norm_num)).differentiableAt
  rw [refined_fderiv_comp_scalar_apply F g z (PParabolic.FunctionSpaces.Internal.basisVec i, 0) hF' hg']

private theorem refined_testTimeDerivative_comp {n : ℕ} {F : ℝ → ℝ}
    {g : PParabolic.Space n × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hg : ContDiff ℝ 1 g) (z : PParabolic.Space n × ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => F (g y)) z =
      deriv F (g z) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative g z := by
  unfold PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
  have hF' : DifferentiableAt ℝ F (g z) :=
    ((hF.differentiable (by norm_num)).differentiableAt)
  have hg' : DifferentiableAt ℝ g z :=
    (hg.differentiable (by norm_num)).differentiableAt
  rw [refined_fderiv_comp_scalar_apply F g z (0, 1) hF' hg']

private theorem coldRadius_refined_bounds {rho : ℝ} {M k : ℕ}
    (hrho : 1 < rho) (hrho2 : rho < 2) (hk : k ≤ M+1) :
    rho ≤ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M k ∧ PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M k ≤ 2 := by
  let B : ℝ := 1-(2:ℝ)^(-(M:ℝ)-1)
  have hrho0 : 0 < rho := lt_trans (by norm_num : (0:ℝ)<1) hrho
  have hpowNegSucc (m : ℕ) : (2:ℝ)^(-(m:ℝ)-1) = (2^(m+1))⁻¹ := by
    have hexp : -(m:ℝ)-1 = -((m+1:ℕ):ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [hexp, Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)) ((m+1:ℕ):ℝ)]
    rw [← Real.rpow_natCast]
  have hpowM : (2:ℝ)^(-(M:ℝ)-1) < 1 := by
    rw [hpowNegSucc]
    have hpow : 1 < (2:ℝ)^(M+1) := one_lt_pow₀ (by norm_num) (by omega)
    exact inv_lt_one_of_one_lt₀ hpow
  have hB : 0 < B := by dsimp [B]; linarith
  have hB1 : B ≤ 1 := by
    dsimp [B]
    linarith [Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) (-(M:ℝ)-1)]
  have hpowOrder : (2:ℝ)^(-(M:ℝ)-1) ≤ (2:ℝ)^(-(k:ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ))
    have hkR : (k:ℝ) ≤ (M+1:ℕ) := by exact_mod_cast hk
    push_cast at hkR
    linarith
  have hpowK : (2:ℝ)^(-(k:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : 1 ≤ (2:ℝ))
      (neg_nonpos.mpr (Nat.cast_nonneg k))
  have hnum0 : 0 ≤ 1-(2:ℝ)^(-(k:ℝ)) := sub_nonneg.mpr hpowK
  have hnumB : 1-(2:ℝ)^(-(k:ℝ)) ≤ B := by
    dsimp only [B]
    exact sub_le_sub_left hpowOrder 1
  have hfrac0 : 0 ≤ (1-(2:ℝ)^(-(k:ℝ)))/B := div_nonneg hnum0 hB.le
  have hfrac1 : (1-(2:ℝ)^(-(k:ℝ)))/B ≤ 1 := (div_le_one hB).2 hnumB
  have hformula : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M k =
      2-(2-rho)*((1-(2:ℝ)^(-(k:ℝ)))/B) := by
    dsimp only [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius, B]
    ring
  rw [hformula]
  constructor
  · have hdelta : 0 < 2-rho := by linarith
    have hprod : (2-rho)*((1-(2:ℝ)^(-(k:ℝ)))/B) ≤ 2-rho := by
      calc
        _ ≤ (2-rho)*1 := mul_le_mul_of_nonneg_left hfrac1 hdelta.le
        _ = 2-rho := by ring
    linarith
  · have hprod : 0 ≤ (2-rho)*((1-(2:ℝ)^(-(k:ℝ)))/B) :=
      mul_nonneg (by linarith) hfrac0
    linarith

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_reverse_holder_refined_cutoffs
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    ∃ C : ℝ, 0 < C ∧ ∀ rho : ℝ, 1 < rho → rho < 2 →
      ∀ M j : ℕ, j ≤ M →
      let R := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j
      let r := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M (j+1)
      let L := (2 : ℝ)^(j : ℝ)/(2-rho)
      ∃ phi : PParabolic.Space n × ℝ → ℝ,
        ContDiff ℝ 1 phi ∧ (∃ K : ℝ≥0, LipschitzWith K phi) ∧
        (∀ z, 0 ≤ phi z ∧ phi z ≤ 1) ∧
        (∀ z ∈ PParabolic.euclideanBall r ×ˢ Ioo 0 (r^p.val), phi z = 1) ∧
        (∃ K : Set (PParabolic.Space n), IsCompact K ∧ K ⊆ PParabolic.euclideanBall R ∧
          ∀ t ∈ Icc 0 (R^p.val), tsupport (fun x => phi (x,t)) ⊆ K) ∧
        (∀ x, phi (x,R^p.val) = 0) ∧
        (∀ᵐ z ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo 0 (R^p.val)),
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ ≤ C*L ∧
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val ≤
            C*L^p.val*(1-phi z)^(p.val-1) ∧
          max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z) 0 ≤ C*L^p.val ∧
          max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z) 0 ≤ C*L^p.val) := by
  obtain ⟨Ktr,hKtr0,hKtr⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_transition_derivative_bound
  let C : ℝ := 1 + 16*Ktr*p.val + p.val^p.val*(16*Ktr)^p.val +
    2*Ktr*p.val^2*2^p.val
  have hC : 0 < C := by
    dsimp [C]
    have hp0 : 0 < p.val := lt_trans (by norm_num : (0:ℝ)<2) hp
    positivity
  refine ⟨C,hC,?_⟩
  intro rho hrho hrho2 M j hj
  have _hn_pos : 0 < n := by omega
  let R : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M j
  let r : ℝ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius rho M (j+1)
  let delta : ℝ := 2-rho
  let L : ℝ := (2:ℝ)^(j:ℝ)/delta
  let a : ℝ := r^p.val
  let b : ℝ := R^p.val
  have hjEnd : j+1 ≤ M+1 := by omega
  have hRbounds := Wiener.LocalEnergy.Degenerate.coldRadius_refined_bounds hrho hrho2 (show j ≤ M+1 by omega)
  have hrbounds := Wiener.LocalEnergy.Degenerate.coldRadius_refined_bounds hrho hrho2 hjEnd
  have hdelta : 0 < delta := by dsimp [delta]; linarith
  have hdelta1 : delta ≤ 1 := by dsimp [delta]; linarith
  have hrho0 : 0 < rho := lt_trans (by norm_num : (0:ℝ)<1) hrho
  have hr0 : 0 < r := lt_of_lt_of_le hrho0 hrbounds.1
  have hR0 : 0 < R := lt_of_lt_of_le hrho0 hRbounds.1
  have hRr : r < R := by
    have hB : 0 < 1-(2:ℝ)^(-(M:ℝ)-1) := by
      have hpowNegSucc (m : ℕ) : (2:ℝ)^(-(m:ℝ)-1) = (2^(m+1))⁻¹ := by
        have hexp : -(m:ℝ)-1 = -((m+1:ℕ):ℝ) := by rw [Nat.cast_add,Nat.cast_one]; ring
        rw [hexp,Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)) ((m+1:ℕ):ℝ),← Real.rpow_natCast]
      rw [hpowNegSucc M]
      have hpow : 1 < (2:ℝ)^(M+1) := one_lt_pow₀ (by norm_num) (by omega)
      linarith [inv_lt_one_of_one_lt₀ hpow]
    have hpowHalf : (2:ℝ)^(-(j:ℝ)-1) = (2:ℝ)^(-(j:ℝ))/2 := by
      calc
        _ = (2:ℝ)^(-(j:ℝ)+(-1)) := by ring_nf
        _ = (2:ℝ)^(-(j:ℝ))*(2:ℝ)^(-1) :=
          Real.rpow_add (by norm_num) (-(j:ℝ)) (-1)
        _ = (2:ℝ)^(-(j:ℝ))/2 := by
          rw [show (2:ℝ)^(-1:ℝ) = 1/2 by
            rw [Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)) (1:ℝ),Real.rpow_one]
            norm_num]
          ring
    have hgap : R-r = delta*(2:ℝ)^(-(j:ℝ)-1)/
        (1-(2:ℝ)^(-(M:ℝ)-1)) := by
      dsimp only [R,r,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius,delta]
      rw [show -((j+1:ℕ):ℝ)=-(j:ℝ)-1 by push_cast; ring,hpowHalf]
      field_simp [ne_of_gt hB]
      ring
    have hgappos : 0 < R-r := by
      rw [hgap]
      exact div_pos (mul_pos hdelta (Real.rpow_pos_of_pos (by norm_num) _)) hB
    exact sub_pos.mp hgappos
  have hab : a < b := by
    dsimp only [a,b]
    exact Real.rpow_lt_rpow hr0.le hRr p.pos
  have htimeGap : b-a ≥ (R-r)^p.val := by
    have hsum : R = r+(R-r) := by ring
    have hrp : 0 ≤ r := hr0.le
    have hgap : 0 ≤ R-r := (sub_nonneg.mpr hRr.le)
    have hsumPow := Real.add_rpow_le_rpow_add hrp hgap (by linarith only [hp])
    rw [← hsum] at hsumPow
    dsimp only [a,b]
    linarith
  have hgapLower : delta*(2:ℝ)^(-(j:ℝ)-1) ≤ R-r := by
    have hB : 0 < 1-(2:ℝ)^(-(M:ℝ)-1) := by
      have hpowNegSucc (m : ℕ) : (2:ℝ)^(-(m:ℝ)-1) = (2^(m+1))⁻¹ := by
        have hexp : -(m:ℝ)-1 = -((m+1:ℕ):ℝ) := by rw [Nat.cast_add,Nat.cast_one]; ring
        rw [hexp,Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)) ((m+1:ℕ):ℝ),← Real.rpow_natCast]
      rw [hpowNegSucc M]
      have hpow : 1 < (2:ℝ)^(M+1) := one_lt_pow₀ (by norm_num) (by omega)
      linarith [inv_lt_one_of_one_lt₀ hpow]
    have hB1 : 1-(2:ℝ)^(-(M:ℝ)-1) ≤ 1 := by
      linarith [Real.rpow_nonneg (by norm_num : 0 ≤ (2:ℝ)) (-(M:ℝ)-1)]
    have hgap : R-r = delta*(2:ℝ)^(-(j:ℝ)-1)/
        (1-(2:ℝ)^(-(M:ℝ)-1)) := by
      have hpowHalf : (2:ℝ)^(-(j:ℝ)-1) = (2:ℝ)^(-(j:ℝ))/2 := by
        calc
          _ = (2:ℝ)^(-(j:ℝ)+(-1)) := by ring_nf
          _ = (2:ℝ)^(-(j:ℝ))*(2:ℝ)^(-1) :=
            Real.rpow_add (by norm_num) (-(j:ℝ)) (-1)
          _ = (2:ℝ)^(-(j:ℝ))/2 := by
            rw [show (2:ℝ)^(-1:ℝ) = 1/2 by
              rw [Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)) (1:ℝ),Real.rpow_one]
              norm_num]
            ring
      dsimp only [R,r,PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldRadius,delta]
      rw [show -((j+1:ℕ):ℝ)=-(j:ℝ)-1 by push_cast; ring,hpowHalf]
      field_simp [ne_of_gt hB]
      ring
    rw [hgap]
    apply (le_div_iff₀ hB).2
    have hnonneg : 0 ≤ delta*(2:ℝ)^(-(j:ℝ)-1) := by positivity
    have hprod : delta*(2:ℝ)^(-(j:ℝ)-1)*(1-(2:ℝ)^(-(M:ℝ)-1)) ≤
        delta*(2:ℝ)^(-(j:ℝ)-1) := by
      calc
        _ ≤ delta*(2:ℝ)^(-(j:ℝ)-1)*1 :=
          mul_le_mul_of_nonneg_left hB1 hnonneg
        _ = delta*(2:ℝ)^(-(j:ℝ)-1) := by ring
    exact hprod
  have hgapLowerPow : (delta*(2:ℝ)^(-(j:ℝ)-1))^p.val ≤ (R-r)^p.val :=
    Real.rpow_le_rpow (by positivity) hgapLower (by linarith only [hp])
  have hLpos : 0 < L := by
    dsimp only [L,delta]
    exact div_pos (Real.rpow_pos_of_pos (by norm_num) _) hdelta
  have hLpow : 0 < L^p.val := Real.rpow_pos_of_pos hLpos p.val
  have hpowHalf : (2:ℝ)^(-(j:ℝ)-1) = (2:ℝ)^(-(j:ℝ))/2 := by
    calc
      _ = (2:ℝ)^(-(j:ℝ)+(-1)) := by ring_nf
      _ = (2:ℝ)^(-(j:ℝ))*(2:ℝ)^(-1) := Real.rpow_add (by norm_num) (-(j:ℝ)) (-1)
      _ = (2:ℝ)^(-(j:ℝ))/2 := by
        rw [show (2:ℝ)^(-1:ℝ) = 1/2 by
          rw [Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)) (1:ℝ),Real.rpow_one]
          norm_num]
        ring
  have hscale : delta*(2:ℝ)^(-(j:ℝ)-1) = (2*L)⁻¹ := by
    dsimp only [L,delta]
    rw [hpowHalf,Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)) (j:ℝ)]
    field_simp [ne_of_gt hdelta]
  have htimeScale : 1/(delta*(2:ℝ)^(-(j:ℝ)-1))^p.val = 2^p.val*L^p.val := by
    calc
      _ = (2*L)^p.val := by
        rw [hscale,Real.inv_rpow (by positivity : 0 ≤ 2*L)]
        field_simp
      _ = 2^p.val*L^p.val := by
        rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (le_of_lt hLpos)]
  have htimeDerivativeEta : ∀ z : PParabolic.Space n × ℝ, z.2 ∈ Ioo 0 b →
      |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest
        (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R)
        (fun t => PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 t *
          (1-PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t))) z| ≤
        2*Ktr*2^p.val*L^p.val := by
    intro z hz
    let theta : ℝ → ℝ := fun t => PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 t *
      (1-PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t)
    have hlow : PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 z.2 = 1 :=
      PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one (by norm_num) hz.1.le
    have harg : 1 < ((z.2 - (-1+0:ℝ)/2)/(0-(-1+0:ℝ)/2)) := by
      norm_num
      nlinarith [hz.1]
    have hlowder : deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0) z.2 = 0 := by
      rw [PParabolic.Regularity.Internal.LocalEnergy.Moser.deriv_bottomCutoff,
        PParabolic.Regularity.Internal.LocalEnergy.Moser.deriv_smoothTransition_eq_zero_of_one_lt harg]
      simp
    have hthetaDeriv : deriv theta z.2 = -deriv
        (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) z.2 := by
      change deriv ((PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0) *
        (fun t => 1-PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t)) z.2 = _
      have hlowdiff : DifferentiableAt ℝ (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0) z.2 :=
        (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff (-1) 0).differentiable (by norm_num) _
      have hupdiff : DifferentiableAt ℝ (fun t => 1-PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t) z.2 :=
        ((contDiff_const.sub (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff a b)).differentiable
          (by norm_num) _)
      rw [deriv_mul hlowdiff hupdiff,hlowder,hlow]
      simp
    have hEtaDeriv : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest
        (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R) theta) z =
        -(PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R z.1)*
          deriv (PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b) z.2 := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative
        (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spatialCutoff n r R)
        (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff (-1) 0 |>.mul
          (contDiff_const.sub (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff a b)))]
      rw [hthetaDeriv]
      ring
    have hab : a < b := Real.rpow_lt_rpow hr0.le hRr p.pos
    have habs : |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest
        (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R) theta) z| ≤ 2*Ktr/(b-a) := by
      rw [hEtaDeriv,abs_mul,abs_neg,
        abs_of_nonneg (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds r R z.1).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds r R z.1).2).trans
        (PParabolic.Regularity.Internal.LocalEnergy.Moser.abs_deriv_bottomCutoff_le hab hKtr z.2)
    have htimepos : 0 < b-a := sub_pos.mpr hab
    have htimeLo : (delta*(2:ℝ)^(-(j:ℝ)-1))^p.val ≤ b-a :=
      le_trans hgapLowerPow htimeGap
    calc
      _ ≤ 2*Ktr/(b-a) := habs
      _ ≤ 2*Ktr/(delta*(2:ℝ)^(-(j:ℝ)-1))^p.val := by
        apply div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by positivity) p.val) htimeLo
      _ = 2*Ktr*2^p.val*L^p.val := by
        calc
          _ = 2*Ktr*(1/(delta*(2:ℝ)^(-(j:ℝ)-1))^p.val) := by
            rw [div_eq_mul_one_div]
          _ = 2*Ktr*(2^p.val*L^p.val) := by rw [htimeScale]
          _ = _ := by ring
  let psi : PParabolic.Space n → ℝ := PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff r R
  let theta : ℝ → ℝ := fun t => PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 t *
    (1-PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t)
  let eta : PParabolic.Space n × ℝ → ℝ := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest psi theta
  let phi : PParabolic.Space n × ℝ → ℝ := fun z => Wiener.LocalEnergy.Degenerate.refinedCutoffTransform p.val (eta z)
  have hpsi : ContDiff ℝ (⊤ : ℕ∞) psi := PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_spatialCutoff n r R
  have htheta : ContDiff ℝ (⊤ : ℕ∞) theta := by
    dsimp only [theta]
    exact PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff (-1) 0 |>.mul
      (contDiff_const.sub (PParabolic.Regularity.Internal.LocalEnergy.Moser.contDiff_bottomCutoff a b))
  have htheta01 : ∀ t, 0 ≤ theta t ∧ theta t ≤ 1 := by
    intro t
    dsimp only [theta]
    obtain ⟨hL0,hL1⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds (-1) 0 t
    obtain ⟨hU0,hU1⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_bounds a b t
    exact ⟨mul_nonneg hL0 (sub_nonneg.mpr hU1),
      mul_le_one₀ hL1 (sub_nonneg.mpr hU1) (sub_le_self 1 hU0)⟩
  have hEta : ContDiff ℝ (⊤ : ℕ∞) eta := by
    dsimp only [eta]
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest hpsi htheta
  have hEta01 : ∀ z, 0 ≤ eta z ∧ eta z ≤ 1 := by
    intro z
    dsimp only [eta,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest]
    obtain ⟨hψ0,hψ1⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_bounds r R z.1
    exact ⟨mul_nonneg hψ0 (htheta01 z.2).1,
      mul_le_one₀ hψ1 (htheta01 z.2).1 (htheta01 z.2).2⟩
  have hEta1 : ContDiff ℝ 1 eta := hEta.of_le (by norm_num)
  have hTransform : ContDiff ℝ 1 (Wiener.LocalEnergy.Degenerate.refinedCutoffTransform p.val) :=
    Wiener.LocalEnergy.Degenerate.refinedCutoffTransform_contDiff (by linarith only [hp])
  have hphi : ContDiff ℝ 1 phi := by
    dsimp only [phi]
    exact hTransform.comp hEta1
  have hphi01 : ∀ z, 0 ≤ phi z ∧ phi z ≤ 1 := by
    intro z
    dsimp only [phi,Wiener.LocalEnergy.Degenerate.refinedCutoffTransform,Wiener.LocalEnergy.Degenerate.refinedPositivePower]
    obtain ⟨h0,h1⟩ := hEta01 z
    have hbase : 0 ≤ 1-eta z ∧ 1-eta z ≤ 1 := by constructor <;> linarith
    have hmax0 : 0 ≤ max (1-eta z) 0 := le_max_right _ _
    have hpow0 : 0 ≤ (max (1-eta z) 0)^p.val := Real.rpow_nonneg hmax0 _
    have hpow1 : (max (1-eta z) 0)^p.val ≤ 1 := by
      rw [max_eq_left hbase.1]
      exact Real.rpow_le_one hbase.1 hbase.2 p.pos.le
    exact ⟨by linarith,by linarith⟩
  have hpsiCompact : HasCompactSupport psi :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.hasCompactSupport_spatialCutoff (le_of_lt hr0) hRr
  have hthetaCompact : HasCompactSupport theta := by
    apply HasCompactSupport.of_support_subset_isCompact (K := Icc (-1:ℝ) b) isCompact_Icc
    intro t ht
    change theta t ≠ 0 at ht
    constructor
    · by_contra hnot
      have hzero : PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 t = 0 :=
        PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_zero (by norm_num) (by linarith)
      have hthetaZero : theta t = 0 := by
        dsimp only [theta]
        rw [hzero]
        ring
      exact ht hthetaZero
    · by_contra hnot
      have hone : PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b t = 1 :=
        PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one hab
          (le_trans (by linarith) (le_of_lt (lt_of_not_ge hnot)))
      have hthetaZero : theta t = 0 := by
        dsimp only [theta]
        rw [hone]
        ring
      exact ht hthetaZero
  have hEtaCompact : HasCompactSupport eta :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hpsiCompact hthetaCompact
  have hphiCompact : HasCompactSupport phi := by
    apply HasCompactSupport.of_support_subset_isCompact (K := tsupport eta) hEtaCompact.isCompact
    intro z hz
    change phi z ≠ 0 at hz
    have hEtaNe : eta z ≠ 0 := by
      intro hzero
      have hphiZero : phi z = 0 := by
        change Wiener.LocalEnergy.Degenerate.refinedCutoffTransform p.val (eta z) = 0
        rw [hzero]
        simp [Wiener.LocalEnergy.Degenerate.refinedCutoffTransform,Wiener.LocalEnergy.Degenerate.refinedPositivePower]
      exact hz hphiZero
    exact subset_tsupport eta hEtaNe
  obtain ⟨Lip,hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hphiCompact hphi (by norm_num)
  have hPlateau : ∀ z, z ∈ PParabolic.euclideanBall r ×ˢ Ioo 0 a → phi z = 1 := by
    intro z hz
    obtain ⟨hx,ht⟩ := hz
    have hlow : PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff (-1) 0 z.2 = 1 :=
      PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one (by norm_num) ht.1.le
    have hab : a < b := by
      dsimp only [a,b]
      exact Real.rpow_lt_rpow hr0.le hRr p.pos
    have hmid : a ≤ (a+b)/2 := by linarith
    have hup : PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b z.2 = 0 :=
      PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_zero hab (le_trans ht.2.le hmid)
    have hsp : psi z.1 = 1 := by
      dsimp only [psi]
      exact PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff_one hr0.le hRr (le_of_lt hx)
    have heta : eta z = 1 := by
      dsimp only [eta,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,theta]
      rw [hsp,hlow,hup]
      ring
    change Wiener.LocalEnergy.Degenerate.refinedCutoffTransform p.val (eta z) = 1
    rw [heta]
    simp [Wiener.LocalEnergy.Degenerate.refinedCutoffTransform,Wiener.LocalEnergy.Degenerate.refinedPositivePower,Real.zero_rpow p.pos.ne']
  have hTop : ∀ x, phi (x,b) = 0 := by
    intro x
    have hab : a < b := by
      dsimp only [a,b]
      exact Real.rpow_lt_rpow hr0.le hRr p.pos
    have hup : PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff a b b = 1 :=
      PParabolic.Regularity.Internal.LocalEnergy.Moser.bottomCutoff_one hab le_rfl
    have heta : eta (x,b) = 0 := by
      dsimp only [eta,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,theta]
      rw [hup]
      ring
    change Wiener.LocalEnergy.Degenerate.refinedCutoffTransform p.val (eta (x,b)) = 0
    rw [heta]
    simp [Wiener.LocalEnergy.Degenerate.refinedCutoffTransform,Wiener.LocalEnergy.Degenerate.refinedPositivePower,Real.one_rpow]
  let Ksp : Set (PParabolic.Space n) := tsupport psi
  have hKsp : IsCompact Ksp := hpsiCompact.isCompact
  have hKspSub : Ksp ⊆ PParabolic.euclideanBall R := by
    dsimp only [Ksp,psi]
    exact PParabolic.Regularity.Internal.LocalEnergy.Moser.tsupport_spatialCutoff_subset hr0.le hRr
  have hphiSliceSupport : ∀ t, tsupport (fun x => phi (x,t)) ⊆ Ksp := by
    intro t
    change tsupport (fun x => phi (x,t)) ⊆ tsupport psi
    apply closure_minimal _ (isClosed_tsupport psi)
    intro x hx
    change phi (x,t) ≠ 0 at hx
    have hpsiNe : psi x ≠ 0 := by
      intro hz
      apply hx
      have heta : eta (x,t) = 0 := by
        dsimp only [eta,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest]
        rw [hz]
        ring
      have hphiZero : phi (x,t) = 0 := by
        change Wiener.LocalEnergy.Degenerate.refinedCutoffTransform p.val (eta (x,t)) = 0
        rw [heta]
        simp [Wiener.LocalEnergy.Degenerate.refinedCutoffTransform,Wiener.LocalEnergy.Degenerate.refinedPositivePower]
      exact hphiZero
    exact subset_tsupport psi hpsiNe
  have hspEta : ∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta z‖ ≤ 16*Ktr*L := by
    intro z
    rw [show eta = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest psi theta by rfl,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient hpsi htheta]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (htheta01 z.2).1]
    have hgrad := PParabolic.Regularity.Internal.LocalEnergy.Moser.norm_smoothSpatialGradient_spatialCutoff_le
      hKtr0 hKtr hr0.le hRr z.1
    have hinv : (R-r)⁻¹ ≤ 2*(2:ℝ)^(j:ℝ)/delta := by
      have hlow : 0 < delta*(2:ℝ)^(-(j:ℝ)-1) := by positivity
      have hrecip : 1/(R-r) ≤ 1/(delta*(2:ℝ)^(-(j:ℝ)-1)) :=
        one_div_le_one_div_of_le hlow hgapLower
      calc
        _ ≤ (delta*(2:ℝ)^(-(j:ℝ)-1))⁻¹ := by simpa only [one_div] using hrecip
        _ = 2*(2:ℝ)^(j:ℝ)/delta := by
          rw [hpowHalf,Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)) (j:ℝ)]
          field_simp [ne_of_gt hdelta]
    have hbound : 8*Ktr/(R-r) ≤ 16*Ktr*L := by
      dsimp only [L,delta]
      calc
        _ ≤ 8*Ktr*(2*(2:ℝ)^(j:ℝ)/(2-rho)) := by
          rw [div_eq_mul_inv,div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = _ := by ring
    exact (mul_le_of_le_one_left (norm_nonneg _) (htheta01 z.2).2).trans
      (hgrad.trans hbound)
  have htimeEta : ∀ z, z.2 ∈ Ioo 0 b → |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative eta z| ≤
      2*Ktr*2^p.val*L^p.val := by
    intro z hz
    dsimp only [eta,psi,theta]
    exact htimeDerivativeEta z hz
  have htransformDeriv : ∀ s, s ∈ Icc 0 1 →
      0 ≤ deriv (Wiener.LocalEnergy.Degenerate.refinedCutoffTransform p.val) s ∧
      deriv (Wiener.LocalEnergy.Degenerate.refinedCutoffTransform p.val) s ≤ p.val := by
    intro s hs
    rw [Wiener.LocalEnergy.Degenerate.refinedCutoffTransform_deriv p.val s (by linarith only [hp]) hs.2]
    have hbase : 0 ≤ 1-s ∧ 1-s ≤ 1 := by
      change 0 ≤ s ∧ s ≤ 1 at hs
      constructor <;> linarith
    have hpow0 : 0 ≤ (1-s)^(p.val-1) := Real.rpow_nonneg hbase.1 _
    have hpow1 : (1-s)^(p.val-1) ≤ 1 := Real.rpow_le_one hbase.1 hbase.2 (by linarith only [hp])
    refine ⟨mul_nonneg p.pos.le hpow0,?_⟩
    calc
      _ ≤ p.val*1 := mul_le_mul_of_nonneg_left hpow1 p.pos.le
      _ = p.val := by ring
  have hpoint : ∀ z, z.2 ∈ Ioo 0 b →
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ ≤ C*L ∧
      ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val ≤ C*L^p.val*(1-phi z)^(p.val-1) ∧
      max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z) 0 ≤ C*L^p.val ∧
      max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z) 0 ≤ C*L^p.val := by
    intro z hz
    have heta01 := hEta01 z
    have hFder := htransformDeriv (eta z) heta01
    have hspace := Wiener.LocalEnergy.Degenerate.refined_testSpatialGradient_comp hTransform hEta1 z
    have hphiDerivNorm : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ =
        deriv (Wiener.LocalEnergy.Degenerate.refinedCutoffTransform p.val) (eta z) *
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta z‖ := by
      rw [hspace,norm_smul,Real.norm_eq_abs,abs_of_nonneg hFder.1]
    have hfirst : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ ≤ 16*Ktr*p.val*L := by
      rw [hphiDerivNorm]
      calc
        _ ≤ p.val*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta z‖ :=
          mul_le_mul_of_nonneg_right hFder.2 (norm_nonneg _)
        _ ≤ p.val*(16*Ktr*L) := mul_le_mul_of_nonneg_left (hspEta z) p.pos.le
        _ = _ := by ring
    have hbase : 0 ≤ 1-eta z ∧ 1-eta z ≤ 1 := by constructor <;> linarith [heta01.1,heta01.2]
    have hcoefPow : (p.val*(1-eta z)^(p.val-1))^p.val =
        p.val^p.val*(1-eta z)^(p.val*(p.val-1)) := by
      rw [Real.mul_rpow p.pos.le (Real.rpow_nonneg hbase.1 _),← Real.rpow_mul hbase.1]
      congr 1
      ring
    have hfactor : (1-phi z)^(p.val-1) = (1-eta z)^(p.val*(p.val-1)) := by
      have hphiVal : phi z = 1-(1-eta z)^p.val := by
        dsimp only [phi,Wiener.LocalEnergy.Degenerate.refinedCutoffTransform,Wiener.LocalEnergy.Degenerate.refinedPositivePower]
        rw [max_eq_left hbase.1]
      rw [hphiVal,show 1-(1-(1-eta z)^p.val)=(1-eta z)^p.val by ring,
        Real.rpow_mul hbase.1]
    have hpowerExact : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val =
        p.val^p.val*(1-eta z)^(p.val*(p.val-1))*
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta z‖^p.val := by
      rw [hspace,norm_smul,Real.norm_eq_abs,abs_of_nonneg hFder.1]
      have hFformula : deriv (Wiener.LocalEnergy.Degenerate.refinedCutoffTransform p.val) (eta z) =
          p.val*(1-eta z)^(p.val-1) := by
        change deriv (fun s : ℝ => 1-(max (1-s) 0)^p.val) (eta z) = _
        exact Wiener.LocalEnergy.Degenerate.refinedCutoffTransform_deriv p.val (eta z) (by linarith only [hp]) heta01.2
      rw [hFformula]
      rw [Real.mul_rpow (mul_nonneg p.pos.le (Real.rpow_nonneg hbase.1 _))
        (norm_nonneg _),hcoefPow]
    have hetaGradPow : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient eta z‖^p.val ≤ (16*Ktr)^p.val*L^p.val := by
      calc
        _ ≤ (16*Ktr*L)^p.val := Real.rpow_le_rpow (norm_nonneg _) (hspEta z) (by linarith only [hp])
        _ = (16*Ktr)^p.val*L^p.val := Real.mul_rpow (by positivity) (le_of_lt hLpos)
    have hweighted : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val ≤
        (p.val^p.val*(16*Ktr)^p.val)*L^p.val*(1-phi z)^(p.val-1) := by
      rw [hpowerExact,hfactor]
      calc
        _ ≤ p.val^p.val*(1-eta z)^(p.val*(p.val-1))*
            ((16*Ktr)^p.val*L^p.val) := by
          apply mul_le_mul_of_nonneg_left hetaGradPow
          exact mul_nonneg (Real.rpow_nonneg p.pos.le _) (Real.rpow_nonneg hbase.1 _)
        _ = _ := by ring
    have htimeF : |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z| ≤
        p.val*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative eta z| := by
      rw [Wiener.LocalEnergy.Degenerate.refined_testTimeDerivative_comp hTransform hEta1 z]
      rw [abs_mul,abs_of_nonneg hFder.1]
      exact mul_le_mul_of_nonneg_right hFder.2 (abs_nonneg _)
    have hpowC1 : ContDiff ℝ 1 (Wiener.LocalEnergy.Degenerate.refinedPositivePower p.val) :=
      Wiener.LocalEnergy.Degenerate.refinedPositivePower_contDiff (by linarith only [hp])
    have hphiPowEq : (fun y : PParabolic.Space n × ℝ => (phi y)^p.val) =
        fun y => Wiener.LocalEnergy.Degenerate.refinedPositivePower p.val (phi y) := by
      funext y
      rw [Wiener.LocalEnergy.Degenerate.refinedPositivePower,max_eq_left (hphi01 y).1]
    have hpowCoeff : 0 ≤ p.val*(phi z)^(p.val-1) ∧
        p.val*(phi z)^(p.val-1) ≤ p.val := by
      have hpow0 : 0 ≤ (phi z)^(p.val-1) := Real.rpow_nonneg (hphi01 z).1 _
      have hpow1 : (phi z)^(p.val-1) ≤ 1 := Real.rpow_le_one (hphi01 z).1 (hphi01 z).2
        (by linarith only [hp])
      constructor
      · exact mul_nonneg p.pos.le hpow0
      · calc
          _ ≤ p.val*1 := mul_le_mul_of_nonneg_left hpow1 p.pos.le
          _ = p.val := by ring
    have hpowDeriv : deriv (Wiener.LocalEnergy.Degenerate.refinedPositivePower p.val) (phi z) =
        p.val*(phi z)^(p.val-1) := by
      rw [Wiener.LocalEnergy.Degenerate.refinedPositivePower_deriv (by linarith only [hp]),
        max_eq_left (hphi01 z).1]
    have htimePow : |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y : PParabolic.Space n × ℝ => (phi y)^p.val) z| ≤
        p.val*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z| := by
      rw [hphiPowEq,Wiener.LocalEnergy.Degenerate.refined_testTimeDerivative_comp hpowC1 hphi z,hpowDeriv,
        abs_mul,abs_of_nonneg hpowCoeff.1]
      exact mul_le_mul_of_nonneg_right hpowCoeff.2 (abs_nonneg _)
    have htimeCapF : max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z) 0 ≤ C*L^p.val := by
      have hneg : max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z) 0 ≤
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z| := max_le_iff.mpr ⟨neg_le_abs _,abs_nonneg _⟩
      have htimeBound : p.val*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative eta z| ≤
          2*Ktr*p.val*2^p.val*L^p.val := by
        calc
          _ ≤ p.val*(2*Ktr*2^p.val*L^p.val) :=
            mul_le_mul_of_nonneg_left (htimeEta z hz) p.pos.le
          _ = _ := by ring
      have hCtime : 2*Ktr*p.val*2^p.val ≤ C := by
        have hpSq : p.val ≤ p.val^2 := by
          have hp1 : (1:ℝ) ≤ p.val := (by norm_num : (1:ℝ) < 2).le.trans hp.le
          have hp0 : (0:ℝ) ≤ p.val := le_trans (by norm_num) hp1
          calc
            p.val = p.val*1 := by ring
            _ ≤ p.val*p.val := mul_le_mul_of_nonneg_left hp1 hp0
            _ = p.val^2 := by rw [pow_two]
        have hfac : 0 ≤ 2*Ktr*2^p.val := by positivity
        have hlarge : 2*Ktr*p.val*2^p.val ≤ 2*Ktr*p.val^2*2^p.val := by
          calc
            _ = (2*Ktr*2^p.val)*p.val := by ring
            _ ≤ (2*Ktr*2^p.val)*p.val^2 := mul_le_mul_of_nonneg_left hpSq hfac
            _ = _ := by ring
        have hsp : 0 ≤ 16*Ktr*p.val := by positivity
        have hspP : 0 ≤ p.val^p.val*(16*Ktr)^p.val := by positivity
        have hbase : 0 ≤ 1+16*Ktr*p.val+p.val^p.val*(16*Ktr)^p.val := by positivity
        have hCtimeLarge : 2*Ktr*p.val^2*2^p.val ≤ C := by
          dsimp [C]
          calc
            _ ≤ _ + _ := le_add_of_nonneg_right hbase
            _ = _ := by ring
        exact hlarge.trans hCtimeLarge
      calc
        _ ≤ |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z| := hneg
        _ ≤ p.val*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative eta z| := htimeF
        _ ≤ 2*Ktr*p.val*2^p.val*L^p.val := htimeBound
        _ ≤ C*L^p.val := mul_le_mul_of_nonneg_right hCtime (le_of_lt hLpow)
    have htimeCapPow : max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z) 0 ≤
        C*L^p.val := by
      have hneg : max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z) 0 ≤
          |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z| :=
        max_le_iff.mpr ⟨neg_le_abs _,abs_nonneg _⟩
      have htimeBound : p.val^2*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative eta z| ≤
          2*Ktr*p.val^2*2^p.val*L^p.val := by
        calc
          _ ≤ p.val^2*(2*Ktr*2^p.val*L^p.val) :=
            mul_le_mul_of_nonneg_left (htimeEta z hz) (sq_nonneg p.val)
          _ = _ := by ring
      have hCtime : 2*Ktr*p.val^2*2^p.val ≤ C := by
        have hbase : 0 ≤ 1+16*Ktr*p.val+p.val^p.val*(16*Ktr)^p.val := by positivity
        dsimp [C]
        calc
          _ ≤ _ + _ := le_add_of_nonneg_right hbase
          _ = _ := by ring
      calc
        _ ≤ |PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z| := hneg
        _ ≤ p.val^2*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative eta z| := by
          calc
            _ ≤ p.val*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z| := htimePow
            _ ≤ p.val*(p.val*|PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative eta z|) :=
              mul_le_mul_of_nonneg_left htimeF p.pos.le
            _ = _ := by ring
        _ ≤ 2*Ktr*p.val^2*2^p.val*L^p.val := htimeBound
        _ ≤ C*L^p.val := mul_le_mul_of_nonneg_right hCtime (le_of_lt hLpow)
    have hCsp1 : 16*Ktr*p.val ≤ C := by
      have hbase : 0 ≤ 1+p.val^p.val*(16*Ktr)^p.val+2*Ktr*p.val^2*2^p.val := by positivity
      dsimp [C]
      calc
        _ ≤ _ + _ := le_add_of_nonneg_right hbase
        _ = _ := by ring
    have hCspP : p.val^p.val*(16*Ktr)^p.val ≤ C := by
      have hbase : 0 ≤ 1+16*Ktr*p.val+2*Ktr*p.val^2*2^p.val := by positivity
      dsimp [C]
      calc
        _ ≤ _ + _ := le_add_of_nonneg_right hbase
        _ = _ := by ring
    refine ⟨?_,?_,htimeCapF,htimeCapPow⟩
    · exact hfirst.trans (mul_le_mul_of_nonneg_right hCsp1 (by positivity))
    · calc
        _ ≤ (p.val^p.val*(16*Ktr)^p.val)*(L^p.val*(1-phi z)^(p.val-1)) := by
          simpa only [mul_assoc] using hweighted
        _ ≤ C*(L^p.val*(1-phi z)^(p.val-1)) :=
          mul_le_mul_of_nonneg_right hCspP
            (mul_nonneg (le_of_lt hLpow) (Real.rpow_nonneg (sub_nonneg.mpr (hphi01 z).2) _))
        _ = _ := by ring
  refine ⟨phi, hphi, ⟨Lip,hLip⟩, hphi01, hPlateau,
    ⟨Ksp,hKsp,hKspSub,?_⟩, hTop,?_⟩
  · intro t ht
    exact hphiSliceSupport t
  · have hmeas : MeasurableSet (PParabolic.euclideanBall R ×ˢ Ioo (0:ℝ) b) :=
      (PParabolic.Analysis.isOpen_euclideanBall (n := n) _).measurableSet.prod measurableSet_Ioo
    filter_upwards [ae_restrict_mem hmeas] with z hz
    exact hpoint z hz.2

end Wiener.LocalEnergy.Degenerate
