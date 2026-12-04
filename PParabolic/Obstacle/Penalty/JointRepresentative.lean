/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Obstacle.Penalty.SpatialTranslation
public import PParabolic.FunctionSpaces.TimeDependent.StepProductProfiles
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty


@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction

namespace Wiener.Evolution.Penalty

private theorem spatialLength_le_sqrt_nat_mul_dist {n : ℕ} (hn : 2 ≤ n)
    (x y : PParabolic.Space n) :
    PParabolic.spatialLength (x-y) ≤ Real.sqrt (n : ℝ) * dist x y := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcoord (i : Fin n) : ‖(x-y) i‖ ≤ dist x y := by
    simpa only [dist_eq_norm] using norm_le_pi_norm (x-y) i
  have hsq (i : Fin n) : ((x-y) i)^2 ≤ (dist x y)^2 := by
    have hd : 0 ≤ dist x y := dist_nonneg
    have hs := (sq_le_sq₀ (norm_nonneg ((x-y) i)) hd).2 (hcoord i)
    simpa only [Real.norm_eq_abs, sq_abs] using hs
  have hsum : (∑ i : Fin n, ((x-y) i)^2) ≤ (n : ℝ) * (dist x y)^2 := by
    calc
      _ ≤ ∑ _i : Fin n, (dist x y)^2 := Finset.sum_le_sum fun i _ => hsq i
      _ = (n : ℝ) * (dist x y)^2 := by simp
  rw [PParabolic.spatialLength]
  calc
    Real.sqrt (∑ i : Fin n, ((x-y) i)^2) ≤ Real.sqrt ((n : ℝ) * (dist x y)^2) :=
      Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (n : ℝ) * dist x y := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n),
        Real.sqrt_sq (show 0 ≤ dist x y from dist_nonneg)]

private def l2UniformModulus (n : ℕ) (L ε : ℝ) : ℝ :=
  (ε/2) * Real.sqrt ((ε/(L*Real.sqrt (n:ℝ))) ^ n)

private theorem exists_l2_to_uniform_modulus {n : ℕ} (hn : 2 ≤ n)
    (R : ℝ) (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (u v : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R)) (f g : PParabolic.Space n → ℝ)
    (hf : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), f x = u x)
    (hg : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), g x = v x)
    (hzeroF : ∀ x, R ≤ PParabolic.spatialLength x → f x = 0)
    (hzeroG : ∀ x, R ≤ PParabolic.spatialLength x → g x = 0)
    (hLip : ∀ x y, ‖(f x-g x)-(f y-g y)‖ ≤ L * PParabolic.spatialLength (x-y)) :
    0 < l2UniformModulus n L ε ∧
      (‖u-v‖ < l2UniformModulus n L ε → ∀ x, ‖f x-g x‖ ≤ ε) := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let μ : Measure (PParabolic.Space n) := PParabolic.FunctionSpaces.spatialMeasure D
  let r : ℝ := ε/(2*L*Real.sqrt (n:ℝ))
  let δ : ℝ := l2UniformModulus n L ε
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsqrt : 0 < Real.sqrt (n:ℝ) := Real.sqrt_pos.2 hn0
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hδ : 0 < δ := by
    dsimp [δ, l2UniformModulus, r]
    positivity
  have hrep : (fun x => f x-g x) =ᵐ[μ] fun x => (u-v) x := by
    filter_upwards [hf,hg,Lp.coeFn_sub u v] with x hfx hgx huv
    rw [hfx,hgx]
    exact huv.symm
  have henergy := PParabolic.FunctionSpaces.Internal.Evolution.integral_norm_rpow_lp
    (q := (2:ENNReal)) (by norm_num) (u-v)
  have henergy' : (∫ x, ‖(u-v) x‖^(2:ℝ) ∂μ) = ‖u-v‖^(2:ℝ) := by
    simpa only [ENNReal.toReal_ofNat] using henergy
  have hrepEnergy : (∫ x, ‖f x-g x‖^(2:ℝ) ∂μ) = ‖u-v‖^(2:ℝ) := by
    calc
      _ = ∫ x, ‖(u-v) x‖^(2:ℝ) ∂μ := integral_congr_ae (hrep.mono fun x hx => by
        have hx' : f x-g x = (u-v) x := by simpa using hx
        rw [hx'])
      _ = _ := henergy'
  have hInt : Integrable (fun x => ‖f x-g x‖^(2:ℝ)) μ := by
    have hm : MemLp (fun x => f x-g x) (2:ENNReal) μ :=
      (memLp_congr_ae hrep).mpr (Lp.memLp (u-v))
    simpa only [ENNReal.toReal_ofNat] using
      hm.integrable_norm_rpow (by norm_num) (by norm_num)
  have hlargeLower : ∀ x₀, ε < ‖f x₀-g x₀‖ → δ ≤ ‖u-v‖ := by
    intro x₀ hlarge
    let B := Metric.ball x₀ r
    have hdistScale : L*(Real.sqrt (n:ℝ)*r) = ε/2 := by
      dsimp [r]
      field_simp [ne_of_gt hL,ne_of_gt hsqrt]
    have hnear (y : PParabolic.Space n) (hy : y ∈ B) :
        L*PParabolic.spatialLength (x₀-y) < ε/2 := by
      have hball : dist x₀ y < r := by
        have := Metric.mem_ball.mp hy
        simpa only [dist_comm] using this
      have hlen := spatialLength_le_sqrt_nat_mul_dist hn x₀ y
      calc
        L*PParabolic.spatialLength (x₀-y) ≤ L*(Real.sqrt (n:ℝ)*dist x₀ y) :=
          mul_le_mul_of_nonneg_left hlen hL.le
        _ = (L*Real.sqrt (n:ℝ))*dist x₀ y := by ring
        _ < (L*Real.sqrt (n:ℝ))*r :=
          mul_lt_mul_of_pos_left hball (mul_pos hL hsqrt)
        _ = ε/2 := by nlinarith [hdistScale]
    have hBD : B ⊆ D := by
      intro y hy
      by_contra hyD
      have hyout : R ≤ PParabolic.spatialLength y := le_of_not_gt hyD
      have hzy : f y-g y = 0 := by rw [hzeroF y hyout,hzeroG y hyout]; ring
      have htri : ‖f x₀-g x₀‖ ≤ ‖(f x₀-g x₀)-(f y-g y)‖ + ‖f y-g y‖ := by
        calc
          ‖f x₀-g x₀‖ = ‖((f x₀-g x₀)-(f y-g y))+(f y-g y)‖ := by congr 1; ring
          _ ≤ ‖(f x₀-g x₀)-(f y-g y)‖ + ‖f y-g y‖ := norm_add_le _ _
      have hlt : ‖(f x₀-g x₀)-(f y-g y)‖ < ε/2 :=
        (hLip x₀ y).trans_lt (hnear y hy)
      have htri' : ‖f x₀-g x₀‖ ≤ ‖(f x₀-g x₀)-(f y-g y)‖ := by
        simpa only [hzy, sub_zero, norm_zero, add_zero] using htri
      linarith
    have hpoint (y : PParabolic.Space n) (hy : y ∈ B) : ε/2 < ‖f y-g y‖ := by
      have htri : ‖f x₀-g x₀‖ ≤ ‖(f x₀-g x₀)-(f y-g y)‖ + ‖f y-g y‖ := by
        calc
          ‖f x₀-g x₀‖ = ‖((f x₀-g x₀)-(f y-g y))+(f y-g y)‖ := by congr 1; ring
          _ ≤ ‖(f x₀-g x₀)-(f y-g y)‖ + ‖f y-g y‖ := norm_add_le _ _
      have hlt : ‖(f x₀-g x₀)-(f y-g y)‖ < ε/2 :=
        (hLip x₀ y).trans_lt (hnear y hy)
      linarith
    have hvol : volume B = ENNReal.ofReal ((2*r)^n) := by
      dsimp only [B]
      simpa [Fintype.card_fin] using (Real.volume_pi_ball x₀ hr)
    have hconstInt : IntegrableOn (fun _ : PParabolic.Space n => (ε/2)^(2:ℝ)) B := by
      refine integrableOn_const ?_ ?_
      · rw [hvol]
        exact ENNReal.ofReal_ne_top
      · simp
    have hballInt : IntegrableOn (fun y => ‖f y-g y‖^(2:ℝ)) B :=
      (show IntegrableOn (fun y => ‖f y-g y‖^(2:ℝ)) D volume from hInt).mono_set hBD
    have hballLower :
        (∫ y in B, (ε/2)^(2:ℝ) ∂volume) ≤
          ∫ y in B, ‖f y-g y‖^(2:ℝ) ∂volume := by
      apply setIntegral_mono_on hconstInt hballInt measurableSet_ball
      intro y hy
      exact (Real.rpow_le_rpow (by positivity) (le_of_lt (hpoint y hy)) (by norm_num))
    have hballTotal :
        (∫ y in B, ‖f y-g y‖^(2:ℝ) ∂volume) ≤
          ∫ y in D, ‖f y-g y‖^(2:ℝ) ∂volume := by
      apply setIntegral_mono_set (show IntegrableOn (fun y => ‖f y-g y‖^(2:ℝ)) D volume from hInt)
      · exact Eventually.of_forall fun y => Real.rpow_nonneg (norm_nonneg _) _
      · exact Eventually.of_forall hBD
    have hconstIntegral :
        (∫ y in B, (ε/2)^(2:ℝ) ∂volume) = (ε/2)^2*(2*r)^n := by
      rw [integral_const]
      simp only [measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
      rw [hvol, ENNReal.toReal_ofReal (by positivity)]
      rw [Real.rpow_two]
      ring
    have hnormSq : (ε/2)^2*(2*r)^n ≤ ‖u-v‖^2 := by
      calc
        _ = ∫ y in B, (ε/2)^(2:ℝ) ∂volume := hconstIntegral.symm
        _ ≤ ∫ y in B, ‖f y-g y‖^(2:ℝ) ∂volume := hballLower
        _ ≤ ∫ y in D, ‖f y-g y‖^(2:ℝ) ∂volume := hballTotal
        _ = ∫ y, ‖f y-g y‖^(2:ℝ) ∂μ := rfl
        _ = ‖u-v‖^2 := by simpa only [Real.rpow_two] using hrepEnergy
    have hδsq : δ^2 = (ε/2)^2*(2*r)^n := by
      have hrid : 2*r = ε/(L*Real.sqrt (n:ℝ)) := by
        dsimp [r]
        field_simp [ne_of_gt hL,ne_of_gt hsqrt]
      rw [show δ = (ε/2)*Real.sqrt ((ε/(L*Real.sqrt (n:ℝ)))^n) by
        dsimp [δ,l2UniformModulus]]
      rw [hrid, mul_pow]
      rw [Real.sq_sqrt (pow_nonneg (by positivity : 0 ≤ ε/(L*Real.sqrt (n:ℝ))) n)]
    have hδle : δ ≤ ‖u-v‖ :=
      (sq_le_sq₀ hδ.le (norm_nonneg _)).1 (hδsq ▸ hnormSq)
    exact hδle
  refine ⟨hδ,?_⟩
  intro hsmall x
  by_contra hnot
  have hlarge : ε < ‖f x-g x‖ := lt_of_not_ge hnot
  exact (not_lt_of_ge (hlargeLower x hlarge)) hsmall

private theorem representative_difference_lipschitz {n : ℕ}
    (C : ℝ) (f g : PParabolic.Space n → ℝ)
    (hf : ∀ x y, |f x-f y| ≤ C*PParabolic.spatialLength (x-y))
    (hg : ∀ x y, |g x-g y| ≤ C*PParabolic.spatialLength (x-y)) :
    ∀ x y, ‖(f x-g x)-(f y-g y)‖ ≤ (2*C+1)*PParabolic.spatialLength (x-y) := by
  intro x y
  have hlen : 0 ≤ PParabolic.spatialLength (x-y) := by
    rw [PParabolic.Analysis.spatialLength_eq_norm]
    exact norm_nonneg _
  calc
    ‖(f x-g x)-(f y-g y)‖ = ‖(f x-f y)-(g x-g y)‖ := by congr 1; ring
    _ ≤ ‖f x-f y‖+‖g x-g y‖ := norm_sub_le _ _
    _ = |f x-f y|+|g x-g y| := by rw [Real.norm_eq_abs,Real.norm_eq_abs]
    _ ≤ C*PParabolic.spatialLength (x-y)+C*PParabolic.spatialLength (x-y) := add_le_add (hf x y) (hg x y)
    _ ≤ (2*C+1)*PParabolic.spatialLength (x-y) := by nlinarith

/-- The spatial Lipschitz representatives of a continuous L² path extend to a
jointly continuous global representative. The representative at each time is
unique because the quantitative L²-to-uniform estimate applies to the
difference of any two candidates. -/
theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_hpath_lipschitz_representatives_extend {n : ℕ}
    (hn : 2 ≤ n) (R : ℝ) (hR : 0 < R) (b T : ℝ)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T) (C : ℝ) (hC : 0 ≤ C)
    (hslice : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∃ f : PParabolic.Space n → ℝ,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), f x = u t x) ∧
      (∀ x, R ≤ PParabolic.spatialLength x → f x = 0) ∧
      (∀ x y, |f x-f y| ≤ C*PParabolic.spatialLength (x-y))) :
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.ClosedTime b T → ℝ,
      Continuous U ∧
      (∀ t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), U (x,t) = u t x) ∧
      (∀ t x, R ≤ PParabolic.spatialLength x → U (x,t) = 0) := by
  classical
  let P (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (f : PParabolic.Space n → ℝ) : Prop :=
    (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), f x = u t x) ∧
    (∀ x, R ≤ PParabolic.spatialLength x → f x = 0) ∧
    (∀ x y, |f x-f y| ≤ C*PParabolic.spatialLength (x-y))
  have hex (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : ∃! f, P t f := by
    obtain ⟨f,hf,hzero,hLip⟩ := hslice t
    refine ⟨f,⟨hf,hzero,hLip⟩,?_⟩
    intro g hg
    apply funext
    intro x
    by_contra hne
    let ε : ℝ := ‖f x-g x‖/2
    have hfg : f x ≠ g x := by
      intro hh
      exact hne hh.symm
    have hε : 0 < ε := by
      dsimp [ε]
      exact half_pos (abs_pos.mpr (sub_ne_zero.mpr hfg))
    have hLipDiff := Wiener.Evolution.Penalty.representative_difference_lipschitz C f g hLip hg.2.2
    have hmod := Wiener.Evolution.Penalty.exists_l2_to_uniform_modulus hn R (2*C+1) ε
      (by linarith) hε (u t) (u t) f g hf hg.1 hzero hg.2.1 hLipDiff
    have hsmall : ‖u t-u t‖ < Wiener.Evolution.Penalty.l2UniformModulus n (2*C+1) ε := by
      simpa using hmod.1
    have hclose := hmod.2 hsmall x
    dsimp [ε] at hclose
    have hpos : 0 < |f x-g x| := abs_pos.mpr (sub_ne_zero.mpr hfg)
    linarith
  let rep : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → PParabolic.Space n → ℝ := fun t =>
    Classical.choose (ExistsUnique.exists (hex t))
  have hrep : ∀ t, P t (rep t) := fun t =>
    Classical.choose_spec (ExistsUnique.exists (hex t))
  have hmetric (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      LipschitzWith ⟨C*Real.sqrt (n:ℝ),mul_nonneg hC (Real.sqrt_nonneg _)⟩ (rep t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq]
    calc
      |rep t x-rep t y| ≤ C*PParabolic.spatialLength (x-y) := (hrep t).2.2 x y
      _ ≤ C*(Real.sqrt (n:ℝ)*dist x y) :=
        mul_le_mul_of_nonneg_left (Wiener.Evolution.Penalty.spatialLength_le_sqrt_nat_mul_dist hn x y) hC
      _ = (C*Real.sqrt (n:ℝ))*dist x y := by ring
  have hpointBound (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) (x : PParabolic.Space n) :
      |rep t x| ≤ |rep t 0|+C*R := by
    by_cases hx : R ≤ PParabolic.spatialLength x
    · rw [(hrep t).2.1 x hx]
      simp
      positivity
    · have hxlen : PParabolic.spatialLength x < R := lt_of_not_ge hx
      have htri : |rep t x| ≤ |rep t x-rep t 0|+|rep t 0| := by
        calc
          |rep t x| = |(rep t x-rep t 0)+rep t 0| := by congr 1; ring
          _ ≤ |rep t x-rep t 0|+|rep t 0| := abs_add_le _ _
      have hLip0 : |rep t x-rep t 0| ≤ C*PParabolic.spatialLength x := by
        simpa only [sub_zero] using (hrep t).2.2 x 0
      calc
        |rep t x| ≤ |rep t x-rep t 0|+|rep t 0| := htri
        _ ≤ C*PParabolic.spatialLength x+|rep t 0| := add_le_add hLip0 le_rfl
        _ ≤ |rep t 0|+C*R := by
          nlinarith [mul_le_mul_of_nonneg_left hxlen.le hC]
  let q : PParabolic.FunctionSpaces.Evolution.ClosedTime b T → PParabolic.Space n →ᵇ ℝ := fun t =>
    BoundedContinuousFunction.mk
      ⟨rep t,(hmetric t).continuous⟩
      ⟨2*(|rep t 0|+C*R),by
        intro x y
        rw [Real.dist_eq]
        calc
          |rep t x-rep t y| ≤ |rep t x|+|rep t y| := abs_sub _ _
          _ ≤ (|rep t 0|+C*R)+(|rep t 0|+C*R) :=
            add_le_add (hpointBound t x) (hpointBound t y)
          _ = 2*(|rep t 0|+C*R) := by ring⟩
  have huniform (ε : ℝ) (hε : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ s t, ‖u s-u t‖ < δ →
        ∀ x, ‖rep s x-rep t x‖ ≤ ε := by
    let δ : ℝ := Wiener.Evolution.Penalty.l2UniformModulus n (2*C+1) ε
    refine ⟨δ,?_ , ?_⟩
    · dsimp [δ,Wiener.Evolution.Penalty.l2UniformModulus]
      positivity
    · intro s t hst x
      have hLipDiff := Wiener.Evolution.Penalty.representative_difference_lipschitz C (rep s) (rep t)
        (hrep s).2.2 (hrep t).2.2
      have hmod := Wiener.Evolution.Penalty.exists_l2_to_uniform_modulus hn R (2*C+1) ε
        (by linarith) hε (u s) (u t) (rep s) (rep t)
        (hrep s).1 (hrep t).1 (hrep s).2.1 (hrep t).2.1 hLipDiff
      exact hmod.2 (by simpa [δ] using hst) x
  have hqcont : Continuous q := by
    apply Metric.continuous_iff.mpr
    intro t ε hε
    obtain ⟨δ,hδ,hmod⟩ := huniform (ε/2) (half_pos hε)
    obtain ⟨η,hη,hnear⟩ := Metric.continuousAt_iff.mp
      (u.continuous.continuousAt) δ hδ
    refine ⟨η,hη,?_⟩
    intro s hs
    have hL2 : ‖u s-u t‖ < δ := by
      simpa only [dist_eq_norm] using hnear hs
    have hpoint := hmod s t hL2
    have hnorm : ‖q s-q t‖ ≤ ε/2 :=
      (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => by
        change ‖rep s x-rep t x‖ ≤ ε/2
        exact hpoint x
    rw [dist_eq_norm]
    exact lt_of_le_of_lt hnorm (by linarith)
  refine ⟨fun z => q z.2 z.1,?_ ,?_⟩
  · exact ContinuousEval.continuous_eval.comp
      ((hqcont.comp continuous_snd).prodMk continuous_fst)
  · refine ⟨?_,?_⟩
    · intro t
      exact (hrep t).1
    · intro t x hx
      exact (hrep t).2.1 x hx

theorem _root_.PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_penalization_original_joint_application
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val) (hp2 : p.val < 2)
    (R : ℝ) (hR : 0 < R) (b c : ℝ) (hbc : b < c)
    (a : ℝ) (ha : 0 < a) (ψ : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hψbounds : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (Kψ : NNReal) (hKψ : ∀ t : ℝ, LipschitzWith Kψ (fun x => ψ (x,t)))
    (N : ℕ) (hN : 1 ≤ N) (T : ℝ) :
    ∃ hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val,
    ∃ u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b (max T c+1),
    ∃ K_N : NNReal,
    ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.ClosedTime b (max T c+1) → ℝ,
      PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp (by
          have hcT : c < max T c+1 := by linarith [le_max_right T c]
          exact lt_trans hbc hcT)
        0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) u ∧
      LipschitzOnWith K_N (PParabolic.Obstacle.Internal.Evolution.Penalty.torsionBarrier (n := n) p R a N)
        (closure (PParabolic.euclideanBall R)) ∧
      Continuous U ∧
      (∀ t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), U (x,t)=u t x) ∧
      (∀ t x, R ≤ PParabolic.spatialLength x → U (x,t)=0) := by
  obtain ⟨hp,u,hu,K_N,hKNlip,_hshift,hslices⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_penalization_original_spatial_application n hn p hpc hp2 R hR b c hbc
      a ha ψ hψ hcψ hsψ hψbounds Kψ hKψ N hN T
  have hC : 0 ≤ (Kψ:ℝ)+(K_N:ℝ) := by positivity
  have hslice : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (max T c+1), ∃ f : PParabolic.Space n → ℝ,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), f x = u t x) ∧
      (∀ x, R ≤ PParabolic.spatialLength x → f x = 0) ∧
      (∀ x y, |f x-f y| ≤ ((Kψ:ℝ)+(K_N:ℝ))*PParabolic.spatialLength (x-y)) := by
    intro t
    obtain ⟨f,hf,hfz,hfLip⟩ := hslices t
    exact ⟨f,hf,hfz,hfLip⟩
  obtain ⟨U,hU,hUrep,hUz⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.continuous_hpath_lipschitz_representatives_extend hn R hR b (max T c+1) u
      ((Kψ:ℝ)+(K_N:ℝ)) hC hslice
  exact ⟨hp,u,K_N,U,hu,hKNlip,hU,hUrep,hUz⟩

end Wiener.Evolution.Penalty
