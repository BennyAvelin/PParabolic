/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.EvolutionSpaces
public import PParabolic.Analysis.API.ExponentGuards
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.Equation.Operator.Euler.Equation
public import PParabolic.FunctionSpaces.API.DirichletValueMaps
public import PParabolic.FunctionSpaces.Sobolev.SupportedSmoothClasses

import PParabolic.Comparison.Weak.NegativePart.ExistsNegativePartTest.Proof
import PParabolic.Equation.Weak.Distribution.AeHomogeneousDualEquationOfDistribution.Proof
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.NegativePartTests
import PParabolic.Equation.Weak.Basic.Integrability
import PParabolic.Equation.Evolution.TruncationDissipativity
import PParabolic.FunctionSpaces.TimeDependent.PositivePartTimeIdentity

/-! Closed-path nonnegativity from the negative-part comparison. This argument combines the homogeneous dual-equation result with the negative-part test.-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace PParabolic.Internal.TierA

open FunctionSpaces FunctionSpaces.Evolution

/-- Apply the shared weak-equation result to joint representatives of the actual
Sobolev derivative, then use the negative-part energy identity to prove closed-time
and spacetime order.
-/
theorem NonnegOfHomogeneousAndNonnegativeLift.nonneg_closedPath_of_negative_part_comparison
    {n : ℕ} (hn : 2 ≤ n) (p : Exponent) (hp2 : 2 < p.val)
    {D : Set (Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {b T : ℝ} (hbt : b < T)
    (U Z : HPath D b T)
    (u : Time b T → Sobolev p ho)
    (z : Time b T → DirichletSpace hn p ho hb)
    (hu : MemLp u p.q (timeMeasure b T))
    (hz : MemLp z p.q (timeMeasure b T))
    (huU : ∀ᵐ t ∂timeMeasure b T,
      (u t).val.fst =ᵐ[spatialMeasure D]
        (HPath.interior U t : Space n → ℝ))
    (hzZ : ∀ᵐ t ∂timeMeasure b T,
      DirichletSpace.toValueLp (old_energy_exponent_bridge hn hp2) (z t) =
        Z.interior t)
    (hU0 : ∀ᵐ t ∂timeMeasure b T,
      ∀ᵐ x ∂spatialMeasure D, 0 ≤ U.interior t x)
    (hZ0 : Z (initialTime hbt) = 0)
    (d : Time b T → DirichletDual hn p ho hb)
    (hd : MemLp d p.dual.q (timeMeasure b T))
    (hderiv : ∀ φ : DirichletSpace hn p ho hb, ∀ ψ : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ioo b T →
      (∫ t, inner ℝ ((U + Z).interior t)
        (DirichletSpace.toValueLp (old_energy_exponent_bridge hn hp2) φ) *
          deriv ψ t.val ∂timeMeasure b T) =
        -(∫ t, d t φ * ψ t.val ∂timeMeasure b T))
    (heq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ t, ∫ x, -(U + Z).interior t x *
          deriv (fun s => φ (x, s)) t.val +
        inner ℝ (Equation.pFlux p
          ((u t).val.snd x + (z t).gradientLp x))
          (smoothSpatialGradient (fun y => φ (y, t.val)) x)
          ∂spatialMeasure D ∂timeMeasure b T) = 0) :
    (∀ t : ClosedTime b T, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ (U + Z) t x) ∧
    (∀ᵐ t ∂timeMeasure b T, ∀ᵐ x ∂spatialMeasure D,
      0 ≤ (U + Z).interior t x) := by
  let hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val :=
    old_energy_exponent_bridge hn hp2
  let : IsFiniteMeasure (spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (spaceTimeMeasure D b T) :=
    inferInstanceAs (IsFiniteMeasure ((spatialMeasure D).prod (timeMeasure b T)))
  let full : Time b T → Sobolev p ho := fun t =>
    u t + DirichletSpace.toSobolevContinuousLinearMap (z t)
  have hfull := PParabolic.Existence.Internal.Replacement.Order.memLp_full_add_dirichlet_and_components hn p hp2 ho hb hbt U Z u z hu hz huU hzZ
  have hfullMem : MemLp full p.q (timeMeasure b T) := by
    simpa only [full] using hfull.1
  have hfullValue : ∀ᵐ t ∂timeMeasure b T,
      (full t).val.fst =ᵐ[spatialMeasure D]
        ((U + Z).interior t : Space n → ℝ) := by
    simpa only [full] using hfull.2.1
  obtain ⟨vLp, GLp, hsections⟩ :=
    FunctionSpaces.Internal.LocalEnergy.Caccioppoli.exists_full_joint_value_gradient
      (D := D) (b := b) (T := T) hb full hfullMem
  let v : Space n × Time b T → ℝ := vLp
  let G : Space n × Time b T → HilbertVec n := GLp
  have hv : AEStronglyMeasurable v (spaceTimeMeasure D b T) :=
    Lp.aestronglyMeasurable vLp
  have hG : AEStronglyMeasurable G (spaceTimeMeasure D b T) :=
    Lp.aestronglyMeasurable GLp
  have hvU : ∀ᵐ t ∂timeMeasure b T,
      (fun x => v (x, t)) =ᵐ[spatialMeasure D]
        ((U + Z).interior t : Space n → ℝ) := by
    filter_upwards [hsections, hfullValue] with t hsec hval
    filter_upwards [hsec.1, hval] with x hx hy
    exact hx.trans hy
  have hGuz : ∀ᵐ t ∂timeMeasure b T,
      (fun x => G (x, t)) =ᵐ[spatialMeasure D]
        (fun x => (u t).val.snd x + (z t).gradientLp x) := by
    filter_upwards [hsections] with t hsec
    filter_upwards [hsec.2, Lp.coeFn_add (u t).val.snd (z t).gradientLp]
      with x hx hadd
    change GLp (x, t) = _ at hx
    change GLp (x, t) = _
    rw [hx, hfull.2.2.2 t, hadd]
    rfl
  have hweak : FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p ho hb hp (U + Z) d := by
    intro φ ψ hψ hc hs
    exact hderiv φ ψ hψ hc hs
  have hjointEq : ∀ φ : Space n × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ D ×ˢ Ioo b T →
      (∫ y, -v y * deriv (fun s => φ (y.1, s)) y.2.val +
        inner ℝ (Equation.pFlux p (G y))
          (smoothSpatialGradient (fun x => φ (x, y.2.val)) y.1)
        ∂spaceTimeMeasure D b T) = 0 := by
    intro φ hφ hc hs
    let θ : Space n × Time b T → ℝ := fun y =>
      Equation.LocalEnergy.Weak.testTimeDerivative φ (y.1, y.2.val)
    let ξ : Space n × Time b T → HilbertVec n := fun y =>
      Equation.LocalEnergy.Weak.testSpatialGradient φ (y.1, y.2.val)
    have hFderivC : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
    obtain ⟨B, hB⟩ := hc.fderiv (𝕜 := ℝ).exists_bound_of_continuous hFderivC
    have hB0 : 0 ≤ B := by
      let tm : Time b T := ⟨(b + T) / 2, by constructor <;> linarith⟩
      exact (norm_nonneg (fderiv ℝ φ (0, tm.val))).trans (hB (0, tm.val))
    have hθc : Continuous θ := by
      change Continuous (fun y : Space n × Time b T =>
        fderiv ℝ φ (y.1, y.2.val) (0, 1))
      exact (hFderivC.clm_apply continuous_const).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hθ : MemLp θ p.dual.q (spaceTimeMeasure D b T) := by
      apply MemLp.of_bound hθc.aestronglyMeasurable B
      filter_upwards with y
      change ‖fderiv ℝ φ (y.1, y.2.val) (0, 1)‖ ≤ B
      calc
        _ ≤ ‖fderiv ℝ φ (y.1, y.2.val)‖ * ‖(0, (1 : ℝ))‖ :=
          (fderiv ℝ φ (y.1, y.2.val)).le_opNorm _
        _ = ‖fderiv ℝ φ (y.1, y.2.val)‖ := by simp
        _ ≤ B := hB (y.1, y.2.val)
    have hξ : MemLp ξ p.q (spaceTimeMeasure D b T) := by
      apply MemLp.of_eval_piLp
      intro i
      have hc_i : Continuous (fun y : Space n × Time b T =>
          fderiv ℝ φ (y.1, y.2.val)
            (FunctionSpaces.Internal.basisVec i, (0 : ℝ))) :=
        (hFderivC.clm_apply continuous_const).comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      apply MemLp.of_bound hc_i.aestronglyMeasurable B
      filter_upwards with y
      have hdir : ‖(FunctionSpaces.Internal.basisVec i, (0 : ℝ))‖ ≤ 1 := by
        simp [FunctionSpaces.Internal.basisVec, Pi.norm_single]
      calc
        |fderiv ℝ φ (y.1, y.2.val)
            (FunctionSpaces.Internal.basisVec i, (0 : ℝ))| =
            ‖fderiv ℝ φ (y.1, y.2.val)
              (FunctionSpaces.Internal.basisVec i, (0 : ℝ))‖ := by
                rw [Real.norm_eq_abs]
        _ ≤ ‖fderiv ℝ φ (y.1, y.2.val)‖ *
            ‖(FunctionSpaces.Internal.basisVec i, (0 : ℝ))‖ :=
              (fderiv ℝ φ (y.1, y.2.val)).le_opNorm _
        _ ≤ B * 1 := mul_le_mul (hB (y.1, y.2.val)) hdir
            (norm_nonneg _) hB0
        _ = B := by ring
    let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
    let f : Space n × Time b T → ℝ := fun y =>
      -v y * θ y + inner ℝ (Equation.pFlux p (G y)) (ξ y)
    have htime : Integrable (fun y => v y * θ y)
        (spaceTimeMeasure D b T) := by
      exact (Lp.memLp vLp).integrable_mul hθ
    have hflux : Integrable (fun y =>
        inner ℝ (Equation.pFlux p (G y)) (ξ y))
        (spaceTimeMeasure D b T) :=
      Equation.Internal.integrable_pFlux_inner p (Lp.memLp GLp) hξ
    have hI : Integrable
        f
        (spaceTimeMeasure D b T) := by
      have heq : f = (fun y => -(v y * θ y) +
          inner ℝ (Equation.pFlux p (G y)) (ξ y)) := by
        funext y
        dsimp [f]
        ring
      rw [heq]
      exact htime.neg.add hflux
    have htimeSection (x : Space n) (t : Time b T) :
        θ (x, t) = deriv (fun s => φ (x, s)) t.val := by
      change fderiv ℝ φ (x, t.val) (0, 1) = _
      have hpath : HasDerivAt (fun s : ℝ => (x, s)) (0, 1) t.val := by
        convert (hasDerivAt_const t.val x).prodMk (hasDerivAt_id t.val) using 1;
          simp
      exact ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
        |>.comp_hasDerivAt t.val hpath).deriv.symm
    have hspaceSection (x : Space n) (t : Time b T) :
        ξ (x, t) = smoothSpatialGradient (fun y => φ (y, t.val)) x := by
      simp only [ξ, Equation.LocalEnergy.Weak.testSpatialGradient,
        smoothSpatialGradient]
      apply PiLp.ext
      intro i
      change fderiv ℝ φ (x, t.val)
          (FunctionSpaces.Internal.basisVec i, 0) =
        fderiv ℝ (fun y : Space n => φ (y, t.val)) x
          (FunctionSpaces.Internal.basisVec i)
      exact (Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section
        (hφ.differentiable (by simp)) x t.val
        (FunctionSpaces.Internal.basisVec i)).symm
    have hsection : ∀ᵐ t ∂timeMeasure b T,
        (fun x => f (x, t)) =ᵐ[spatialMeasure D] (fun x =>
            -(U + Z).interior t x * deriv (fun s => φ (x, s)) t.val +
              inner ℝ (Equation.pFlux p
                ((u t).val.snd x + (z t).gradientLp x))
                (smoothSpatialGradient (fun y => φ (y, t.val)) x)) := by
      filter_upwards [hvU, hGuz] with t htV htG
      filter_upwards [htV, htG] with x hxV hxG
      change -v (x, t) * θ (x, t) +
          inner ℝ (Equation.pFlux p (G (x, t))) (ξ (x, t)) = _
      rw [htimeSection x t, hspaceSection x t]
      rw [hxV, hxG]
    have hiter : (∫ t, ∫ x,
        f (x, t) ∂spatialMeasure D ∂timeMeasure b T) =
        ∫ y, f y
          ∂spaceTimeMeasure D b T := by
      exact (integral_prod_symm _ hI).symm
    have hraw := heq φ hφ hc hs
    have hrawEq : (∫ t, ∫ x,
        -(U + Z).interior t x * deriv (fun s => φ (x, s)) t.val +
          inner ℝ (Equation.pFlux p ((u t).val.snd x +
            (z t).gradientLp x))
            (smoothSpatialGradient (fun y => φ (y, t.val)) x)
          ∂spatialMeasure D ∂timeMeasure b T) =
        ∫ t, ∫ x,
          f (x, t) ∂spatialMeasure D ∂timeMeasure b T := by
      apply integral_congr_ae
      filter_upwards [hsection] with t ht
      exact integral_congr_ae ht.symm
    have htest : (fun y : Space n × Time b T =>
        -v y * deriv (fun s => φ (y.1, s)) y.2.val +
          inner ℝ (Equation.pFlux p (G y))
            (smoothSpatialGradient (fun x => φ (x, y.2.val)) y.1)) = f := by
      funext y
      dsimp [f]
      rw [htimeSection y.1 y.2, hspaceSection y.1 y.2]
    calc
      _ = ∫ y, f y ∂spaceTimeMeasure D b T := integral_congr_ae
        (Eventually.of_forall (fun y => congrFun htest y))
      _ = ∫ t, ∫ x, f (x, t) ∂spatialMeasure D ∂timeMeasure b T := hiter.symm
      _ = ∫ t, ∫ x,
          -(U + Z).interior t x * deriv (fun s => φ (x, s)) t.val +
            inner ℝ (Equation.pFlux p ((u t).val.snd x +
              (z t).gradientLp x))
              (smoothSpatialGradient (fun y => φ (y, t.val)) x)
            ∂spatialMeasure D ∂timeMeasure b T := hrawEq.symm
      _ = 0 := hraw
  have hvFull : ∀ᵐ t ∂timeMeasure b T,
      (fun x => v (x, t)) =ᵐ[spatialMeasure D] (full t).val.fst := by
    filter_upwards [hsections] with t ht
    exact ht.1
  have hGFull : ∀ᵐ t ∂timeMeasure b T,
      (fun x => G (x, t)) =ᵐ[spatialMeasure D] (full t).val.snd := by
    filter_upwards [hsections] with t ht
    exact ht.2
  have hEqProvider :=
    PParabolic.Internal.TierA.ae_homogeneous_dual_equation_of_distribution
      p hp2 hn ho hb b T hbt (U + Z) full d hfullMem hd hfullValue
      hderiv v G hv hG hvFull hGFull hjointEq
  obtain ⟨W, hW, hW0, w, hw, hwW, hwgrad, _, _⟩ :=
    PParabolic.Internal.TierA.exists_negative_part_test
      hn p hp2 ho hb hbt U Z u z hu hz huU hzZ hU0 hZ0
  have hshared : ∀ᵐ t ∂timeMeasure b T,
      DirichletSpace.toValueLp hp (w t) =
        Lp.posPart ((- (U + Z)).interior t - (0 : ValueLp D)) := by
    filter_upwards [hwW] with t ht
    calc
      _ = W.interior t := ht
      _ = W (Time.toClosed t) := rfl
      _ = Lp.posPart (-(U + Z) (Time.toClosed t)) := hW _
      _ = Lp.posPart ((-(U + Z)).interior t - (0 : ValueLp D)) := by
        congr 1
        simp [HPath.interior]
  have hweakNeg :=
    FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative.neg hp hweak
  obtain ⟨hint, henergy⟩ :=
    FunctionSpaces.Internal.Evolution.positivePartEnergy_time_identity
      hp hbt (-(U + Z)) (0 : ValueLp D) hd.neg hw hweakNeg hshared
  have hpos : ∀ t : ClosedTime b T,
      0 ≤ Analysis.Internal.Analysis.positivePartEnergy ((-(U + Z)) t)
        (0 : ValueLp D) := by
    intro t
    exact Analysis.Internal.Analysis.positivePartEnergy_nonneg _ _
  have hfluxSign : ∀ᵐ t ∂timeMeasure b T, -d t (w t) ≤ 0 := by
    filter_upwards [hEqProvider, hwgrad] with t htime hgrad
    have hfullGrad : ∀ᵐ x ∂spatialMeasure D,
        (full t).val.snd x = (u t).val.snd x + (z t).gradientLp x := by
      rw [hfull.2.2.2 t]
      exact Lp.coeFn_add (u t).val.snd (z t).gradientLp
    have hfluxAE : ∀ᵐ x ∂spatialMeasure D,
        inner ℝ (Equation.pFlux p ((full t).val.snd x))
          ((w t).gradientLp x) ≤ 0 := by
      filter_upwards [hgrad, hfullGrad] with x hx hfullx
      rw [hfullx, hx]
      by_cases hneg : (U + Z).interior t x < 0
      · rw [if_pos hneg, inner_neg_right, real_inner_comm,
          Equation.Internal.inner_self_pFlux]
        exact neg_nonpos.mpr (Real.rpow_nonneg (norm_nonneg _) _)
      · rw [if_neg hneg]
        simp
    have hfluxLe : (∫ x, inner ℝ (Equation.pFlux p ((full t).val.snd x))
        ((w t).gradientLp x) ∂spatialMeasure D) ≤ 0 :=
      integral_nonpos_of_ae hfluxAE
    have htimeEq := htime (w t)
    change d t (w t) +
      (∫ x, inner ℝ (Equation.pFlux p ((full t).val.snd x))
        ((w t).gradientLp x) ∂spatialMeasure D) = 0 at htimeEq
    linarith
  have henergyLe : ∀ s t : ClosedTime b T, s.val ≤ t.val →
      Analysis.Internal.Analysis.positivePartEnergy ((-(U + Z)) t)
          (0 : ValueLp D) ≤
        Analysis.Internal.Analysis.positivePartEnergy ((-(U + Z)) s)
          (0 : ValueLp D) := by
    intro s t hst
    have hnonpos : ∀ᵐ τ ∂timeSliceMeasure s t,
        -d τ (w τ) ≤ 0 := ae_restrict_of_ae hfluxSign
    have hIntle : (∫ τ, -d τ (w τ) ∂timeSliceMeasure s t) ≤ 0 :=
      integral_nonpos_of_ae hnonpos
    have hdiff :
        Analysis.Internal.Analysis.positivePartEnergy ((-(U + Z)) t) 0 -
          Analysis.Internal.Analysis.positivePartEnergy ((-(U + Z)) s) 0 ≤ 0 := by
      rw [henergy s t hst]
      exact hIntle
    exact sub_nonpos.mp hdiff
  have hzeroEnergy : ∀ t : ClosedTime b T,
      Analysis.Internal.Analysis.positivePartEnergy ((-(U + Z)) t)
        (0 : ValueLp D) = 0 := by
    intro t
    have hinit_le : (initialTime hbt).val ≤ t.val := t.property.1
    have hi := henergyLe (initialTime hbt) t hinit_le
    have hnonneg := hpos t
    have hpart0 : Lp.posPart
        ((-(U + Z)) (initialTime hbt) - (0 : ValueLp D)) = 0 := by
      have hpath0 := (hW (initialTime hbt)).symm.trans hW0
      simpa [sub_zero] using hpath0
    have hstart : Analysis.Internal.Analysis.positivePartEnergy
        ((-(U + Z)) (initialTime hbt)) (0 : ValueLp D) = 0 := by
      change (1 / 2 : ℝ) *
        ‖Lp.posPart (((-(U + Z)) (initialTime hbt)) - (0 : ValueLp D))‖ ^ 2 = 0
      rw [hpart0]
      simp
    rw [hstart] at hi
    exact le_antisymm hi hnonneg
  have hclosed : ∀ t : ClosedTime b T,
      ∀ᵐ x ∂spatialMeasure D, 0 ≤ (U + Z) t x := by
    intro t
    have horder :=
      Analysis.Internal.Analysis.positivePartEnergy_eq_zero_iff
        ((-(U + Z)) t) (0 : ValueLp D) |>.mp (hzeroEnergy t)
    have hzero : ∀ᵐ x ∂spatialMeasure D,
        (0 : ValueLp D) x = 0 := Lp.coeFn_zero ℝ 2 (spatialMeasure D)
    have hneg := Lp.coeFn_neg ((U + Z) t)
    filter_upwards [horder, hzero, hneg] with x hx hz hn
    have hx0 : ((-(U + Z)) t) x ≤ 0 := by
      simpa only [hz] using hx
    have hn' : ((-(U + Z)) t) x = -((U + Z) t x) := by
      exact hn
    rw [hn'] at hx0
    linarith
  have hspaceTime : ∀ᵐ t ∂timeMeasure b T,
      ∀ᵐ x ∂spatialMeasure D, 0 ≤ (U + Z).interior t x := by
    filter_upwards with t
    simpa only [HPath.interior] using hclosed (Time.toClosed t)
  exact ⟨hclosed, hspaceTime⟩


end PParabolic.Internal.TierA

end
