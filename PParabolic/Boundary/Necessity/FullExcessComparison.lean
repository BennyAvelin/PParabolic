/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.ExcessComparisonComposition
public import PParabolic.FunctionSpaces.TimeDependent.FullEnergy
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem constant_weak_gradient {n : ℕ} {D : Set (PParabolic.Space n)} (H : ℝ) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun _ => H) (fun _ _ => 0) := by
  intro i φ hφ hc hs
  have hd : Continuous (fun x => (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc := hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hi := (hd.const_mul H).integrable_of_hasCompactSupport hdc.mul_left (μ := volume)
  have hz : (∫ x, H * (fderiv ℝ φ x) (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0 := by
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun _ : PParabolic.Space n => H) (g := φ) (v := PParabolic.FunctionSpaces.Internal.basisVec i)
      (by simp) hi (hφ.continuous.const_mul H |>.integrable_of_hasCompactSupport hc.mul_left)
      (fun _ _ => differentiableAt_const _) (fun x _ => hφ.differentiable (by simp) x)
    simpa only [fderiv_const_apply, zero_apply, zero_mul, integral_zero, neg_zero] using h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => ?_), hz]
  · simp only [zero_mul, integral_zero, neg_zero]
  · have hx' : x ∉ tsupport (fun y => (fderiv ℝ φ y) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
      fun h => hx ((tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)).trans hs h)
    rw [image_eq_zero_of_notMem_tsupport hx', mul_zero]

private theorem exists_sobolev_constant {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)] (H : ℝ) :
    ∃ a : PParabolic.Sobolev p ho,
      (a.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => H) ∧ a.val.snd = 0 := by
  have hm : MemLp (fun _ : PParabolic.Space n => H) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const H
  let a := hm.toLp (fun _ => H)
  have ha : (a : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => H) := hm.coeFn_toLp
  let pair : PParabolic.FunctionSpaces.SobolevLpPair p D := WithLp.toLp p.q (a,0)
  have hp : PParabolic.FunctionSpaces.Internal.IsSobolevPair p D pair := by
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (constant_weak_gradient (D := D) H)) ha.symm)
    intro i
    filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    exact (congrArg (fun v : PParabolic.HilbertVec n => v i) hx).symm
  exact ⟨⟨pair,hp⟩,ha,rfl⟩

private theorem closed_test_integrable {b T : ℝ}
    (F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ)) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => F (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  apply (MemLp.of_bound
    (F.continuous.comp (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed b T)).aestronglyMeasurable
    ‖F‖ (Eventually.of_forall fun t => F.norm_coe_le_norm (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) :
      MemLp _ 1 _).integrable le_rfl

private theorem integral_time_deriv_zero {b T : ℝ} (hbt : b < T)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hs : tsupport φ ⊆ Ioo b T) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, deriv φ t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 := by
  have heq := intervalIntegral.integral_deriv_eq_sub
    (a := b) (b := T) (fun x _ => hφ.differentiable (by simp) x)
    ((hφ.continuous_deriv (by simp)).intervalIntegrable b T)
  have hb : φ b = 0 := image_eq_zero_of_notMem_tsupport (by intro h; exact (hs h).1.false)
  have hT : φ T = 0 := image_eq_zero_of_notMem_tsupport (by intro h; exact (hs h).2.false)
  rw [hb,hT,sub_self] at heq
  change (∫ t : Ioo b T, deriv φ t.val ∂volume.comap (Subtype.val : Ioo b T → ℝ)) = 0
  rw [integral_subtype_comap measurableSet_Ioo (deriv φ)]
  rw [intervalIntegral.integral_of_le hbt.le, integral_Ioc_eq_integral_Ioo] at heq
  exact heq

private theorem derivative_add_constant_path
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (a : PParabolic.FunctionSpaces.ValueLp D)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u d) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp
      (ContinuousMap.const _ a + u) d := by
  intro q φ hφ hc hs
  have hi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      inner ℝ (u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp q) * deriv φ t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    exact closed_test_integrable ⟨_,
      (u.continuous.inner continuous_const).mul
        ((hφ.continuous_deriv (by simp)).comp continuous_subtype_val)⟩
  have hcint : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      inner ℝ a (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp q) * deriv φ t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    exact closed_test_integrable ⟨_, continuous_const.mul
      ((hφ.continuous_deriv (by simp)).comp continuous_subtype_val)⟩
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
    inner ℝ (a + u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp q) * deriv φ t.val
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
  simp_rw [inner_add_left, add_mul]
  rw [integral_add hcint hi, integral_const_mul, integral_time_deriv_zero hbt hφ hs,
    mul_zero, zero_add]
  exact hd q φ hφ hc hs

private theorem shift_homogeneous_full_witness
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (z : PParabolic.FunctionSpaces.Evolution.HPath D b T) (H : ℝ)
    (w0 : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (h : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) z w0 d) :
    ∃ (v k : PParabolic.FunctionSpaces.Evolution.HPath D b T)
      (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho),
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        k t x = H ∧ v t x = H + z t x) ∧
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v w d ∧
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v k ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ q : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        d t q + ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((w t).val.snd x)) (q.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D = 0) := by
  let a : PParabolic.FunctionSpaces.ValueLp D := PParabolic.Analysis.Internal.Analysis.constantThreshold H
  have ha : (a : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => H) :=
    PParabolic.Analysis.Internal.Analysis.coeFn_constantThreshold H
  obtain ⟨aS,haS,hgS⟩ := exists_sobolev_constant p ho H
  let k : PParabolic.FunctionSpaces.Evolution.HPath D b T := ContinuousMap.const _ a
  let v : PParabolic.FunctionSpaces.Evolution.HPath D b T := k + z
  let w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho :=
    fun t => aS + PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w0 t)
  have hpaths (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      k t x = H ∧ v t x = H + z t x := by
    filter_upwards [ha,Lp.coeFn_add a (z t)] with x hx hadd
    exact ⟨hx, by change (a+z t) x = H+z t x; simp only [hadd,Pi.add_apply,hx]⟩
  have hgrad (t : PParabolic.FunctionSpaces.Evolution.Time b T) : (w t).val.snd = (w0 t).gradientLp := by
    change aS.val.snd + (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (w0 t)).val.snd = _
    rw [hgS,zero_add,PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd]
  refine ⟨v,k,w,hpaths,?_,?_,?_⟩
  · refine ⟨(memLp_const aS).add
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap.comp_memLp' h.1),h.2.1,?_,?_⟩
    · filter_upwards [h.2.2.1] with t ht
      have he : (w t).val.fst = aS.val.fst + (w0 t).scalarLp := rfl
      filter_upwards [Lp.coeFn_add aS.val.fst (w0 t).scalarLp,
        haS, (w0 t).toValueLp_ae hp, ha,
        Lp.coeFn_add a (z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))] with x hx hax hwx hax' hzx
      change (w t).val.fst x = (a+z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) x
      rw [he,hx,hzx,Pi.add_apply,Pi.add_apply,hax,hax',← hwx,ht]
      rfl
    · exact derivative_add_constant_path hn p ho hb hp hbt z a d h.2.2.2.1
  · refine ⟨w0,h.1,?_⟩
    filter_upwards [h.2.2.1] with t ht
    change PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp (w0 t) = (a+z _) - a
    rw [ht]
    abel
  · filter_upwards [h.2.2.2.2] with t ht
    intro q
    rw [hgrad]
    simpa only [zero_mul,integral_zero] using ht q

theorem _root_.PParabolic.Boundary.Internal.Necessity.exists_full_constant_lateral_excess_comparison
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (R : ℝ) (hR : 0 < R) (b T : ℝ) (hbt : b < T)
    (c H : ℝ) (hc : 0 ≤ c) (hcH : c < H)
    (u0 : PParabolic.Space n → ℝ) (hu0 : MemLp u0 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)))
    (hbound : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ u0 x ∧ u0 x ≤ H) :
    let hpH : 2*(n:ℝ)/((n:ℝ)+2) < p.val := by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hd1 : (0 : ℝ) < (n : ℝ)+1 := by positivity
      have hd2 : (0 : ℝ) < (n : ℝ)+2 := by positivity
      have hcmp : 2*(n:ℝ)/((n:ℝ)+2) < 2*(n:ℝ)/((n:ℝ)+1) :=
        (div_lt_div_iff₀ hd2 hd1).mpr (by nlinarith)
      exact hcmp.trans hp
    
    ∃ z0 : PParabolic.FunctionSpaces.ValueLp (PParabolic.euclideanBall R),
      (z0 : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        (fun x => max (u0 x) c-H) ∧
      ∃ z : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T,
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpH hbt z0 (fun _ _ _ => 0) z ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), c ≤ H+z t x ∧ H+z t x ≤ H) ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          H+z (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x = max (u0 x) c) ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), c-H ≤ z0 x ∧ z0 x ≤ 0) ∧
        ∃ (v k : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
          (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R))
          (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
            (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)),
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
            k t x = H ∧ v t x = H + z t x) ∧
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hpH v w d ∧
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hpH v k ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ q : PParabolic.FunctionSpaces.DirichletSpace hn p
            (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
            d t q + ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((w t).val.snd x)) (q.gradientLp x)
              ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) = 0) ∧
          (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
            c ≤ v t x ∧ v t x ≤ H) ∧
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
            v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x = max (u0 x) c) := by
  dsimp only
  obtain ⟨z0, hz0, z, hz, hrange, hinitial⟩ :=
    PParabolic.Boundary.Internal.Necessity.exists_constant_lateral_excess_comparison n hn p hp hp2 R hR b T hbt c H hc hcH u0 hu0 hbound
  refine ⟨z0, hz0, z, hz, hrange, hinitial, ?_, ?_⟩
  · filter_upwards [hz0, hbound] with x hx hbnd
    rw [hx]
    constructor
    · linarith only [le_max_right (u0 x) c]
    · exact sub_nonpos.mpr (max_le hbnd.2 hcH.le)
  · let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
    obtain ⟨w0,d,hw⟩ := hz.2
    obtain ⟨v,k,w,hpaths,hfull,hlat,hpde⟩ :=
      Wiener.Necessity.shift_homogeneous_full_witness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) _ hbt z H w0 d hw
    refine ⟨v,k,w,d,hpaths,hfull,hlat,hpde,?_,?_⟩
    · intro t
      filter_upwards [hpaths t,hrange t] with x hx hr
      rw [hx.2]
      exact hr
    · filter_upwards [hpaths (PParabolic.FunctionSpaces.Evolution.initialTime hbt),hinitial] with x hx hi
      rw [hx.2]
      exact hi

end Wiener.Necessity
