/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Singular.Necessity.ExcessComparison
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.Necessity

theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_constant_sobolev_class_source {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)] (k : ℝ) :
    ∃ a : PParabolic.Sobolev p ho,
      (a.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => k) ∧ a.val.snd = 0 := by
  have hk : MemLp (fun _ : PParabolic.Space n => k) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const k
  let v := hk.toLp (fun _ => k)
  let pair : PParabolic.FunctionSpaces.SobolevLpPair p D := WithLp.toLp p.q (v,0)
  have hw : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun _ => k) (fun _ _ => 0) := by
    have hu : PParabolic.FunctionSpaces.HasWeakGradientOn univ (fun _ : PParabolic.Space n => k) (fun _ _ => 0) := by
      intro i
      simpa only [fderiv_const_apply,zero_apply] using
        (PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ (i := i) (contDiff_const : ContDiff ℝ 1 (fun _ : PParabolic.Space n => k)))
    exact PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono (subset_univ D) hu
  have hp : PParabolic.FunctionSpaces.Internal.IsSobolevPair p D pair := by
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) hk.coeFn_toLp.symm)
    intro i
    filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    exact (congrArg (fun w : PParabolic.HilbertVec n => w i) hx).symm
  exact ⟨⟨pair,hp⟩,hk.coeFn_toLp,rfl⟩

theorem _root_.PParabolic.Regularity.Internal.Necessity.distributional_derivative_add_const_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (a : PParabolic.FunctionSpaces.ValueLp D)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp u d) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp
      (u + ContinuousMap.const _ a) d := by
  intro v phi hphi hc hs
  have hi := PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed
    (fun t => inner ℝ (u t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * deriv phi t.val)
    ((u.continuous.inner continuous_const).mul
      ((hphi.continuous_deriv (by simp)).comp continuous_subtype_val))
  have hj := PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed
    (fun t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T => inner ℝ a ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) * deriv phi t.val)
    (continuous_const.mul ((hphi.continuous_deriv (by simp)).comp continuous_subtype_val))
  have hz : (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, deriv phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 := by
    rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp,← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hbt.le]
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hphi.differentiable (by simp) x)
      ((hphi.continuous_deriv (by simp)).intervalIntegrable b T)]
    have hb0 : phi b = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hs h).1.false)
    have hT0 : phi T = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hs h).2.false)
    rw [hb0,hT0,sub_self]
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, inner ℝ (u (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)+a) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) hp)) *
    deriv phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
  simp only [inner_add_left,add_mul]
  simp only [PParabolic.FunctionSpaces.Evolution.Time.Internal.toClosed_val] at hi hj
  rw [integral_add hi hj,integral_const_mul,hz,mul_zero,add_zero]
  exact hd v phi hphi hc hs

private theorem exists_shifted_full_energy_source
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)]
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (k : ℝ)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (he : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp (fun _ _ _ => 0) u z d) :
    ∃ (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (w : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho),
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u t x+k)) ∧
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P w d ∧
      (∀ t, (w t).val.snd = (z t).gradientLp) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        d t v + ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((w t).val.snd x)) (v.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D = 0) := by
  obtain ⟨a,ha,hag⟩ := PParabolic.Regularity.Internal.Necessity.exists_constant_sobolev_class_source p ho k
  let v : PParabolic.FunctionSpaces.ValueLp D := PParabolic.Analysis.Internal.Analysis.constantThreshold k
  have hv : (v : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => k) :=
    PParabolic.Analysis.Internal.Analysis.coeFn_constantThreshold k
  let P := u + ContinuousMap.const _ v
  let w := fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t) + a
  have hP (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u t x+k) := by
    filter_upwards [Lp.coeFn_add (u t) v,hv] with x hx hy
    change (u t+v : PParabolic.FunctionSpaces.ValueLp D) x = _
    rw [hx,Pi.add_apply,hy]
  have hfull := he.toFullEnergyWitness hp
  have hw : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P w d := by
    refine ⟨hfull.1.add (memLp_const a),hfull.2.1,?_,?_⟩
    · filter_upwards [hfull.2.2.1] with t ht
      filter_upwards [Lp.coeFn_add (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)).val.fst a.val.fst,
        ht,ha,hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hy hz hPt
      change ((PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)).val.fst+a.val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x = _
      rw [hx,Pi.add_apply,hy,hz]
      exact hPt.symm
    · exact PParabolic.Regularity.Internal.Necessity.distributional_derivative_add_const_source hn p ho hb hp hbt u v d hfull.2.2.2
  have hg (t : PParabolic.FunctionSpaces.Evolution.Time b T) : (w t).val.snd = (z t).gradientLp := by
    change (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)).val.snd+a.val.snd = _
    rw [hag,add_zero]
    rfl
  refine ⟨P,w,hP,hw,hg,?_⟩
  filter_upwards [he.2.2.2.2] with t ht
  intro v
  rw [hg]
  simpa only [zero_mul,integral_zero] using ht v

private theorem exists_excess_comparison_shift_mass_smoothing
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (theta : ℝ) (htheta0 : 0 < theta) (htheta1 : theta < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R b T c H : ℝ), 0 < R → ∀ hT : 0 < T,
      0 ≤ c → c < H → ∀ (u0 : PParabolic.Space n → ℝ),
      MemLp u0 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) →
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ u0 x ∧ u0 x ≤ H) →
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
      ∃ z : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b (b+T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
          (PParabolic.Analysis.isBounded_euclideanBall R) hpH (lt_add_of_pos_right b hT)
            z0 (fun _ _ _ => 0) z ∧
        (∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T),
          ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), c ≤ H+z τ x ∧ H+z τ x ≤ H) ∧
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
          H+z (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right b hT)) x = max (u0 x) c) ∧
        (∃ (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b (b+T))
          (Z : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          (∀ τ : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T),
            (P τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (fun x => H+z τ x-c)) ∧
          PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall R) b (b+T) Z g ∧
          (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b+T),
            (fun x => Z (x,τ.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              (P.interior τ : PParabolic.Space n → ℝ)) ∧
          (∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b (b+T),
            0 ≤ Z y ∧ Z y ≤ H-c) ∧
          (∃ (w : PParabolic.FunctionSpaces.Evolution.Time b (b+T) → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R))
            (d : PParabolic.FunctionSpaces.Evolution.Time b (b+T) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
              (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)),
            PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R)
              (PParabolic.Analysis.isBounded_euclideanBall R) hpH P w d ∧
            (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b+T),
              (fun x => g (x,τ.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
                ((w τ).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) ∧
            (∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b+T),
              ∀ φ : PParabolic.FunctionSpaces.DirichletSpace hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R),
                d τ φ + ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((w τ).val.snd x)) (φ.gradientLp x)
                  ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R) = 0)) ∧
          (∫ x in PParabolic.euclideanBall R, P (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right b hT)) x) =
            (∫ x in PParabolic.euclideanBall R, max (u0 x-c) 0) ∧
          Tendsto (fun t => eLpNorm
            (fun x => Z (x,t)-P (PParabolic.FunctionSpaces.Evolution.initialTime (lt_add_of_pos_right b hT)) x) 1
              (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)))
            (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b (b+T)) (𝓝 0) ∧
          (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (theta*R)),
            P (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hT)) x ≤
              C*(T^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val))*
                (∫ x in PParabolic.euclideanBall R, max (u0 x-c) 0)^(p.val/((n:ℝ)*(p.val-2)+p.val))+
                (T/R^p.val)^(1/(2-p.val))))) ∧
        (∫ x in PParabolic.euclideanBall R, H+z0 x-c) =
          (∫ x in PParabolic.euclideanBall R, max (u0 x-c) 0) ∧
        (let lambda := (n : ℝ)*(p.val-2)+p.val
         let E0 := ∫ x in PParabolic.euclideanBall R, max (u0 x-c) 0
         let cplus := c+C*(T^(-(n:ℝ)/lambda)*E0^(p.val/lambda)+
           (T/R^p.val)^(1/(2-p.val)))
         (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (theta*R)),
           H+z (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hT)) x ≤ cplus) ∧
         (∀ V : PParabolic.Space n → ℝ, ContinuousOn V (PParabolic.euclideanBall (theta*R)) →
           V =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (theta*R))]
             (fun x => H+z (PParabolic.FunctionSpaces.Evolution.terminalTime (lt_add_of_pos_right b hT)) x) →
           ∀ x ∈ PParabolic.euclideanBall (theta*R), V x ≤ cplus)) := by
  obtain ⟨C, hC, hsmooth⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_terminal_smoothing_constant
    n hn p hp hp2 theta htheta0 htheta1
  refine ⟨C, hC, ?_⟩
  intro R b T c H hR hT hc hcH u0 hu0 hbound
  dsimp only
  have hbt : b < b+T := lt_add_of_pos_right b hT
  obtain ⟨z0, hz0, z, hz, hbnd, hinitial⟩ := PParabolic.Regularity.Internal.Necessity.exists_shifted_excess_comparison
    n hn p hp hp2 R hR b (b+T) hbt c H hc hcH u0 hu0 hbound
  let μ := PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) R).measure_lt_top.ne
  obtain ⟨Z,d,hE⟩ := hz.2
  obtain ⟨P,w,hP0,hfull,hgrad,hpde⟩ := exists_shifted_full_energy_source
    hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) _ hbt z (H-c) Z d hE
  have hP (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T)) :
      (P t : PParabolic.Space n → ℝ) =ᵐ[μ] (fun x => H+z t x-c) := by
    filter_upwards [hP0 t] with x hx
    rw [hx]
    ring
  obtain ⟨u,g,hraw,hshare⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_of_evolutionWitness
    hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) _ hbt z Z d hE
  let U : PParabolic.Space n × ℝ → ℝ := fun y => u y+(H-c)
  have hU := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.add_const (h := hraw) (H-c))
  have hshareP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b+T),
      (fun x => U (x,t.val)) =ᵐ[μ] (P.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hshare] with t ht
    filter_upwards [ht.1, hP (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hy
    change u (x,t.val)+(H-c) = _
    change u (x,t.val)+(H-c) = P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x
    change u (x,t.val) = z (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) x at hx
    rw [hy, hx]
    ring
  have hmap : MeasurePreserving
      (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := b) (T := b+T))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b (b+T))
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b (b+T)) :=
    ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime b (b+T)).measurable,
      PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure (PParabolic.euclideanBall R) b (b+T)⟩
  have hmeas : AEStronglyMeasurable
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b (b+T) => U (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b (b+T)) :=
    hU.value_aestronglyMeasurable.comp_measurePreserving hmap
  have hPrange (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b (b+T)) :
      ∀ᵐ x ∂μ, 0 ≤ P t x ∧ P t x ≤ H-c := by
    filter_upwards [hbnd t, hP t] with x hx hy
    rw [hy]
    constructor <;> linarith only [hx.1,hx.2]
  have hrange := PParabolic.Existence.Internal.Evolution.ae_spaceTime_interval_of_slices (PParabolic.Analysis.isBounded_euclideanBall R)
    P (H-c) hmeas hshareP (Eventually.of_forall fun t => hPrange (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
  have hrawRange : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b (b+T),
      0 ≤ U y ∧ U y ≤ H-c :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (D := PParabolic.euclideanBall R)
      (b := b) (T := b+T) (P := fun y => 0 ≤ U y ∧ U y ≤ H-c)).mp hrange
  have htrace := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.initial_L1_trace_of_HPath
    (PParabolic.Analysis.isBounded_euclideanBall R) hbt P U hshareP
  have hmass : (∫ x in PParabolic.euclideanBall R, H+z0 x-c) =
      ∫ x in PParabolic.euclideanBall R, max (u0 x-c) 0 := by
    apply integral_congr_ae
    filter_upwards [hz0] with x hx
    rw [hx]
    by_cases hu : u0 x ≤ c
    · rw [max_eq_right hu, max_eq_right (sub_nonpos.mpr hu)]
      ring
    · rw [max_eq_left (le_of_not_ge hu), max_eq_left (sub_nonneg.mpr (le_of_not_ge hu))]
      ring
  have hmassP : (∫ x in PParabolic.euclideanBall R, P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x) =
      ∫ x in PParabolic.euclideanBall R, max (u0 x-c) 0 := by
    calc
      _ = ∫ x in PParabolic.euclideanBall R, H+z (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x-c := integral_congr_ae (hP _)
      _ = ∫ x in PParabolic.euclideanBall R, H+z0 x-c := by rw [hz.1]
      _ = _ := hmass
  have hs := hsmooth (PParabolic.euclideanBall R) 0 b R T U g (H-c)
    (P (PParabolic.FunctionSpaces.Evolution.initialTime hbt)) P hR hT
    (by rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero])
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hU)
    (sub_pos.mpr hcH).le
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      hrawRange.mono (fun _ hy => (abs_of_nonneg hy.1).trans_le hy.2))
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hrawRange.mono (fun _ hy => hy.1))
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      (Lp.memLp (P (PParabolic.FunctionSpaces.Evolution.initialTime hbt))).integrable (by norm_num))
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using htrace)
    (by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hshareP)
  rw [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero, PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero, hmassP] at hs
  have hsmall : PParabolic.euclideanBall (n := n) (theta*R) ⊆ PParabolic.euclideanBall R := by
    intro x hx
    exact lt_trans (show PParabolic.spatialLength x < theta*R from hx)
      (by nlinarith only [htheta1, hR])
  have hlambda : PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda n p.val = (n:ℝ)*(p.val-2)+p.val := by
    unfold PParabolic.Regularity.LocalEnergy.Moser.Singular.lambda
    ring
  rw [hlambda] at hs
  have hgradshare : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b (b+T),
      (fun x => g (x,τ.val)) =ᵐ[μ] ((w τ).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hshare] with τ hτ
    rw [hgrad]
    exact hτ.2
  have hterm : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (theta*R)),
      H+z (PParabolic.FunctionSpaces.Evolution.terminalTime hbt) x ≤
        c+C*(T^(-(n:ℝ)/((n:ℝ)*(p.val-2)+p.val)) *
          (∫ x in PParabolic.euclideanBall R, max (u0 x-c) 0)^(p.val/((n:ℝ)*(p.val-2)+p.val))+
          (T/R^p.val)^(1/(2-p.val))) := by
    filter_upwards [hs, ae_mono (Measure.restrict_mono hsmall le_rfl) (hP (PParabolic.FunctionSpaces.Evolution.terminalTime hbt))] with x hx hy
    linarith only [hx,hy]
  refine ⟨z0,hz0,z,hz,hbnd,hinitial,?_,hmass,hterm,?_⟩
  · exact ⟨P,U,g,hP,hU,hshareP,hrawRange,⟨w,d,hfull,hgradshare,hpde⟩,hmassP,htrace,hs⟩
  · intro V hV hVeq
    apply PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.le_on_open_of_ae (μ := (volume : Measure (PParabolic.Space n)))
      (PParabolic.Analysis.isOpen_euclideanBall _) hV
    filter_upwards [hVeq,hterm] with x hx hy
    exact hx.trans_le hy

end Wiener.Necessity
