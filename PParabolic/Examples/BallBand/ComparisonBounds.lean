/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module


public import PParabolic.Examples.BallBand.SourceSolution
public import PParabolic.Examples.Geometry.ClosedBall
public import PParabolic.Examples.BallBand.MassConstant
public import PParabolic.FunctionSpaces.Sobolev.WeakGradient
public import PParabolic.Equation.Weak.Basic.Definitions
import PParabolic.Equation.Evolution.PositivePartEnergyComparison
import PParabolic.Elliptic.LocalEnergy.Degenerate.BoundaryControl
import PParabolic.Existence.CauchyDirichlet.HomogeneousOrder
import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.UpperComparison
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples
namespace Wiener.Examples.BallBand
end Wiener.Examples.BallBand


/-! Stationary profile preparation for the ball-band comparison.
-/

public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace Wiener.Examples.BallBand

/-- The predicate that the radial profile has local Sobolev regularity and
satisfies the distributional elliptic equation, tested against compactly
supported smooth functions.
-/
@[expose] def _root_.PParabolic.Examples.Internal.Examples.BallBand.IsBallBandRadialWeakSolution {n : ℕ} (p : PParabolic.Exponent)
    (r sigma : ℝ) (y : PParabolic.Space n) (g : ℝ) (V : PParabolic.Space n → ℝ) : Prop :=
  ∃ G : PParabolic.Space n → PParabolic.HilbertVec n,
    (∀ D : Set (PParabolic.Space n), IsOpen D → Bornology.IsBounded D →
      MemLp V p.q (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      MemLp G p.q (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      PParabolic.FunctionSpaces.HasWeakGradientOn D V (fun x i => G x i)) ∧
    ∀ D : Set (PParabolic.Space n), IsOpen D → Bornology.IsBounded D →
      ∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        tsupport φ ⊆ D →
        (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (G x)) (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) =
          g * r ^ (-p.val) * ∫ x in D,
            if PParabolic.spatialLength (x-y) < sigma*r then φ x else 0

/-- Build the stationary full-energy H path for a bounded radial weak profile.
The spatial weak equation remains in its compact smooth test form here.
-/
private theorem ballBand_stationary_full_energy
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (L r s sigma a g : ℝ) (y : PParabolic.Space n)
    (_hL : 4 < L) (_hr : 0 < r) (_hs : 0 < s) (_hsigma : 0 < sigma)
    (ha : 0 < a) (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (hweak : PParabolic.Examples.Internal.Examples.BallBand.IsBallBandRadialWeakSolution p r sigma y g
      (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g))
    (hbound : ∀ x, 0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x ∧
      PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x ≤ 1)
    (T : ℝ) (_hT : -5*s < T) :
    ∃ Z : PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (8*L*r)),
      ∃ P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L*r)) (-5*s) T,
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p
          (PParabolic.Analysis.isOpen_euclideanBall (8*L*r))
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8*L*r)) hp P (fun _ => a • Z)
          (fun _ => 0) ∧
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5*s) T,
          (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L*r))]
            fun x => a * PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
        ((a • Z).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L*r))]
            fun x => a * PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
        (∀ φ : PParabolic.Space n → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          tsupport φ ⊆ PParabolic.euclideanBall (8*L*r) →
          (∫ x in PParabolic.euclideanBall (8*L*r),
            inner ℝ (PParabolic.Equation.pFlux p ((a • Z).val.snd x))
              (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) =
            a ^ (p.val - 1) * g * r ^ (-p.val) *
              ∫ x in PParabolic.euclideanBall (8*L*r),
                if PParabolic.spatialLength (x-y) < sigma*r then φ x else 0) := by
  classical
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) (8*L*r)
  let ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall (8*L*r)
  let hb : Bornology.IsBounded D := PParabolic.Analysis.isBounded_euclideanBall (n := n) (8*L*r)
  obtain ⟨G, hlocal, hEq⟩ := hweak
  have hD : IsOpen D := ho
  have hDb : Bornology.IsBounded D := hb
  obtain ⟨hVmem, hGmem, hVgrad⟩ := hlocal D hD hDb
  let H : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g
      grad := fun x i => G x i
      memLp := hVmem
      gradMemLp := fun i => hGmem.eval_piLp i
      hasWeakGradient := hVgrad }
  let Z : PParabolic.Sobolev p ho :=
    PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev p ho H
  have hV2 : MemLp (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g) 2 (PParabolic.FunctionSpaces.spatialMeasure D) := by
    let instFinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    apply MemLp.of_bound hVmem.aestronglyMeasurable 1
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hbound x).1]
    exact (hbound x).2
  let F : PParabolic.FunctionSpaces.ValueLp D := hV2.toLp (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g)
  have hZF : (Z.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g) :=
    PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_value p ho H
  have hF : (F : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g) := hV2.coeFn_toLp
  have hZ : (a • Z).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (a • F : PParabolic.FunctionSpaces.ValueLp D) := by
    filter_upwards [Lp.coeFn_smul a Z.val.fst, Lp.coeFn_smul a F, hZF, hF]
      with x hx hy hz hw
    change (a • Z.val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x = _
    rw [hx, hy, Pi.smul_apply, Pi.smul_apply, hz, hw]
  let B : ℝ → ℝ := fun _ => 1
  let dB : ℝ → ℝ := fun _ => 0
  let P : PParabolic.FunctionSpaces.Evolution.HPath D (-5*s) T :=
    PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath B continuous_const (a • F)
  let z : PParabolic.FunctionSpaces.Evolution.Time (-5*s) T → PParabolic.Sobolev p ho := fun _ => a • Z
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z (fun _ => 0) := by
    have h := PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath_fullEnergyWitness
      (hn := hn) (ho := ho) (hb := hb) (b := -5*s) (T := T) hp (a • F)
      (a • Z) hZ continuous_const (fun t => hasDerivAt_const t (1 : ℝ)) continuous_const
    simpa only [P, z, B, dB, one_smul, zero_smul, smul_zero] using h
  have hfull' : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P
      (fun _ => a • Z) (fun _ => 0) := by
    simpa only [z] using hfull
  have hP (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5*s) T) :
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => a * PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x := by
    simp only [P, PParabolic.Regularity.Internal.LocalEnergy.Singular.scalarPath, B, one_smul]
    filter_upwards [Lp.coeFn_smul a F, hF] with x hx hf
    change (a • F : PParabolic.FunctionSpaces.ValueLp D) x = _
    rw [hx, Pi.smul_apply, hf, smul_eq_mul]
  have hZstatic : (a • Z).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => a * PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x := by
    filter_upwards [Lp.coeFn_smul a Z.val.fst, hZF] with x hx hZx
    change (a • Z.val.fst : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x = _
    rw [hx, Pi.smul_apply, hZx, smul_eq_mul]
  have hstationary (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hcφ : HasCompactSupport φ) (hsφ : tsupport φ ⊆ D) :
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p ((a • Z).val.snd x))
        (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) =
        a ^ (p.val - 1) * g * r ^ (-p.val) *
          ∫ x in D, if PParabolic.spatialLength (x-y) < sigma*r then φ x else 0 := by
    have hgrad : (Z.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => PParabolic.HilbertVec.ofVec (fun i => G x i) := by
      simpa only [H] using
        PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.w1pSobolev_gradient p ho H
    have hgradA : ((a • Z).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => a • G x := by
      filter_upwards [Lp.coeFn_smul a Z.val.snd, hgrad] with x hx hg
      change (a • Z.val.snd : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) x = _
      rw [hx, Pi.smul_apply, hg]
    calc
      _ = ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (a • G x))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) := by
            apply integral_congr_ae
            filter_upwards [hgradA] with x hx
            rw [hx]
      _ = ∫ x in D, inner ℝ
          (a ^ (p.val - 1) • PParabolic.Equation.pFlux p (G x))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) := by
            apply integral_congr_ae
            filter_upwards with x
            rw [PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.pFlux_smul_nonneg p ha.le]
      _ = ∫ x in D, a ^ (p.val - 1) * inner ℝ (PParabolic.Equation.pFlux p (G x))
            (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) := by
            apply integral_congr_ae
            filter_upwards with x
            simp only [inner_smul_left, conj_trivial]
      _ = a ^ (p.val - 1) *
          ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (G x))
            (PParabolic.FunctionSpaces.smoothSpatialGradient φ x) := by
            rw [integral_const_mul]
      _ = _ := by
        rw [hEq D (PParabolic.Analysis.isOpen_euclideanBall (8*L*r))
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8*L*r)) φ hφ hcφ hsφ]
        ring
  exact ⟨Z, P, hfull', hP, hZstatic, hstationary⟩

private theorem ballBand_stationary_supersolution_inequality
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {b T : ℝ} (_hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ) (q : PParabolic.Space n → ℝ)
    (u v : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (du : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hu : MemLp u p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (hdu : MemLp du p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T))
    (heU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f u du)
    (hfLp : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      MemLp (fun x => f (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hqLp : MemLp q p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hpoint : ∀ (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b T),
      0 ≤ f (x,t) ∧ f (x,t) ≤ q x)
    (hstationary : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∀ φ : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p ((v t).val.snd x))
        (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) = ∫ x in D, q x * φ x) :
    PParabolic.Equation.Internal.Evolution.HasCompactSmoothDifferenceInequality u v du (fun _ => 0) (fun _ => 0) := by
  intro φ hφ hc hs hφpos ψ hψ hψval
  have hψpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (ψ t).scalarLp x := by
    filter_upwards [hψval] with t ht
    exact ht.mono fun x hx => hx.symm ▸ hφpos (x,t.val)
  have htime := (PParabolic.Equation.Internal.Evolution.source_difference_test_pairings_integrable
    hn p ho hb b T u v hu hv du (fun _ => 0) (fun _ => 0) hdu
    (memLp_const (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb))
    (memLp_const (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)) ψ hψ).1
  let instHolder : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hduψ : Integrable (fun t => du t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.apply ℝ ℝ).flip.memLp_of_bilin 1 hdu hψ)
  have hfluxDual : Integrable (fun t =>
      PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
        (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd - PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) (ψ t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    (htime.sub hduψ).congr (ae_of_all _ fun _ => by simp)
  have hsign : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      du t (ψ t) + PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
        (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd - PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) (ψ t) ≤ 0 := by
    filter_upwards [heU,hψval] with t hEq hval
    let φt : PParabolic.Space n → ℝ := fun x => φ (x,t.val)
    have hφt : ContDiff ℝ (⊤ : ℕ∞) φt :=
      hφ.comp (contDiff_id.prodMk contDiff_const)
    have hcφt : HasCompactSupport φt := by
      apply HasCompactSupport.of_support_subset_isCompact (hc.isCompact.image continuous_fst)
      intro x hx
      exact ⟨(x,t.val), subset_tsupport φ hx, rfl⟩
    have hsφt : tsupport φt ⊆ D := by
      have hsub : tsupport φt ⊆
          (fun x : PParabolic.Space n => (x,t.val)) ⁻¹' tsupport φ :=
        closure_minimal (fun _ hx => subset_tsupport φ hx)
          ((isClosed_tsupport φ).preimage (continuous_id.prodMk continuous_const))
      intro x hx
      exact (hs (hsub hx)).1
    have hvalSection : (ψ t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φt := by
      simpa only [φt] using hval
    have htoValue : (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (ψ t)) hp) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] φt :=
      ((ψ t).toValueLp_ae _).trans hvalSection
    have htoValueMem : MemLp (fun x => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (ψ t)) hp x)) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D) :=
      (Lp.memLp (ψ t).scalarLp).ae_eq ((ψ t).toValueLp_ae hp).symm
    have hgrad := PParabolic.Equation.Internal.Evolution.dirichlet_gradient_eq_joint_test
      hφ hc hs t.val (ψ t) hvalSection
    have hsource := hEq (ψ t)
    have hbarrier := hstationary t φt hφt hcφt hsφt
    have hsourceFlux : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x))
        ((ψ t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φt x) := by
      apply integral_congr_ae
      filter_upwards [hgrad] with x hx
      rw [hx, PParabolic.Equation.Internal.Evolution.smooth_joint_section_gradient hφ t.val x]
    have hbarrierFlux : (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((v t).val.snd x))
        ((ψ t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p ((v t).val.snd x))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φt x) := by
      apply integral_congr_ae
      filter_upwards [hgrad] with x hx
      rw [hx, PParabolic.Equation.Internal.Evolution.smooth_joint_section_gradient hφ t.val x]
    have hload : (∫ x, f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (ψ t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤
        ∫ x, q x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (ψ t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_mono_ae ((hfLp t).integrable_mul htoValueMem)
        (hqLp.integrable_mul htoValueMem)
      filter_upwards [ae_of_all _ (fun x => hpoint x t), htoValue] with x hx hvalue
      change f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (ψ t)) hp x) ≤ q x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (ψ t)) hp x)
      rw [hvalue]
      exact mul_le_mul_of_nonneg_right hx.2 (hφpos (x,t.val))
    have hbarrierValue : (∫ x, q x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (ψ t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        ∫ x in D, q x * φt x := by
      apply integral_congr_ae
      filter_upwards [htoValue] with x hx
      rw [hx]
    have hfluxV : (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p ((v t).val.snd x))
        (PParabolic.FunctionSpaces.smoothSpatialGradient φt x)) =
        ∫ x, q x * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (ψ t)) hp x) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
      hbarrier.trans hbarrierValue.symm
    have hfluxU : PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
        (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd - PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) (ψ t) =
        (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φt x)) -
        ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p ((v t).val.snd x))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φt x) := by
      calc
        _ = ∫ x, inner ℝ
              (PParabolic.Equation.pFlux p ((u t).val.snd x)-PParabolic.Equation.pFlux p ((v t).val.snd x))
              ((ψ t).gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
              PParabolic.Equation.Internal.Evolution.flux_difference_apply_gradient (u t) (v t) (ψ t)
        _ = (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x)) ((ψ t).gradientLp x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D) -
            ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((v t).val.snd x)) ((ψ t).gradientLp x)
              ∂PParabolic.FunctionSpaces.spatialMeasure D := by
              calc
                _ = ∫ x, (inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x)) ((ψ t).gradientLp x) -
                      inner ℝ (PParabolic.Equation.pFlux p ((v t).val.snd x)) ((ψ t).gradientLp x))
                    ∂PParabolic.FunctionSpaces.spatialMeasure D := by
                      apply integral_congr_ae
                      exact ae_of_all _ fun x => inner_sub_left _ _ _
                _ = _ := integral_sub
                  (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (u t).val.snd) (Lp.memLp (ψ t).gradientLp))
                  (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (v t).val.snd) (Lp.memLp (ψ t).gradientLp))
        _ = _ := by rw [hsourceFlux,hbarrierFlux]
    change du t (ψ t) + _ ≤ 0
    rw [hfluxU]
    rw [← hsourceFlux, hfluxV]
    linarith only [hsource, hload, hfluxV]
  have hle : (∫ t, du t (ψ t) + PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd-PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) (ψ t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ≤ 0 := integral_nonpos_of_ae hsign
  rw [integral_add hduψ hfluxDual] at hle
  have hfe : (∫ t, PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
      (PParabolic.Equation.Internal.pFluxLp p (u t).val.snd-PParabolic.Equation.Internal.pFluxLp p (v t).val.snd) (ψ t)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) =
      ∫ t, ∫ x, inner ℝ (PParabolic.Equation.pFlux p ((u t).val.snd x)-PParabolic.Equation.pFlux p ((v t).val.snd x))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ (x,t.val))
        ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T := by
    apply integral_congr_ae
    filter_upwards [hψval] with t ht
    exact PParabolic.Equation.Internal.Evolution.flux_difference_apply_joint_test (u t) (v t)
      hφ hc hs t.val (ψ t) ht
  rw [hfe] at hle
  simpa only [zero_apply,integral_zero,sub_zero] using hle

private theorem ballBand_comparison_horizon
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hlip : PParabolic.Analysis.HasLipschitzBoundary D) {b T : ℝ} (hbt : b < T)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val) (a : ℝ) (ha : 0 < a)
    (V : PParabolic.Space n → ℝ) (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (q : PParabolic.Space n → ℝ) (qLp : MemLp q p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (fLp : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      MemLp (fun x => f (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D))
    (fpoint : ∀ (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b T),
      0 ≤ f (x,t) ∧ f (x,t) ≤ q x)
    (uPath : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hW : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionWitness hn p ho hb hp
      (fun x t _ => f (x,t)) uPath z d)
    (hinit : uPath (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = 0)
    (Z : PParabolic.Sobolev p ho) (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hfullV : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P
      (fun _ => a • Z) (fun _ => 0))
    (hpathV : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => a * V x)
    (hVbound : ∀ x, 0 ≤ V x ∧ V x ≤ 1)
    (hstationary : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T, ∀ φ : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (((fun _ => a • Z) t).val.snd x))
        (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) = ∫ x in D, q x * φ x) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
        0 ≤ uPath t x ∧ uPath t x ≤ a * V x ∧ a * V x ≤ a := by
  let uProf : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho :=
    fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)
  let vProf : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun _ => a • Z
  let zeroPath : PParabolic.FunctionSpaces.Evolution.HPath D b T := 0
  let zeroProf : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho := fun _ => 0
  let zeroDual : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb := fun _ => 0
  let J : PParabolic.FunctionSpaces.Internal.Evolution.SourceValueInclusion hn p ho hb :=
    ⟨PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap hp,
      fun w => PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp w⟩
  have hfullU : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp uPath uProf d :=
    hW.toFullEnergyWitness hp
  have hforcedU : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f uProf d := by
    filter_upwards [hW.2.2.2.2] with t ht
    intro w
    simpa only [uProf, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using ht w
  have hduMem : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    simpa only [PParabolic.Exponent.dual_q] using hW.2.1
  have hweakU : PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J uPath d := by
    simpa [PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative, J]
      using hW.2.2.2.1
  have hweakV : PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J P zeroDual := by
    simpa [PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative,
      J, zeroDual] using hfullV.2.2.2
  have hzeroFull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp zeroPath zeroProf zeroDual := by
    refine ⟨memLp_const (0 : PParabolic.Sobolev p ho), memLp_const (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb),
      ?_, ?_⟩
    · filter_upwards [] with t
      filter_upwards [] with x
      simp [zeroPath, zeroProf, PParabolic.FunctionSpaces.Evolution.HPath.interior]
    · intro w φ hφ hc hs
      simp [zeroPath, zeroDual, PParabolic.FunctionSpaces.Evolution.HPath.interior]
  have hweakZero : PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative J zeroPath zeroDual := by
    simpa [PParabolic.FunctionSpaces.Internal.Evolution.HasSourceTimeDerivative, PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative,
      J, zeroPath, zeroDual] using hzeroFull.2.2.2
  have huMem : MemLp uProf p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hfullU.1
  have hvMem : MemLp vProf p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hfullV.1
  have hzMem : MemLp z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := hW.1
  have hzeroMem : MemLp zeroProf p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := memLp_const 0
  have hzeroDualMem : MemLp zeroDual p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := memLp_const 0
  have hzeroFMem : MemLp zeroDual p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := memLp_const 0
  have hUrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (uProf t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior uPath t : PParabolic.Space n → ℝ) := hfullU.2.2.1
  have hVrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (vProf t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior P t : PParabolic.Space n → ℝ) := hfullV.2.2.1
  have hzeroRep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (zeroProf t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior zeroPath t : PParabolic.Space n → ℝ) := by
    filter_upwards [] with t
    filter_upwards [] with x
    simp [zeroProf, zeroPath, PParabolic.FunctionSpaces.Evolution.HPath.interior]
  have hFnonpos : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ w.scalarLp x) → zeroDual t w ≤ 0 := by
    filter_upwards [] with t
    intro w _
    simp [zeroDual]
  have hVprofileNonneg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ (vProf t).val.fst x := by
    filter_upwards [hVrep] with t hrep
    filter_upwards [hrep, hpathV (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hpV
    have hpV' : (PParabolic.FunctionSpaces.Evolution.HPath.interior P t) x = a * V x := by
      simpa [PParabolic.FunctionSpaces.Evolution.HPath.interior] using hpV
    rw [hx, hpV']
    exact mul_nonneg ha.le (hVbound x).1
  let wUpper : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (vProf t) (-z t)
  have hwUpper : MemLp wUpper p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.Existence.Internal.Replacement.Order.memLp_lowerTest hvMem hzMem.neg
  have hclassUpper : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (wUpper t) =
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (uProf t - vProf t) := by
    filter_upwards [hVprofileNonneg] with t ht
    have hdiff : PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (-z t) =
        (vProf t - uProf t) - vProf t := by
      change -uProf t = (vProf t - uProf t) - vProf t
      abel
    have h := PParabolic.Existence.Internal.Replacement.Order.lowerTest_toSobolev_of_nonneg
      (vProf t) (vProf t - uProf t) (-z t) ht hdiff
    simpa only [neg_sub] using h
  have hvalueUpper : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (wUpper t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => max ((uProf t).val.fst x - (vProf t).val.fst x) 0 := by
    filter_upwards [hclassUpper] with t ht
    have hs : (wUpper t).scalarLp =
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (uProf t - vProf t)).val.fst :=
      congrArg (fun c : PParabolic.Sobolev p ho => c.val.fst) ht
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae
      (uProf t - vProf t), Lp.coeFn_sub (uProf t).val.fst (vProf t).val.fst]
      with x hpos hsub
    have hfstSub : (uProf t - vProf t).val.fst =
        (uProf t).val.fst - (vProf t).val.fst := by
      change WithLp.fst ((uProf t).val - (vProf t).val) = _
      rfl
    have hscalar : (wUpper t).scalarLp x =
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (uProf t - vProf t)).val.fst x :=
      congrArg (fun f : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) => f x) hs
    rw [hscalar, hpos, hfstSub, hsub, Pi.sub_apply]
  have hineqUpper := ballBand_stationary_supersolution_inequality
    hn p ho hb hbt hp f q uProf vProf d huMem hvMem hduMem hforcedU fLp qLp fpoint hstationary
  have hinitUpper : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      uPath (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x := by
    rw [hinit]
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D),
      hpathV (PParabolic.FunctionSpaces.Evolution.initialTime hbt)] with x hx hbar
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ P (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x
    rw [hx, hbar]
    exact mul_nonneg ha.le (hVbound x).1
  have hupper := PParabolic.Equation.Internal.Evolution.external_positive_part_order
    hlip hbt J uPath P uProf vProf d zeroDual zeroDual wUpper
    huMem hvMem hduMem hzeroDualMem hzeroFMem hwUpper hUrep hVrep
    hweakU hweakV hvalueUpper hineqUpper hFnonpos hinitUpper
  let wLower : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb :=
    fun t => PParabolic.Existence.Internal.Replacement.Order.lowerTest (zeroProf t) (z t)
  have hwLower : MemLp wLower p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    PParabolic.Existence.Internal.Replacement.Order.memLp_lowerTest hzeroMem hzMem
  have hpositiveZero : PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
      (0 : PParabolic.Sobolev p ho) = 0 :=
    PParabolic.Existence.Internal.Replacement.Order.positivePartClass_eq_of_nonneg 0 (by
      filter_upwards [Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
      have hfstZero : (0 : PParabolic.Sobolev p ho).val.fst =
          (0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) := rfl
      rw [hfstZero, hx]
      exact le_rfl)
  have hclassLower : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (wLower t) =
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (-uProf t) := by
    intro t
    rw [PParabolic.Existence.Internal.Replacement.Order.lowerTest_toSobolev]
    change PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass
      (PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (-z t) -
        PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass 0) = _
    rw [hpositiveZero]
    simp only [sub_zero, map_neg, uProf]
  have hvalueLower : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (wLower t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        fun x => max ((zeroProf t).val.fst x - (uProf t).val.fst x) 0 := by
    filter_upwards [] with t
    have hs : (wLower t).scalarLp =
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (-uProf t)).val.fst :=
      congrArg (fun c : PParabolic.Sobolev p ho => c.val.fst) (hclassLower t)
    filter_upwards [PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass_value_ae (-uProf t),
      Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D), Lp.coeFn_neg (uProf t).val.fst]
      with x hpos hzero hneg
    have hfstNeg : (-uProf t).val.fst = -(uProf t).val.fst := by
      change WithLp.fst (-(uProf t).val) = _
      rfl
    have hscalar : (wLower t).scalarLp x =
        (PParabolic.FunctionSpaces.Internal.Replacement.Order.positivePartClass (-uProf t)).val.fst x :=
      congrArg (fun f : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) => f x) hs
    have hzeroFst : (zeroProf t).val.fst =
        (0 : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)) := rfl
    rw [hscalar, hpos, hfstNeg, hneg, hzeroFst, hzero]
    simp only [Pi.zero_apply, zero_sub, Pi.neg_apply]
  have hsignLower : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ w : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        (∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ w.scalarLp x) →
        (zeroDual t - d t) w + PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
          (PParabolic.Equation.Internal.pFluxLp p (zeroProf t).val.snd - PParabolic.Equation.Internal.pFluxLp p (uProf t).val.snd) w ≤ 0 := by
    filter_upwards [hW.2.2.2.2] with t hEq
    intro w hw
    let instHolder : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
    have hfmem : MemLp (fun x => f (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) := fLp t
    have hwp : MemLp (fun x => ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp)) x) p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
      (Lp.memLp w.scalarLp).ae_eq (w.toValueLp_ae hp).symm
    have hwpPos : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp)) x := by
      filter_upwards [hw, w.toValueLp_ae hp] with x hx hv
      exact hv.symm ▸ hx
    have hload : 0 ≤ ∫ x, f (x,t) * ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := w) hp)) x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      apply integral_nonneg_of_ae
      filter_upwards [ae_of_all _ (fun x => fpoint x t), hwpPos] with x hx hwx
      exact mul_nonneg hx.1 hwx
    have hflux : PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual
        (PParabolic.Equation.Internal.pFluxLp p (zeroProf t).val.snd - PParabolic.Equation.Internal.pFluxLp p (uProf t).val.snd) w =
        -(∫ x, inner ℝ (PParabolic.Equation.pFlux p ((uProf t).val.snd x)) (w.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      rw [PParabolic.FunctionSpaces.DirichletSpace.fluxDensityToDual_apply, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (PParabolic.Equation.Internal.pFluxLp p (zeroProf t).val.snd)
          (PParabolic.Equation.Internal.pFluxLp p (uProf t).val.snd),
        PParabolic.Equation.Internal.coeFn_pFluxLp p (zeroProf t).val.snd,
        PParabolic.Equation.Internal.coeFn_pFluxLp p (uProf t).val.snd,
        Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hsub hz hu hzero
      rw [hsub, Pi.sub_apply, hz, hu]
      have hzeroSnd : (zeroProf t).val.snd =
          (0 : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) := rfl
      rw [hzeroSnd, hzero, Pi.zero_apply, PParabolic.Equation.Internal.pFlux_zero, zero_sub, inner_neg_left]
    have hsource : d t w +
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p ((uProf t).val.snd x)) (w.gradientLp x)
          ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          ∫ x, f (x,t) * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp w) x ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      simpa only [uProf, PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap_snd] using hEq w
    have hzero : (zeroDual t - d t) w = -d t w := by simp [zeroDual]
    rw [hzero, hflux]
    linarith only [hsource, hload]
  have hineqLower := PParabolic.Elliptic.Internal.LocalEnergy.Degenerate.compactSmoothDifferenceInequality_of_dual_sign
    zeroProf uProf zeroDual d hzeroMem huMem hzeroDualMem hduMem hsignLower
  have hinitLower : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
      zeroPath (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x ≤ uPath (PParabolic.FunctionSpaces.Evolution.initialTime hbt) x := by
    rw [hinit]
    filter_upwards [Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    change (0 : PParabolic.FunctionSpaces.ValueLp D) x ≤ (0 : PParabolic.FunctionSpaces.ValueLp D) x
    rw [hx]
  have hlower := PParabolic.Equation.Internal.Evolution.external_positive_part_order
    hlip hbt J zeroPath uPath zeroProf uProf zeroDual d zeroDual wLower
    hzeroMem huMem hzeroDualMem hduMem hzeroFMem hwLower hzeroRep hUrep
    hweakZero hweakU hvalueLower hineqLower hFnonpos hinitLower
  intro t
  filter_upwards [(hlower t).2, (hupper t).2,
    Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D),
    hpathV t, ae_of_all _ hVbound] with x hlow hup hzero hVpath hV
  have hzeroValue : (zeroPath t : PParabolic.FunctionSpaces.ValueLp D) x = 0 := by
    simpa [zeroPath] using hzero
  have hlow' : 0 ≤ (uPath t : PParabolic.FunctionSpaces.ValueLp D) x := by
    simpa only [hzeroValue] using hlow
  have hup' : (uPath t : PParabolic.FunctionSpaces.ValueLp D) x ≤ a * V x := by
    have hbar : (P t : PParabolic.FunctionSpaces.ValueLp D) x = a * V x := hVpath
    simpa only [hbar] using hup
  have haV : a * V x ≤ a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hV.2 ha.le
  exact ⟨hlow', hup', haV⟩

/-- Assuming the radial integrability, nonnegativity, monotonicity, and weak
solution properties `staged_radial_profile`, and the zero-data solution
`hsol`, comparison holds for the source solution and any larger-ball solution
used to test capacity. The source strength is the same as in the mass constant
and is independent of the containing ball. The corresponding theorem in
`BallBand.Final` supplies this profile using `ball_band_radial_profile` from
`BallBand.RadialWeak`.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.BallBand.ball_band_comparison_bounds
    (staged_radial_profile :
      ∀ {n : ℕ}, 2 ≤ n → (p : PParabolic.Exponent) → 1 < p.val → p.val < n →
      (r sigma g : ℝ) → 0 < r → 0 < sigma → sigma < 1 → 0 < g →
      (y : PParabolic.Space n) →
      (∀ x : PParabolic.Space n, IntegrableOn (PParabolic.Examples.Internal.Examples.ballBandKernel n p.val (sigma*r))
        (Set.Ioi (PParabolic.spatialLength (x-y)))) ∧
      (∀ x, 0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      (∀ x x', PParabolic.spatialLength (x-y) ≤ PParabolic.spatialLength (x'-y) →
        PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x' ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x) ∧
      PParabolic.Examples.Internal.Examples.BallBand.IsBallBandRadialWeakSolution p r sigma y g (PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g))
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val)
    (hpUpper : p.val < n) (hneq2 : p.val ≠ 2)
    (sigma : ℝ) (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (L r s a : ℝ) (y : PParabolic.Space n) (t₀ t₁ : ℝ)
    (hL : 4 < L) (hr : 0 < r) (hs : 0 < s) (ha : 0 < a)
    (ht₀t₁ : t₀ < t₁) (hJ : Set.Icc t₀ t₁ ⊆ Set.Ioo (-5*s) s)
    (hball : closure (PParabolic.Examples.euclideanBallAt y (sigma*r)) ⊆
      PParabolic.euclideanBall (n := n) (8*L*r))
    (T : ℝ) (hT : -5*s < T)
    (u : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (n := n) (8*L*r)) (-5*s) T)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L*r))
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8*L*r))
      (lt_trans (div_lt_div_of_pos_left (by positivity)
        (by positivity : (0 : ℝ) < (n : ℝ)+1) (by linarith)) hpc) hT 0
      (fun x t _ => PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a
        (PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1)
        r sigma y (Set.Icc t₀ t₁) (x,t.val)) u) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5*s) T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (8*L*r)),
        0 ≤ u t x ∧
        u t x ≤ a * PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y
          (PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1) x ∧
        a * PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y
          (PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1) x ≤ a := by
  have hnReal : 0 < (n : ℝ) := by positivity
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden1 : 0 < (n : ℝ) + 1 := by linarith
  have hden2 : 0 < (n : ℝ) + 2 := by linarith
  have hfrac : 2 * (n : ℝ) / ((n : ℝ) + 2) <
      2 * (n : ℝ) / ((n : ℝ) + 1) :=
    div_lt_div_of_pos_left (by positivity) hden1 (by linarith)
  have hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val := hfrac.trans hpc
  let g := PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1
  have hg : 0 < g := (PParabolic.Examples.Internal.Examples.g_ball_band_mass_constant p.val sigma hn p.one_lt hpUpper hsigma hsigma1).1
  have hVbound : ∀ x, 0 ≤ PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x ∧
      PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g x ≤ 1 :=
    (Classical.choose_spec (PParabolic.Examples.Internal.Examples.g_ball_band_choice_of_g hn p.one_lt hpUpper hsigma hsigma1)).2 r hr y
  have hprofile := staged_radial_profile hn p p.one_lt hpUpper r sigma g
    hr hsigma hsigma1 hg y
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall (n := n) (8*L*r)
  let b : ℝ := -5*s
  let V : PParabolic.Space n → ℝ := PParabolic.Examples.Internal.Examples.ballBandProfile n p.val r sigma y g
  have hrad : 0 < 8*L*r := by positivity
  have ho : IsOpen D := by
    simpa only [D] using PParabolic.Analysis.isOpen_euclideanBall (8*L*r)
  have hb : Bornology.IsBounded D := by
    simpa only [D] using PParabolic.Analysis.isBounded_euclideanBall (n := n) (8*L*r)
  have hlip : PParabolic.Analysis.HasLipschitzBoundary D := by
    simpa only [D] using
      PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hrad
  have hballSource : {x : PParabolic.Space n | PParabolic.spatialLength (x-y) ≤ sigma*r} ⊆
      PParabolic.euclideanBall (n := n) (8*L*r) := by
    rw [← PParabolic.Examples.closure_euclideanBallAt_eq y (mul_pos hsigma hr)]
    exact hball
  have hsource := PParabolic.Examples.Internal.Examples.BallBand.exists_ball_band_source_solution hn p hp hpUpper hneq2
    L r s sigma a g y t₀ t₁ hL hr hs hsigma hsigma1 ha hg ht₀t₁ hJ hballSource
  dsimp only [D, b] at hsource
  rcases hsource with ⟨_uSource, _hreaction, _hsolSource, _hdataSource, _hunique, _hcoherent,
    _hballOutput, _hinterval, hsourceBound, _houter, _hglobal⟩
  let M : ℝ := a ^ (p.val - 1) * g * r ^ (-p.val)
  let q : PParabolic.Space n → ℝ := fun x =>
    if PParabolic.spatialLength (x-y) < sigma*r then M else 0
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hballSet : MeasurableSet {x : PParabolic.Space n | PParabolic.spatialLength (x-y) < sigma*r} := by
    have hshift : Continuous (fun x : PParabolic.Space n => PParabolic.HilbertVec.ofVecL n (x-y)) :=
      (PParabolic.HilbertVec.ofVecL n).continuous.comp (continuous_sub_right y)
    have hdist : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength (x-y)) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using hshift.norm
    exact (isOpen_Iio.preimage hdist).measurableSet
  have hqMeas : Measurable q := by
    exact Measurable.ite hballSet measurable_const measurable_const
  have hqBound : ∀ x, ‖q x‖ ≤ M := by
    intro x
    by_cases hx : PParabolic.spatialLength (x-y) < sigma*r
    · simp [q, hx, Real.norm_eq_abs, abs_of_nonneg hM.le]
    · simp [q, hx]
      exact hM.le
  let instFinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hqLp : MemLp q p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    MemLp.of_bound hqMeas.aestronglyMeasurable M (ae_of_all _ hqBound)
  have hsourceMeas : Measurable
      (PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a g r sigma y (Set.Icc t₀ t₁)) := hsourceBound.1
  let f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ := fun z =>
    PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a g r sigma y (Set.Icc t₀ t₁) (z.1,z.2.val)
  have hfLp : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b T,
      MemLp (fun x => f (x,t)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
    intro t
    have hsectionMeas : Measurable (fun x : PParabolic.Space n =>
        PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a g r sigma y (Set.Icc t₀ t₁) (x,t.val)) :=
      hsourceMeas.comp (measurable_id.prodMk
        (measurable_const : Measurable fun _ : PParabolic.Space n => (t.val : ℝ)))
    have hsection : MemLp (fun x : PParabolic.Space n =>
        PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a g r sigma y (Set.Icc t₀ t₁) (x,t.val))
        p.dual.q (PParabolic.FunctionSpaces.spatialMeasure D) := by
      apply MemLp.of_bound hsectionMeas.aestronglyMeasurable M
      filter_upwards [] with x
      have hval := hsourceBound.2 (x,t.val)
      rw [Real.norm_eq_abs, abs_of_nonneg hval.1]
      simpa only [M] using hval.2
    simpa only [f] using hsection
  have hpoint : ∀ (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b T),
      0 ≤ f (x,t) ∧ f (x,t) ≤ q x := by
    intro x t
    by_cases hx : PParabolic.spatialLength (x-y) < sigma*r
    · have hval := hsourceBound.2 (x,t.val)
      constructor
      · simpa only [f] using hval.1
      · simpa [q, hx, M] using hval.2
    · simp [f, q, PParabolic.Examples.Internal.Examples.BallBand.ballBandSource, M, hx]
  have hbarrier := Wiener.Examples.BallBand.ballBand_stationary_full_energy hn p L r s sigma a g y
    hL hr hs hsigma ha hp hprofile.2.2.2 hVbound T hT
  rcases hbarrier with ⟨Z, P, hfullV, hpathV, _hZvalue, hstationaryRaw⟩
  have hstationary : ∀ t' : PParabolic.FunctionSpaces.Evolution.Time b T, ∀ φ : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p ((a • Z).val.snd x))
        (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) = ∫ x in D, q x * φ x := by
    intro t φ hφ hc hsupp
    calc
      _ = M * ∫ x in D,
          if PParabolic.spatialLength (x-y) < sigma*r then φ x else 0 :=
        hstationaryRaw φ hφ hc hsupp
      _ = ∫ x in D, M *
          (if PParabolic.spatialLength (x-y) < sigma*r then φ x else 0) := by
        rw [← integral_const_mul]
      _ = ∫ x in D, q x * φ x := by
        apply integral_congr_ae
        filter_upwards with x
        by_cases hx : PParabolic.spatialLength (x-y) < sigma*r
        · simp [q, hx]
        · simp [q, hx]
  obtain ⟨z, d, hW⟩ := hsol.2
  have hinit : u (PParabolic.FunctionSpaces.Evolution.initialTime hT) = 0 := hsol.1
  have hcomp := Wiener.Examples.BallBand.ballBand_comparison_horizon hn p ho hb hlip hT hp a ha V f q hqLp
    hfLp hpoint u z d hW hinit Z P hfullV
    (by
      intro t'
      simpa only [b] using hpathV t')
    hVbound hstationary
  exact hcomp


end Wiener.Examples.BallBand
