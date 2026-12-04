/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.BallBand.ComparisonBounds
public import PParabolic.Examples.BallBand.GlobalZeroTrace
public import PParabolic.Examples.Geometry.ClosedBall
public import PParabolic.Capacity.Infrastructure.Necessity.RestrictedDensityHeightCapacity
import PParabolic.Regularity.Entropy.Estimate.LocalGeometry
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples
namespace Wiener.Examples.BallBand
end Wiener.Examples.BallBand

public section
noncomputable section
open MeasureTheory Set Filter Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped ENNReal Topology
namespace Wiener.Examples.BallBand

/-- The literal compact ball-band and its reference cylinder.
-/
@[expose] def _root_.PParabolic.Examples.Internal.Examples.BallBand.ballBandCapacityData {n : ℕ} (L r s sigma a : ℝ) (y : PParabolic.Space n)
    (t₀ t₁ : ℝ) (hL : 4 < L) (hr : 0 < r) (hs : 0 < s) (ha : 0 < a)
    (hball : closure (PParabolic.Examples.euclideanBallAt y (sigma*r)) ⊆ PParabolic.euclideanBall (n := n) r)
    (hJ : Icc t₀ t₁ ⊆ Ioo (-5*s) s) : PParabolic.CapacityDatum n :=
  { radius := 8*L*r
    bottom := -5*s
    top := s
    height := a
    compactSet := closure (PParabolic.Examples.euclideanBallAt y (sigma*r)) ×ˢ Icc t₀ t₁
    radius_pos := by
      have hLp : 0 < L := by linarith
      exact mul_pos (mul_pos (by norm_num) hLp) hr
    bottom_lt_top := by linarith
    height_pos := ha
    isCompact := by
      have hbounded : Bornology.IsBounded (closure (PParabolic.Examples.euclideanBallAt y (sigma*r))) :=
        (PParabolic.Analysis.isBounded_euclideanBall (n := n) r).subset hball
      exact (Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,hbounded⟩).prod isCompact_Icc
    subset := by
      rintro z ⟨hx,ht⟩
      have hxr : PParabolic.spatialLength z.1 < r := hball hx
      have hrR : r < 8*L*r := by nlinarith [hr]
      exact ⟨hxr.trans hrR,(hJ ht).1,(hJ ht).2⟩ }

/-- Assuming the radial integrability, nonnegativity, monotonicity, and weak
solution properties `staged_radial_profile`, the ball-band source has a global
zero-trace Bochner profile and vanishes before its first source time. The
corresponding theorem in `BallBand.Final` supplies this profile using
`ball_band_radial_profile` from `BallBand.RadialWeak`.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.BallBand.ball_band_admissible_source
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
    (hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (sigma : ℝ) (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (L r s a : ℝ) (y : PParabolic.Space n) (t₀ t₁ : ℝ)
    (hL : 4 < L) (hr : 0 < r) (hs : 0 < s) (ha : 0 < a)
    (ht₀t₁ : t₀ < t₁) (hJ : Icc t₀ t₁ ⊆ Ioo (-5*s) s)
    (hball : closure (PParabolic.Examples.euclideanBallAt y (sigma*r)) ⊆ PParabolic.euclideanBall (n := n) r) :
    let g := PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1
    let f := PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a g r sigma y (Icc t₀ t₁)
    let d := PParabolic.Examples.Internal.Examples.BallBand.ballBandCapacityData L r s sigma a y t₀ t₁ hL hr hs ha hball hJ
    let Ω := PParabolic.Capacity.continuation d
    let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
      (volume.withDensity (fun z => ENNReal.ofReal (f z)))
    IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
    ν.support ⊆ {z : Ω | z.val ∈ d.compactSet} ∧
    ∃ w : PParabolic.Space n × ℝ → ℝ, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
    ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall (8*L*r)),
      MemLp z p.q (volume.restrict (Ioi (-5*s))) ∧
      (∀ᵐ t ∂volume.restrict (Ioi (-5*s)),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L*r))] fun x => w (x,t)) ∧
      (∃ v : ∀ S : ℝ, s < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L*r)) (-5*s) S,
        (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L*r))
          (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8*L*r))
          (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
          (by linarith) 0 (fun x t _ => f (x,t.val)) (v S hS)) ∧
        (∀ S hS, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5*s) S,
          (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L*r))] (v S hS).interior t)) ∧
      Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L*r))))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter (-5*s) s) (𝓝 0) ∧
      (w =ᵐ[volume.restrict (PParabolic.euclideanBall (8*L*r) ×ˢ Ioo (-5*s) t₀)] fun _ => 0) ∧
      (∀ z : Ω, 0 ≤ w z.val ∧ w z.val ≤ a) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω w ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω w H ∧
      (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
        Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val) (volume.restrict Ω) ∧
        Integrable (fun z : Ω => φ.val z.val) ν ∧
        (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val z) = ∫ z : Ω, φ.val z.val ∂ν) ∧
      ν (Subtype.val ⁻¹' d.compactSet) = ENNReal.ofReal (∫ z in d.compactSet, f z ∂volume) ∧
      ν (Subtype.val ⁻¹' d.compactSet) ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding d ∧
      (∫ z in d.compactSet, f z ∂volume) ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding d).toReal := by
  classical
  let g := PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1
  let f := PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a g r sigma y (Icc t₀ t₁)
  let M := a ^ (p.val-1) * g * r ^ (-p.val)
  let dcap := PParabolic.Examples.Internal.Examples.BallBand.ballBandCapacityData L r s sigma a y t₀ t₁ hL hr hs ha hball hJ
  have hg : 0 < g := (PParabolic.Examples.Internal.Examples.g_ball_band_mass_constant p.val sigma hn p.one_lt hpUpper hsigma hsigma1).1
  have hp := PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding
  change 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val at hp
  have hclosed := PParabolic.Examples.closure_euclideanBallAt_eq y (mul_pos hsigma hr)
  have hballD : {x : PParabolic.Space n | PParabolic.spatialLength (x-y) ≤ sigma*r} ⊆
      PParabolic.euclideanBall (n := n) (8*L*r) := by
    intro x hx
    have hxsmall : PParabolic.spatialLength x < r := hball (by rw [hclosed]; exact hx)
    change PParabolic.spatialLength x < 8*L*r
    exact hxsmall.trans (by nlinarith [hr])
  obtain ⟨u0,_hreact,hsol0,_hdata,huniq0,hcoherent0,_hball,_hinterval,hfdata,houter,_hglobal⟩ :=
    PParabolic.Examples.Internal.Examples.BallBand.exists_ball_band_source_solution hn p hp hpUpper hneq2 L r s sigma a g y t₀ t₁
      hL hr hs hsigma hsigma1 ha hg ht₀t₁ hJ hballD
  obtain ⟨P,hPsol,z,d,hW,hPfull,he⟩ := houter
  have hLouter : 4 < 2*L := by linarith
  have hsouter : 0 < 6*s/5 := by positivity
  have hJouter : Icc t₀ t₁ ⊆ Ioo (-5*(6*s/5)) (6*s/5) := by
    intro t ht
    obtain ⟨hlo,hhi⟩ := hJ ht
    constructor <;> linarith
  have hRouter : closure (PParabolic.euclideanBall (n := n) (8*L*r)) ⊆
      PParabolic.euclideanBall (8*(2*L)*r) :=
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.closure_euclideanBall_subset (by
      have hR : 0 < 8*L*r := mul_pos (mul_pos (by norm_num) (by linarith)) hr
      nlinarith [hR])
  have hballOuter : {x : PParabolic.Space n | PParabolic.spatialLength (x-y) ≤ sigma*r} ⊆
      PParabolic.euclideanBall (n := n) (8*(2*L)*r) := hballD.trans (subset_closure.trans hRouter)
  have hbound : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (-5*(6*s/5)) (2*s),
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) (8*(2*L)*r)),
        0 ≤ P.interior t x ∧ P.interior t x ≤ a := by
    filter_upwards with t
    have hb := PParabolic.Examples.Internal.Examples.BallBand.ball_band_comparison_bounds staged_radial_profile hn p hpc hpUpper hneq2
      sigma hsigma hsigma1 (2*L) r (6*s/5) a y t₀ t₁ hLouter hr hsouter ha
      ht₀t₁ hJouter (by rw [PParabolic.Examples.closure_euclideanBallAt_eq y (mul_pos hsigma hr)]; exact hballOuter) (2*s) (by nlinarith [hs]) P hPsol (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)
    filter_upwards [hb] with x hx
    exact ⟨hx.1,hx.2.1.trans hx.2.2⟩
  have hfm : AEStronglyMeasurable f
      ((volume.prod volume).restrict (PParabolic.euclideanBall (n := n) (8*(2*L)*r) ×ˢ Ioo (-5*(6*s/5)) (2*s))) :=
    hfdata.1.aestronglyMeasurable
  have hf : ∀ᵐ z ∂(volume.prod volume),
      z ∈ PParabolic.euclideanBall (n := n) (8*(2*L)*r) ×ˢ Ioo (-5*(6*s/5)) (2*s) →
      0 ≤ f z ∧ f z ≤ M := by
    filter_upwards with z _hz
    exact hfdata.2 z
  have hres := PParabolic.Capacity.Internal.Necessity.restricted_density_ae_height_capacity_use_source hn p hpStanding
    (8*(2*L)*r) (8*L*r) (-5*(6*s/5)) (-5*s) s (2*s) M a
    dcap.radius_pos hRouter (by nlinarith [hs]) dcap.bottom_lt_top (by linarith)
    (by dsimp [M]; positivity) ha dcap.compactSet dcap.isCompact dcap.subset f hfm hf
    P (fun t => PParabolic.FunctionSpaces.DirichletSpace.toSobolevContinuousLinearMap (z t)) d hPfull he hbound
  have hrestr : PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity dcap.compactSet f = f := by
    funext z
    change dcap.compactSet.indicator f z = f z
    by_cases hz : z ∈ dcap.compactSet
    · simp only [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      have hnot : ¬ (PParabolic.spatialLength (z.1-y) < sigma*r ∧ z.2 ∈ Icc t₀ t₁) := by
        intro h
        exact hz ⟨subset_closure h.1,h.2⟩
      simp only [f,PParabolic.Examples.Internal.Examples.BallBand.ballBandSource,if_neg hnot]
  dsimp only at hres
  rw [hrestr] at hres
  obtain ⟨hνloc,hνreg,hνsupp,⟨w,Hc,vS,hsolS,hsections,hboundW,hlocal,hHc,hsource,hinit,htrace⟩,
    hmass,hcap,hreal⟩ := hres
  obtain ⟨U,H,hUlocal,hUH,hUsections,hUE,hHint,_hEnergyBound⟩ :=
    PParabolic.Examples.Internal.Examples.BallBand.ball_band_energy_bound staged_radial_profile hn p hpc hpUpper hneq2 sigma hsigma hsigma1
      L r s a y t₀ t₁ hL hr hs ha ht₀t₁ hJ (by rw [PParabolic.Examples.closure_euclideanBallAt_eq y (mul_pos hsigma hr)]; exact hballD) hp u0 hsol0
  let D := PParabolic.euclideanBall (n := n) (8*L*r)
  let b := -5*s
  let Ω := D ×ˢ Ioi b
  have hbs : b < s := by dsimp [b]; linarith
  have hsame (S : ℝ) (hS : s < S) : vS S hS = u0 S (hbs.trans hS) :=
    huniq0 S _ (vS S hS) (hsolS S hS)
  have hwsections (S : ℝ) (hS : s < S) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
      (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u0 S (hbs.trans hS)).interior t := by
    simpa only [hsame S hS] using hsections S hS
  have hsub (S : ℝ) : PParabolic.spaceTimeCylinder D b S ⊆ Ω := fun _ hz => ⟨hz.1,hz.2.1⟩
  have hwm (S : ℝ) : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b S)) :=
    hlocal.1.mono_measure (Measure.restrict_mono (hsub S) le_rfl)
  have hUm (S : ℝ) : AEStronglyMeasurable U (volume.restrict (PParabolic.spaceTimeCylinder D b S)) :=
    hUlocal.1.mono_measure (Measure.restrict_mono (hsub S) le_rfl)
  have hUw (S : ℝ) (hS : s < S) : U =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b S)] w := by
    apply PParabolic.Examples.BallBand.ballBand_eq_on_cylinder_of_sections D b S U w (hUm S) (hwm S)
    filter_upwards [hUsections S hS,hwsections S hS] with t hu hw
    have hu' : (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u0 S (hbs.trans hS)).interior t := hu
    have hw' : (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (u0 S (hbs.trans hS)).interior t := hw
    exact hu'.trans hw'.symm
  have hwE (S : ℝ) (hS : s < S) : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b S w H := by
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hUE S hS)) _ EventuallyEq.rfl)
    have heq := hUw S hS
    rwa [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  obtain ⟨Z,hZ,hZsections⟩ := PParabolic.Examples.Internal.Examples.BallBand.ballBand_global_zero_trace hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L*r))
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8*L*r)) b s hbs w H hwE hHint
    (fun S hS => htrace S (hbs.trans hS))
  have hb0 : b < t₀ := (hJ (left_mem_Icc.mpr ht₀t₁.le)).1
  have ht0s : t₀ < s := (hJ (left_mem_Icc.mpr ht₀t₁.le)).2
  have hzeroSol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L*r))
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) (8*L*r)) hp hb0 0
      (fun x t _ => f (x,t.val)) (0 : PParabolic.FunctionSpaces.Evolution.HPath D b t₀) := by
    have hfzero : (fun x (t : PParabolic.FunctionSpaces.Evolution.Time b t₀) (_v : ℝ) => f (x,t.val)) = fun _ _ _ => (0:ℝ) := by
      funext x t v
      have ht : t.val ∉ Icc t₀ t₁ := fun h => not_lt_of_ge h.1 t.property.2
      simp [f,PParabolic.Examples.Internal.Examples.BallBand.ballBandSource,ht]
    rw [hfzero]
    refine ⟨by simp, (fun _ => 0), (fun _ => 0), memLp_const 0, memLp_const 0, ?_, ?_, ?_⟩
    · filter_upwards with t
      simp [PParabolic.FunctionSpaces.Evolution.HPath.interior]
    · intro v φ hφ hc hsupp
      simp [PParabolic.FunctionSpaces.Evolution.HPath.interior]
    · filter_upwards with t
      intro v
      simp only [PParabolic.FunctionSpaces.DirichletSpace.gradientLp_zero,zero_apply,zero_add,zero_mul,integral_zero]
      apply integral_eq_zero_of_ae
      filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
      rw [hx,Pi.zero_apply,PParabolic.Equation.Internal.pFlux_zero,inner_zero_left]
      rfl
  have hzero0 : u0 t₀ hb0 = 0 := (huniq0 t₀ hb0 0 hzeroSol).symm
  have hzeroEarly (S : ℝ) (hS : s < S) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S) (ht : t.val ≤ t₀) :
      vS S hS t = 0 := by
    rw [hsame S hS]
    have hcoh := hcoherent0 t₀ hb0 S (hbs.trans hS) (ht0s.trans hS).le ⟨t.val,t.property.1,ht⟩
    rw [hzero0] at hcoh
    exact hcoh.symm
  let S := s+1
  have hS : s < S := by dsimp [S]; linarith
  have ht0S : t₀ ≤ S := (ht0s.trans hS).le
  have hsections0 := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion (le_refl b) ht0S).ae (hsections S hS)
  have hwzero : w =ᵐ[volume.restrict (D ×ˢ Ioo b t₀)] fun _ => 0 := by
    apply PParabolic.Examples.BallBand.ballBand_eq_on_cylinder_of_sections D b t₀ w (fun _ => 0) (hwm t₀) aestronglyMeasurable_const
    filter_upwards [hsections0] with t ht
    have hz := hzeroEarly S hS (PParabolic.FunctionSpaces.Evolution.Time.toClosed (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion (le_refl b) ht0S t)) t.property.2.le
    have hzAE : ((vS S hS).interior (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion (le_refl b) ht0S t) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun _ => 0 := by
      rw [PParabolic.FunctionSpaces.Evolution.HPath.interior,hz]
      exact Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)
    exact ht.trans hzAE
  refine ⟨hνloc,hνreg,hνsupp,w,Hc,Z,hZ,hZsections,⟨vS,hsolS,hsections⟩,
    hinit,hwzero,hboundW,hlocal,hHc,hsource,hmass,hcap,hreal⟩

/-- Assuming the radial integrability, nonnegativity, monotonicity, and weak
solution properties `staged_radial_profile`, the mass of the bounded
ball-band density is at most the capacity. The estimate uses the larger-ball
energy solution's height bound and is the mass component of the admissible
source estimate. The corresponding theorem in `BallBand.Final` supplies this
profile using `ball_band_radial_profile` from `BallBand.RadialWeak`.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.BallBand.ball_band_source_mass_le_capacity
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
    (hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (sigma : ℝ) (hsigma : 0 < sigma) (hsigma1 : sigma < 1)
    (L r s a : ℝ) (y : PParabolic.Space n) (t₀ t₁ : ℝ)
    (hL : 4 < L) (hr : 0 < r) (hs : 0 < s) (ha : 0 < a)
    (ht₀t₁ : t₀ < t₁) (hJ : Icc t₀ t₁ ⊆ Ioo (-5*s) s)
    (hball : closure (PParabolic.Examples.euclideanBallAt y (sigma*r)) ⊆ PParabolic.euclideanBall (n := n) r) :
    let g := PParabolic.Examples.Internal.Examples.g_ball_band_g p.val sigma hn p.one_lt hpUpper hsigma hsigma1
    let f := PParabolic.Examples.Internal.Examples.BallBand.ballBandSource p.val a g r sigma y (Icc t₀ t₁)
    let d := PParabolic.Examples.Internal.Examples.BallBand.ballBandCapacityData L r s sigma a y t₀ t₁ hL hr hs ha hball hJ
    (∫ z in d.compactSet, f z ∂volume) ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding d).toReal := by
  obtain ⟨_hloc,_hreg,_hsupport,w,H,z,_hZ,_hZsections,_hsols,_hinit,_hzero,_hbound,
    _hlocal,_hH,_hsource,_hmass,_hcap,hreal⟩ :=
    PParabolic.Examples.Internal.Examples.BallBand.ball_band_admissible_source staged_radial_profile hn p hpc hpUpper hneq2 hpStanding
      sigma hsigma hsigma1 L r s a y t₀ t₁ hL hr hs ha ht₀t₁ hJ hball
  exact hreal

end Wiener.Examples.BallBand
