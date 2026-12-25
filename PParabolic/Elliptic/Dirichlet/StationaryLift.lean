/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import PParabolic.Comparison.Weak.ScalarSources
import PParabolic.Dirichlet.Comparison.ContinuousDirichlet.Poisson
public import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle
public import PParabolic.Elliptic.Dirichlet.AffineLoad
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Elliptic.LocalEnergy.Degenerate.BoundaryControl
public import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.Equation.Weak.Testing.TestDerivatives
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.Order.UpperComparison
import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SpatialTrace
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
public import PParabolic.FunctionSpaces.Sobolev.SobolevLinear
import PParabolic.FunctionSpaces.TimeDependent.AffineTimeDerivative
import PParabolic.Obstacle.Penalty.Existence
public import PParabolic.Regularity.Continuity.LocalSourceBounds

/-! Stationary Poisson paths and affine time lifts on finite strips. -/

@[expose] public section
noncomputable section

namespace PParabolic.Elliptic

section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff


/-- Stationary full-energy path associated to a zero-trace Poisson profile,
following Avelin, Kuusi and Parviainen, *Variational parabolic capacity*,
Discrete Contin. Dyn. Syst. 35 (2015), 5665–5688,
doi:10.3934/dcds.2015.35.5665. -/
theorem exists_stationary_path_of_poisson {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsEnergyExponent n p)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    {τ T M : ℝ} (hτT : τ < T)
    (cap : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (htrace : PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D 0 cap)
    (capRepresentative : PParabolic.Space n → ℝ)
    (hcapRep : capRepresentative =ᵐ[volume.restrict D] cap.toFun)
    (hcapNonneg : ∀ x ∈ closure D, 0 ≤ capRepresentative x)
    (hpoisson : ∀ φ : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∫ x in D, inner ℝ
        (PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec (cap.grad x)))
        (PParabolic.HilbertVec.ofVec (φ.toW1pFunction.grad x))) =
        M * (∫ x in D, φ.toW1pFunction.toFun x)) :
    ∃ (bar : PParabolic.FunctionSpaces.Evolution.HPath D τ T)
      (z : PParabolic.FunctionSpaces.Evolution.Time τ T → PParabolic.Sobolev p hD)
      (d : PParabolic.FunctionSpaces.Evolution.Time τ T →
        PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hDb),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness
        hn p hD hDb ((PParabolic.isEnergyExponent_iff n p).mp hp) bar z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation
        hn p hD hDb ((PParabolic.isEnergyExponent_iff n p).mp hp) (fun _ => M) z d ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime τ T,
        ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ bar t x) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime τ T,
        (bar t : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D] capRepresentative) := by
  classical
  let hp' := (PParabolic.isEnergyExponent_iff n p).mp hp
  obtain ⟨cap₀, hcap₀⟩ := htrace
  let capClass := PParabolic.FunctionSpaces.W10pFunction.Internal.toSobolevZero p hD cap₀
  let barV := PParabolic.FunctionSpaces.DirichletSpace.fromClass
    (hn := hn) (hb := hDb) capClass
  let barValue := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' barV
  let bar : PParabolic.FunctionSpaces.Evolution.HPath D τ T :=
    ⟨fun _ => barValue, continuous_const⟩
  let capGrad : PParabolic.Space n → PParabolic.HilbertVec n :=
    fun x => PParabolic.HilbertVec.ofVec (cap.grad x)
  have hcapGrad : MemLp capGrad p.q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    MemLp.of_eval_piLp cap.gradMemLp
  let sobPair : PParabolic.FunctionSpaces.SobolevLpPair p D :=
    WithLp.toLp p.q (cap.memLp.toLp cap.toFun, hcapGrad.toLp capGrad)
  have hsobPair : PParabolic.FunctionSpaces.Internal.IsSobolevPair p D sobPair :=
    (PParabolic.FunctionSpaces.Internal.isSobolevPair_iff_exists_w1p p sobPair).2
      ⟨cap, cap.memLp.coeFn_toLp, hcapGrad.coeFn_toLp⟩
  let capSob : PParabolic.Sobolev p hD := ⟨sobPair, hsobPair⟩
  let z : PParabolic.FunctionSpaces.Evolution.Time τ T → PParabolic.Sobolev p hD :=
    fun _ => capSob
  let d : PParabolic.FunctionSpaces.Evolution.Time τ T →
      PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hDb := fun _ => 0
  have hbarValue : (barValue : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] cap.toFun := by
    filter_upwards [
      PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp' barV,
      PParabolic.FunctionSpaces.W10pFunction.Internal.toSobolevZero_fst_ae
        (w := cap₀) p hD,
      hcap₀] with x hx₁ hx₂ hx₃
    rw [hx₁]
    simpa [barV, capClass, PParabolic.FunctionSpaces.DirichletSpace.scalarLp]
      using hx₂.trans (by simpa using hx₃.symm)
  have hbarCap : (barValue : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] capRepresentative :=
    hbarValue.trans hcapRep.symm
  have hsobValue : (capSob.val.fst : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] cap.toFun := cap.memLp.coeFn_toLp
  have hsection : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T,
      (capSob.val.fst : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior bar t :
          PParabolic.Space n → ℝ) := by
    filter_upwards [] with t
    change (capSob.val.fst : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] (barValue : PParabolic.Space n → ℝ)
    exact hsobValue.trans hbarValue.symm
  have hweak : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p hD hDb hp' bar d := by
    intro v φ hφ hc hs
    let k : ℝ := inner ℝ barValue
      (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' v)
    let knots : Fin (1 + 1) → ℝ := fun _ => k
    have hconst (t : PParabolic.FunctionSpaces.Evolution.Time τ T) :
        PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hτT
          (by norm_num : 0 < 1) knots
          (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) = k := by
      simp [PParabolic.FunctionSpaces.Internal.Evolution.affineProfile, knots]
    have htest := PParabolic.FunctionSpaces.Internal.Evolution.integral_affineProfile_mul_deriv
      hτT (by norm_num : 0 < 1) knots φ hφ hs
    have hleft :
        (∫ t : PParabolic.FunctionSpaces.Evolution.Time τ T,
          inner ℝ (PParabolic.FunctionSpaces.Evolution.HPath.interior bar t)
            (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp' v) *
              deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time τ T,
          PParabolic.FunctionSpaces.Internal.Evolution.affineProfile hτT
            (by norm_num : 0 < 1) knots
            (PParabolic.FunctionSpaces.Evolution.Time.toClosed t) * deriv φ t.val
          ∂PParabolic.FunctionSpaces.Evolution.timeMeasure τ T := by
      apply integral_congr_ae
      filter_upwards [] with t
      simp [PParabolic.FunctionSpaces.Evolution.HPath.interior, bar, k, hconst]
    rw [hleft]
    simpa [d, knots, hconst,
      PParabolic.FunctionSpaces.Internal.Evolution.uniformStepProfile] using htest
  have hfull : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness
      hn p hD hDb hp' bar z d := by
    refine ⟨?_, ?_, ?_, hweak⟩
    · simpa [z] using (memLp_const capSob : MemLp
        (fun _ : PParabolic.FunctionSpaces.Evolution.Time τ T => capSob) p.q
        (PParabolic.FunctionSpaces.Evolution.timeMeasure τ T))
    · exact MemLp.of_bound aestronglyMeasurable_const 0
        (Eventually.of_forall fun _ : PParabolic.FunctionSpaces.Evolution.Time τ T => by
          simp [d])
    filter_upwards [hsection] with t ht
    simpa [z] using ht
  have hforced : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation
      hn p hD hDb hp' (fun _ => M) z d := by
    filter_upwards [] with t
    intro φ
    rcases φ.toClass.property with ⟨φ₀, hφv, hφg⟩
    have hgrad : (capSob.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D] capGrad := hcapGrad.coeFn_toLp
    have htestg : (φ.gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => PParabolic.HilbertVec.ofVec (φ₀.toW1pFunction.grad x)) := hφg
    have htestv : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
        hp' φ : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[
          PParabolic.FunctionSpaces.spatialMeasure D] φ₀.toW1pFunction.toFun := by
      filter_upwards [PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp' φ, hφv]
        with x hx₁ hx₂
      exact hx₁.trans hx₂
    have hpo := hpoisson φ₀
    have hflux :
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p
            ((capSob.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x))
            (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          M * (∫ x, φ₀.toW1pFunction.toFun x
            ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      calc
        _ = ∫ x, inner ℝ (PParabolic.Equation.pFlux p (capGrad x))
            (PParabolic.HilbertVec.ofVec (φ₀.toW1pFunction.grad x))
            ∂PParabolic.FunctionSpaces.spatialMeasure D := by
              apply integral_congr_ae
              filter_upwards [hgrad, htestg] with x hxg hxt
              rw [hxg, hxt]
        _ = M * (∫ x, φ₀.toW1pFunction.toFun x
            ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
              simpa [PParabolic.FunctionSpaces.spatialMeasure] using hpo
    have hrhs :
        (∫ x, M * (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp
            hp' φ) x ∂PParabolic.FunctionSpaces.spatialMeasure D) =
          M * (∫ x, φ₀.toW1pFunction.toFun x
            ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
      rw [integral_const_mul]
      congr 1
      exact integral_congr_ae htestv
    change (0 : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hDb) φ +
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p
        ((capSob.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) x))
        (φ.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) = _
    simp only [zero_apply, zero_add]
    exact hflux.trans hrhs.symm
  have hbarNonneg (t : PParabolic.FunctionSpaces.Evolution.ClosedTime τ T) :
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ bar t x := by
    filter_upwards [hbarCap, ae_restrict_mem hD.measurableSet] with x hx hDmem
    have hvalue : bar t x = capRepresentative x := by
      change (barValue : PParabolic.Space n → ℝ) x = capRepresentative x
      exact hx
    rw [hvalue]
    exact hcapNonneg x (subset_closure hDmem)
  refine ⟨bar, z, d, hfull, hforced, ?_, ?_⟩
  · exact hbarNonneg
  · intro t
    change (barValue : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D] capRepresentative
    exact hbarCap

end
end PParabolic.Elliptic

namespace PParabolic.Elliptic.Internal.Comparison

section
set_option autoImplicit false
open Set MeasureTheory


/-- For a fixed continuous representative of the affine time lift, one time
in the unit strip gives a continuous spatial representative of the elliptic
witness. See `PParabolic.Dirichlet.Internal.Comparison.exists_spatial_continuous_representative_of_time_translate`. -/
theorem exists_continuous_representative_of_affine_lift {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (f : ℝ)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (U : PParabolic.Space n × ℝ → ℝ)
    (hUeq : U =ᵐ[volume.restrict (D ×ˢ Ioo (0 : ℝ) 1)]
      (fun z => b.toFun z.1 - f * z.2))
    (hUpara : PParabolic.IsPParabolic p (D ×ˢ Ioo (0 : ℝ) 1) U) :
    ∃ t : ℝ, t ∈ Ioo (0 : ℝ) 1 ∧
      ∃ v : PParabolic.Space n → ℝ,
        v =ᵐ[volume.restrict D] b.toFun ∧
        ContinuousOn v D ∧
        ∀ x, v x = U (x, t) + f * t := by
  let μD : Measure (PParabolic.Space n) := volume.restrict D
  let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have hmeasure : volume.restrict (D ×ˢ Ioo (0 : ℝ) 1) = μD.prod μt := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hprod : U =ᵐ[μD.prod μt] (fun z => b.toFun z.1 - f * z.2) := by
    rw [← hmeasure]
    exact hUeq
  have hswap : ∀ᵐ z : ℝ × PParabolic.Space n ∂μt.prod μD,
      U (z.2, z.1) = b.toFun z.2 - f * z.1 := by
    exact (Measure.measurePreserving_swap (μ := μt) (ν := μD)).quasiMeasurePreserving.ae hprod
  have hsections := Measure.ae_ae_of_ae_prod hswap
  have hgood : ∀ᵐ t ∂μt,
      (∀ᵐ x ∂μD, U (x, t) = b.toFun x - f * t) ∧ t ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [hsections, ae_restrict_mem measurableSet_Ioo] with t ht hti
    exact ⟨ht, hti⟩
  have htime : volume (Ioo (0 : ℝ) 1) ≠ 0 := by
    rw [Real.volume_Ioo]
    norm_num
  obtain ⟨t, ht, hsection⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae htime hgood
  let v : PParabolic.Space n → ℝ := fun x => U (x, t) + f * t
  have hvcont : ContinuousOn v D := by
    have hsectionCont : ContinuousOn (fun x => U (x, t)) D := by
      apply hUpara.1.comp (continuousOn_id.prodMk continuousOn_const)
      intro x hx
      exact ⟨hx, ht⟩
    exact hsectionCont.add continuousOn_const
  have hvae : v =ᵐ[volume.restrict D] b.toFun := by
    filter_upwards [hsection.1] with x hx
    dsimp [v]
    rw [hx]
    ring
  exact ⟨t, ht, v, hvae, hvcont, fun _ => rfl⟩

end

section


/-- Each time section of a compact smooth cylinder test has a chosen W10p
witness with its literal value and physical gradient, and its support lies in
the spatial projection of the joint support. -/
theorem exists_w10p_of_smooth_strip_test_section {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    {a c : ℝ} (_hac : a < c)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Set.Ioo a c)) :
    ∃ slice : ℝ → PParabolic.FunctionSpaces.W10pFunction D p.q,
      (∀ t x, (slice t).toFun x = φ.val (x, t)) ∧
      (∀ t x, PParabolic.HilbertVec.ofVec ((slice t).grad x) =
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x, t)) ∧
      ∀ t, tsupport ((slice t).toFun) ⊆ Prod.fst '' tsupport φ.val := by
  have hsection : ∀ t : ℝ,
      ∃ T : PParabolic.FunctionSpaces.W10pFunction D p.q,
        T.toFun = (fun x => φ.val (x, t)) ∧
        ∀ x, PParabolic.HilbertVec.ofVec (T.grad x) =
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x, t) := by
    intro t
    let ψ : PParabolic.Space n → ℝ := fun x => φ.val (x, t)
    have hψ : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) ψ := by
      dsimp [ψ]
      exact φ.property.1.comp (contDiff_id.prodMk contDiff_const)
    have hcψ : HasCompactSupport ψ :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.hasCompactSupport_spatial_section
        φ.property.2.1 t
    have hsψ : tsupport ψ ⊆ D := by
      intro x hx
      have hpre : (x, t) ∈ tsupport φ.val :=
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset
          φ.val t) hx
      exact (φ.property.2.2 hpre).1
    obtain ⟨T, hTv, hTg⟩ :=
      PParabolic.Elliptic.Internal.Comparison.exists_w10p_compact_smooth_comp
        p hD hDb b (fun _ : ℝ => 1) contDiff_const 0 (by intro s; simp)
        ψ hψ hcψ hsψ
    have hvalue : T.toFun = ψ := by
      simpa [ψ] using hTv
    have hgrad : ∀ x i, T.grad x i =
        fderiv ℝ ψ x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
      intro x i
      have hi := congrFun (congrFun hTg x) i
      simpa [ψ, deriv_const] using hi
    have hphysical (x : PParabolic.Space n) :
        PParabolic.HilbertVec.ofVec (T.grad x) =
          PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x, t) := by
      change PParabolic.HilbertVec.ofVec (T.grad x) =
        PParabolic.HilbertVec.ofVec
          (fun i => fderiv ℝ φ.val (x, t)
            (PParabolic.FunctionSpaces.Internal.basisVec i, 0))
      apply congrArg PParabolic.HilbertVec.ofVec
      funext i
      rw [hgrad x i]
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.fderiv_spatial_section
        (φ.property.1.differentiable (by norm_num)) x t
        (PParabolic.FunctionSpaces.Internal.basisVec i)
    exact ⟨T, by simpa [ψ] using hvalue, hphysical⟩
  let slice : ℝ → PParabolic.FunctionSpaces.W10pFunction D p.q :=
    fun t => Classical.choose (hsection t)
  refine ⟨slice, ?_, ?_, ?_⟩
  · intro t x
    exact congrFun (Classical.choose_spec (hsection t)).1 x
  · intro t x
    exact (Classical.choose_spec (hsection t)).2 x
  · intro t
    rw [(Classical.choose_spec (hsection t)).1]
    intro x hx
    have hpre : (x, t) ∈ tsupport φ.val :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tsupport_spatial_section_subset
        φ.val t) hx
    exact ⟨(x, t), hpre, rfl⟩

end

section
open Set MeasureTheory Filter


set_option linter.style.haveILetI false in
/-- Every signed compact smooth strip test satisfies the weak equation for the
affine time lift of an affine elliptic load solution. -/
theorem integral_affine_lift_weak_pairing_eq_zero {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (g : PParabolic.Space n → ℝ) (f : ℝ)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hload : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D g f b) (a c : ℝ) (hac : a < c)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a c)) :
    (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p
      (fun z => b.toFun z.1 - f * z.2)
      (fun z => PParabolic.HilbertVec.ofVec (b.grad z.1)) φ.val z
      ∂volume.restrict (D ×ˢ Ioo a c)) = 0 := by
  let w : PParabolic.Space n → ℝ := fun x => -b.toFun x
  let Gx : PParabolic.Space n → PParabolic.HilbertVec n :=
    fun x => PParabolic.HilbertVec.ofVec (b.grad x)
  let Gw : PParabolic.Space n → PParabolic.HilbertVec n := fun x => -Gx x
  let u : PParabolic.Space n × ℝ → ℝ := fun z => b.toFun z.1 - f * z.2
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => Gx z.1

  have hw : MemLp w p.q (volume.restrict D) := by
    exact (memLp_congr_ae (f := w) (g := fun x => -b.toFun x)
      (Eventually.of_forall fun _ => rfl)).2 b.memLp.neg
  have hGx : MemLp Gx p.q (volume.restrict D) :=
    MemLp.of_eval_piLp b.gradMemLp
  have hGw : MemLp Gw p.q (volume.restrict D) := by
    exact (memLp_congr_ae (f := Gw) (g := fun x => -Gx x)
      (Eventually.of_forall fun _ => rfl)).2 hGx.neg
  have hgradw : PParabolic.FunctionSpaces.HasWeakGradientOn D w
      (fun x i => Gw x i) := by
    simpa [w, Gw, Gx, Pi.smul_apply, smul_eq_mul, neg_one_mul] using
      PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) b.hasWeakGradient

  haveI instTeE2aLiftTestFiniteD : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  haveI instTeE2aLiftTestFiniteTime : IsFiniteMeasure (volume.restrict (Ioo a c)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  haveI instTeE2aLiftTestFiniteCylinder : IsFiniteMeasure
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c) :=
    inferInstanceAs (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a c))))
  haveI instTeE2aLiftTestHolder : ENNReal.HolderConjugate p.q (ENNReal.ofReal p.conjugate) :=
    (Real.HolderConjugate.conjExponent p.one_lt).ennrealOfReal

  have henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G := by
    have h := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval
      p D hD hDb w Gw hw hGw hgradw 0 (-f) a c
    simpa [u, G, Gx, Gw, w, sub_eq_add_neg] using h
  have htd := PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative
    φ.property.1 φ.property.2.1 (ENNReal.ofReal p.conjugate)
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c)
  have htimeInt : Integrable
      (fun z => -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z)
      ((volume.restrict D).prod volume) := by
    apply PParabolic.Elliptic.Internal.Comparison.integrable_full_time_of_slab
      (volume.restrict D) a c _ (henergy.value_memLp.neg.integrable_mul htd)
    intro z hz
    have hd := fderiv_of_notMem_tsupport ℝ
      (fun hh => hz (φ.property.2.2 hh).2)
    change -u z * fderiv ℝ φ.val z (0, 1) = 0
    rw [hd, zero_apply, mul_zero]

  have htime := PParabolic.Elliptic.Internal.Comparison.affine_stationary_time_pairing
    p D hD hDb w Gw hw hGw hgradw 0 (-f) a c φ.val φ.property.1
    φ.property.2.1 φ.property.2.2
  have htimeEq :
      (∫ z, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
        ∂(volume.restrict D).prod volume) =
        (-f) * ∫ z, φ.val z ∂(volume.restrict D).prod volume := by
    simpa [u, w, sub_eq_add_neg] using htime

  have hfluxInt := PParabolic.Elliptic.Internal.Comparison.stationary_flux_pairing_integrable
    p D hDb Gx hGx a c φ.val φ.property.1 φ.property.2.1 φ.property.2.2
  have htestInt : Integrable φ.val ((volume.restrict D).prod volume) :=
    φ.property.1.continuous.integrable_of_hasCompactSupport φ.property.2.1
  obtain ⟨slice, hsliceValue, hsliceGrad, _hsliceSupport⟩ :=
    PParabolic.Elliptic.Internal.Comparison.exists_w10p_of_smooth_strip_test_section p hD hDb b (a := a) (c := c) hac φ
  have hsection (t : ℝ) :
      (∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gx x))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x, t))) =
        f * ∫ x in D, φ.val (x, t) := by
    calc
      _ = ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gx x))
          (PParabolic.HilbertVec.ofVec ((slice t).toW1pFunction.grad x)) := by
            apply integral_congr_ae
            filter_upwards [] with x
            rw [← hsliceGrad t x]
      _ = f * ∫ x in D, (slice t).toW1pFunction.toFun x := hload.2 (slice t)
      _ = f * ∫ x in D, φ.val (x, t) := by
            congr 1
            apply integral_congr_ae
            exact Eventually.of_forall fun x => hsliceValue t x
  have hfluxEq :
      (∫ z, inner ℝ (PParabolic.Equation.pFlux p (Gx z.1))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
        ∂(volume.restrict D).prod volume) =
        f * ∫ z, φ.val z ∂(volume.restrict D).prod volume := by
    calc
      _ = ∫ t, ∫ x in D, inner ℝ (PParabolic.Equation.pFlux p (Gx x))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x, t)) :=
            integral_prod_symm _ hfluxInt
      _ = ∫ t, f * ∫ x in D, φ.val (x, t) := by
            apply integral_congr_ae
            exact Eventually.of_forall hsection
      _ = f * ∫ z, φ.val z ∂(volume.restrict D).prod volume := by
            rw [integral_const_mul, ← integral_prod_symm _ htestInt]

  have hsplit :
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val =
        (fun z => -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) +
          (fun z => inner ℝ (PParabolic.Equation.pFlux p (Gx z.1))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)) := by
    funext z
    rfl
  have hfull :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z
        ∂(volume.restrict D).prod volume) = 0 := by
    calc
      _ = ∫ z, ((fun z => -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z) +
          (fun z => inner ℝ (PParabolic.Equation.pFlux p (Gx z.1))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z))) z
          ∂(volume.restrict D).prod volume := by rw [hsplit]
      _ = (∫ z, -u z * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val z
            ∂(volume.restrict D).prod volume) +
          ∫ z, inner ℝ (PParabolic.Equation.pFlux p (Gx z.1))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val z)
            ∂(volume.restrict D).prod volume := integral_add htimeInt hfluxInt
      _ = 0 := by rw [htimeEq, hfluxEq]; ring

  have hmeasure : volume.restrict (D ×ˢ Ioo a c) =
      ((volume.restrict D).prod volume).restrict (univ ×ˢ Ioo a c) := by
    calc
      volume.restrict (D ×ˢ Ioo a c) =
          (volume.restrict D).prod (volume.restrict (Ioo a c)) := by
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      _ = ((volume.restrict D).prod volume).restrict (univ ×ˢ Ioo a c) := by
            rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hstrip :
      (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z
        ∂volume.restrict (D ×ˢ Ioo a c)) =
        ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z
          ∂(volume.restrict D).prod volume := by
    rw [hmeasure]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport
      p u G φ.val (fun hs => hz ⟨mem_univ z.1, (φ.property.2.2 hs).2⟩)
  change (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z
      ∂volume.restrict (D ×ˢ Ioo a c)) = 0
  rw [hstrip]
  simpa [u, G, Gx] using hfull

end

section
open Set MeasureTheory Filter


/-- The affine stationary W1p lift has its full energy and local carriers on
any finite open strip. -/
theorem has_full_energy_affine_time_lift {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q) (f a c : ℝ) (_hac : a < c) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c
        (fun z => b.toFun z.1 - f * z.2)
        (fun z => PParabolic.HilbertVec.ofVec (b.grad z.1)) ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p
        (D ×ˢ Ioo a c) (fun z => b.toFun z.1 - f * z.2) ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p
        (D ×ˢ Ioo a c) (fun z => b.toFun z.1 - f * z.2)
        (fun z => PParabolic.HilbertVec.ofVec (b.grad z.1)) := by
  let w : PParabolic.Space n → ℝ := fun x => -b.toFun x
  let Gx : PParabolic.Space n → PParabolic.HilbertVec n :=
    fun x => PParabolic.HilbertVec.ofVec (b.grad x)
  let Gw : PParabolic.Space n → PParabolic.HilbertVec n := fun x => -Gx x
  let u : PParabolic.Space n × ℝ → ℝ := fun z => b.toFun z.1 - f * z.2
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => Gx z.1
  have hw : MemLp w p.q (volume.restrict D) := by
    exact (memLp_congr_ae (f := w) (g := fun x => -b.toFun x)
      (Eventually.of_forall fun _ => rfl)).2 b.memLp.neg
  have hGx : MemLp Gx p.q (volume.restrict D) := MemLp.of_eval_piLp b.gradMemLp
  have hGw : MemLp Gw p.q (volume.restrict D) := by
    exact (memLp_congr_ae (f := Gw) (g := fun x => -Gx x)
      (Eventually.of_forall fun _ => rfl)).2 hGx.neg
  have hgradw : PParabolic.FunctionSpaces.HasWeakGradientOn D w
      (fun x i => Gw x i) := by
    simpa [w, Gw, Gx, Pi.smul_apply, smul_eq_mul, neg_one_mul] using
      PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) b.hasWeakGradient
  have henergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c u G := by
    have h := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval
      p D hD hDb w Gw hw hGw hgradw 0 (-f) a c
    simpa [u, G, Gx, Gw, w, sub_eq_add_neg] using h
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a c
  have hRaw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G := by
    refine ⟨?_, ?_, ?_⟩
    · rw [show U = D ×ˢ Ioo a c by rfl, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact henergy.value_memLp.aestronglyMeasurable
    · rw [show U = D ×ˢ Ioo a c by rfl, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact henergy.gradient_memLp.aestronglyMeasurable
    · intro V hV hcV s T hst hsub
      have hVD : V ⊆ D := by
        intro x hx
        have hmid : (x, (s + T) / 2) ∈ closure V ×ˢ Icc s T := by
          exact ⟨subset_closure hx, by constructor <;> dsimp <;> linarith⟩
        exact (hsub hmid).1
      let bV : PParabolic.FunctionSpaces.W1pFunction V p.q := {
        toFun := b.toFun
        grad := b.grad
        memLp := b.memLp.mono_measure (Measure.restrict_mono hVD le_rfl)
        gradMemLp := fun i =>
          (b.gradMemLp i).mono_measure (Measure.restrict_mono hVD le_rfl)
        hasWeakGradient :=
          PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono hVD b.hasWeakGradient }
      let wV : PParabolic.Space n → ℝ := fun x => -bV.toFun x
      let GV : PParabolic.Space n → PParabolic.HilbertVec n :=
        fun x => -PParabolic.HilbertVec.ofVec (bV.grad x)
      have hwV : MemLp wV p.q (volume.restrict V) := by
        exact (memLp_congr_ae (f := wV) (g := fun x => -bV.toFun x)
          (Eventually.of_forall fun _ => rfl)).2 bV.memLp.neg
      have hGV : MemLp GV p.q (volume.restrict V) := by
        apply MemLp.neg
        apply MemLp.of_eval_piLp
        exact bV.gradMemLp
      have hgradV : PParabolic.FunctionSpaces.HasWeakGradientOn V wV
          (fun x i => GV x i) := by
        have hg := PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1) bV.hasWeakGradient
        simpa [wV, GV, Pi.smul_apply, smul_eq_mul, neg_one_mul] using hg
      have hEV := PParabolic.Elliptic.Internal.Comparison.affine_stationary_energy_interval
        p V hV (hcV.isBounded.subset subset_closure)
        wV GV hwV hGV hgradV 0 (-f) s T
      change PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p V s T u G
      simpa [u, G, Gx, bV, wV, GV, sub_eq_add_neg] using hEV
  exact ⟨henergy, hRaw.hasLocalBochnerSobolev, hRaw.hasCoherentSpatialGradient⟩

end
end PParabolic.Elliptic.Internal.Comparison

namespace PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad

section
open Set MeasureTheory


/-- The affine elliptic load gives an
actual parabolic weak solution on each bounded open time strip. Its full
energy gradient is shared by the raw lift and every spatial representative
equal to the affine witness almost everywhere. -/
theorem is_weak_solution_sub_time {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (g : PParabolic.Space n → ℝ) (f : ℝ)
    (b : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (hload : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D g f b) (a c : ℝ) (hac : a < c) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c
        (fun z => b.toFun z.1 - f * z.2) G ∧
      PParabolic.IsWeakSolution p (D ×ˢ Ioo a c)
        (fun z => b.toFun z.1 - f * z.2) ∧
      ∀ v : PParabolic.Space n → ℝ,
        b.toFun =ᵐ[volume.restrict D] v →
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a c
          (fun z => v z.1 - f * z.2) G ∧
        PParabolic.IsWeakSolution p (D ×ˢ Ioo a c)
          (fun z => v z.1 - f * z.2) := by
  let U : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo a c
  let u : PParabolic.Space n × ℝ → ℝ := fun z => b.toFun z.1 - f * z.2
  let G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n :=
    fun z => PParabolic.HilbertVec.ofVec (b.grad z.1)
  have henergy := PParabolic.Elliptic.Internal.Comparison.has_full_energy_affine_time_lift p D hD hDb b f a c hac
  have hweak : PParabolic.IsWeakSolution p U u := by
    refine ⟨henergy.2.1, G, henergy.2.2, ?_⟩
    intro φ
    simpa [U, u, G] using
      (PParabolic.Elliptic.Internal.Comparison.integral_affine_lift_weak_pairing_eq_zero p D hD hDb g f b hload a c hac φ)
  refine ⟨G, ?_, ?_, ?_⟩
  · simpa [u, G] using henergy.1
  · simpa [U, u] using hweak
  · intro v hv
    have hvalue : u =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c]
        (fun z => v z.1 - f * z.2) := by
      filter_upwards [
        (Measure.quasiMeasurePreserving_fst
          (μ := volume.restrict D) (ν := volume.restrict (Ioo a c))).ae hv] with z hz
      simp only [u]
      rw [hz]
    have htransport := PParabolic.IsWeakSolution.congr_ae_of_full_energy
      hD hweak henergy.1 hvalue
    exact ⟨htransport.1, htransport.2⟩

end
end PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad

end
