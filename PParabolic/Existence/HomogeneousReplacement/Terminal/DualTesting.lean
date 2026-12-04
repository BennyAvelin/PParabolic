/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
import PParabolic.FunctionSpaces.TimeDependent.JointRepresentatives
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.SmoothSingle
public import PParabolic.Existence.HomogeneousReplacement.Terminal.JointFields
import PParabolic.FunctionSpaces.ParabolicSobolev.FiniteSmoothSourceAction
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletDensity
import PParabolic.FunctionSpaces.TimeDependent.ProductLpFubini
public import PParabolic.Equation.Weak.Testing.TestTimeDerivative
import PParabolic.GeneralReference.VariationalCapacity
import PParabolic.FunctionSpaces.GelfandTriple.SpatialDualOperators
import PParabolic.Equation.Weak.Basic.MeasureAdapters
import PParabolic.Equation.Weak.WeakTruncation
import PParabolic.Regularity.Power.JointCutoff
import PParabolic.Equation.Weak.Renormalized.SpatialDistribution
import PParabolic.Existence.HomogeneousReplacement.Degenerate.SmoothLiftingSolution
import PParabolic.Analysis.TestFunctions.BoundedSupremum
public import PParabolic.Equation.Weak.Testing.GradientProductDuality
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Bounded derivative functionals and smooth testing identities for the
homogeneous replacement terminal construction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Wiener
open PParabolic.Equation.LocalEnergy.Weak
open scoped ENNReal Topology ContDiff

namespace PParabolic.Existence.Internal.Replacement

/-- the fixed derivative pairing on the gradient-norm profile space. -/
def backwardDerivativeFunctional
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b τ : ℝ)
    (d : Lp
      (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
        D.geometry.1 D.geometry.2.2.1)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ)) :
    Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) →L[ℝ] ℝ := by
  let E := PParabolic.FunctionSpaces.DirichletSpace hn p
    D.geometry.1 D.geometry.2.2.1
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  exact ((NormedSpace.inclusionInDoubleDual ℝ E).lpPairing μ p.q p.dual.q).flip d

/-- the functional's literal integral action. -/
theorem backward_derivative_functional_apply
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b τ : ℝ)
    (d : Lp
      (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
        D.geometry.1 D.geometry.2.2.1)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
        D.geometry.1 D.geometry.2.2.1)
      p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ)) :
    backwardDerivativeFunctional hn p D b τ d z =
      ∫ t, d t (z t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ := by
  let E := PParabolic.FunctionSpaces.DirichletSpace hn p
    D.geometry.1 D.geometry.2.2.1
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  change ((NormedSpace.inclusionInDoubleDual ℝ E).lpPairing μ p.q p.dual.q).flip d z = _
  rw [ContinuousLinearMap.flip_apply,
    (NormedSpace.inclusionInDoubleDual ℝ E).lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [] with t
  rfl

/-- the functional norm bound by the fixed derivative norm. -/
theorem backward_derivative_functional_norm_le
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b τ : ℝ)
    (d : Lp
      (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
        D.geometry.1 D.geometry.2.2.1)
      p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ)) :
    ‖backwardDerivativeFunctional hn p D b τ d‖ ≤ ‖d‖ := by
  let E := PParabolic.FunctionSpaces.DirichletSpace hn p
    D.geometry.1 D.geometry.2.2.1
  let μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg d)
  intro z
  rw [Real.norm_eq_abs,
    backward_derivative_functional_apply hn p D b τ d z]
  exact (PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_holder_dual_pairing
    μ p.q p.dual.q z d).2

/-- Integration by parts against a compact smooth joint test. The moving
Dirichlet section is the literal smooth spatial slice of the test. -/
private theorem backward_compact_joint_test_pairing
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {hD : IsOpen D} {hb : Bornology.IsBounded D}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {a b : ℝ} (hab : a < b)
    {U : PParabolic.FunctionSpaces.Evolution.HPath D a b} {d : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb}
    (h : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p hD hb hp U d)
    (hd : MemLp d p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (u : PParabolic.Space n × ℝ → ℝ) (hu : MemLp u 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (U.interior t : PParabolic.Space n → ℝ))
    (φ : PParabolic.Analysis.smoothTestSubmodule (D ×ˢ Ioo a b))
    (ψ : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.FunctionSpaces.DirichletSpace hn p hD hb)
    (hψ : MemLp ψ p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hscalar : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      (ψ t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => φ.val (x,t.val)) :
    (∫ t, d t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      -(∫ y, u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  obtain ⟨P,hPAC,hPeq,hPd,_hPinc⟩ :=
    h.exists_dual_absolutelyContinuous_representative hab (hd.integrable p.dual.q_one_lt.le)
  obtain ⟨ξ,hξscalar,_hξgradient⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.exists_supported_smooth_joint_section hn p hD hb φ.val φ.property.1
      φ.property.2.1 φ.property.2.2
  obtain ⟨ξdot,hξAC,hξder,hξLp,hξdotLp,hξdotScalar⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.compact_joint_test_C1_dirichlet_profile φ ξ hξscalar
  have hξa : ξ a = 0 := by
    have hφa (x : PParabolic.Space n) : φ.val (x,a) = 0 := by
      by_contra hne
      have hs := φ.property.2.2 (subset_tsupport φ.val hne)
      exact (lt_irrefl a) hs.2.1
    apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
    rw [PParabolic.FunctionSpaces.DirichletSpace.scalarLp_zero]
    apply Lp.ext
    filter_upwards [hξscalar a, Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    rw [hx, hφa x, hz]
    simp only [Pi.zero_apply]
  have hξb : ξ b = 0 := by
    have hφb (x : PParabolic.Space n) : φ.val (x,b) = 0 := by
      by_contra hne
      have hs := φ.property.2.2 (subset_tsupport φ.val hne)
      exact (lt_irrefl b) hs.2.2
    apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
    rw [PParabolic.FunctionSpaces.DirichletSpace.scalarLp_zero]
    apply Lp.ext
    filter_upwards [hξscalar b, Lp.coeFn_zero ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hz
    rw [hx, hφb x, hz]
    simp only [Pi.zero_apply]
  have hψξ : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => ψ t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
      (fun t => ξ t.val) := by
    filter_upwards [hscalar, (ae_of_all _ (fun t => hξscalar t.val))] with t hψt hξt
    apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
    apply Lp.ext
    exact hψt.trans hξt.symm
  have hdi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => d t (ψ t)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hψ
  have hdiξ : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => d t (ξ t.val)) (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hd hξLp
  have hdiEq : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t (ξ t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
    apply integral_congr_ae
    filter_upwards [hψξ] with t ht
    exact congrArg (fun v => d t v) ht
  have hPξdot : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => P t.val (ξdot t.val))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
    let clamp : ℝ → ℝ := fun t => max a (min b t)
    have hclampC : Continuous clamp :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp (t : ℝ) : clamp t ∈ Icc a b := by
      constructor <;> dsimp [clamp] <;> order
    have hPcont : ContinuousOn P (Icc a b) := by
      simpa only [uIcc, min_eq_left hab.le, max_eq_right hab.le] using hPAC.continuousOn
    have hMaps : MapsTo clamp univ (Icc a b) := by
      intro t _
      exact hclamp t
    have hPext : Continuous (fun t : ℝ => P (clamp t)) := by
      apply continuousOn_univ.mp
      exact hPcont.comp hclampC.continuousOn hMaps
    have hPmem : MemLp (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => P t.val) p.dual.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
      have hm := PParabolic.FunctionSpaces.Internal.Evolution.memLp_time_restriction (b := a) (T := b) hPext p.dual.q
      have hEq : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => P (clamp t.val)) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure a b]
          (fun t => P t.val) := Eventually.of_forall (fun t => by
        simp [clamp, min_eq_right t.property.2.le, max_eq_right t.property.1.le])
      exact (memLp_congr_ae hEq).mp hm
    exact PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p hPmem hξdotLp
  have hparts := PParabolic.FunctionSpaces.Internal.Evolution.integral_dual_pairing_time_ac_ibp hab hPAC hξAC hPd
    (fun t => hξder t.val ⟨t.property.1.le,t.property.2.le⟩)
    hdiξ hPξdot hξa hξb
  let f : PParabolic.Space n × ℝ → ℝ := fun y => u y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y
  have hf : Integrable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
      isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
      (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioo a b))))
    let : ENNReal.HolderConjugate 2 2 := inferInstance
    exact hu.integrable_mul
      (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testTimeDerivative φ.property.1 φ.property.2.1 2
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))
  have hmap : MeasurePreserving (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := a) (T := b))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime a b).measurable, PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D a b⟩
  have hft : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => f (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D a b) := (hmap.integrable_comp hf.1).mpr hf
  have hPterm : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, P t.val (ξdot t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) =
      ∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
    have hpoint : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
        P t.val (ξdot t.val) = ∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
      filter_upwards [hPeq, hrep, (ae_of_all _ hξdotScalar)] with t hPt hUt hξdt
      have hPt' := congrArg (fun L : PParabolic.FunctionSpaces.Evolution.DirichletDual hn p hD hb => L (ξdot t.val)) hPt
      rw [PParabolic.FunctionSpaces.DirichletSpace.hToDual_apply] at hPt'
      have hval : ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (ξdot t.val)) hp) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          fun x => PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (x,t.val) :=
        (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_ae hp (ξdot t.val)).trans hξdt
      have hinter : inner ℝ (U.interior t) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (ξdot t.val)) hp)) =
          ∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hUt,hval] with x hx hx'
        simp only [f, RCLike.inner_apply, conj_trivial]
        rw [hx,hx']
        ring
      exact hPt'.symm.trans hinter
    have hfub : (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) =
        ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b := by
      rw [← PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure D a b f]
      simpa only [PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure] using
        (integral_prod_symm (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time a b => f (y.1,y.2.val)) hft)
    calc
      _ = ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, ∫ x, f (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b :=
        integral_congr_ae hpoint
      _ = _ := hfub.symm
  have hparts' : (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t (ψ t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
      (∫ y, f y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) = 0 := by
    calc
      _ = (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, d t (ξ t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) +
          (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, P t.val (ξdot t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b) := by
        rw [hdiEq, hPterm.symm]
      _ = 0 := hparts
  linarith


private theorem backward_smooth_test_time_pairing
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : PParabolic.GeneralReference.ReferenceDomain n} {b τ : ℝ}
    (hbt : b < τ) (hp2 : 2 < p.val)
    (W : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
      D.geometry.1 D.geometry.2.2.1) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hderiv : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p D.geometry.1 D.geometry.2.2.1
      (PParabolic.old_energy_exponent_bridge hn hp2)
      W (fun t => d t))
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ)
    (hUrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior W t : PParabolic.Space n → ℝ))
    (hUmem : MemLp U 2
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (φ : PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo b τ))
    (ξ : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (hξscalar : ∀ t, (ξ t).scalarLp =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
      fun x => φ.val (x,t)) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b τ, d t (ξ t.val)
      ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ) =
      -(∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
        U q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
          (q.1,q.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) := by
  let μQ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let uExt : PParabolic.Space n × ℝ → ℝ := fun y =>
    if ht : y.2 ∈ Ioo b τ then U (y.1, ⟨y.2, ht⟩) else 0
  have huEq : (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
      uExt (q.1,q.2.val)) =ᵐ[μQ] U := by
    filter_upwards with q
    have hval : uExt (q.1,q.2.val) = U q := by
      dsimp only [uExt]
      rw [dif_pos q.2.property]
    exact hval
  have huExt_inc : MemLp
      (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
        uExt (q.1,q.2.val)) 2 μQ := (memLp_congr_ae huEq).mpr hUmem
  have huExt : MemLp uExt 2
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ) :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).mp huExt_inc
  have hrep : ∀ᵐ t ∂ν,
      (fun x => uExt (x,t.val)) =ᵐ[μD]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior W t : PParabolic.Space n → ℝ) := by
    filter_upwards [hUrep] with t ht
    filter_upwards [ht] with x hx
    have hval : uExt (x,t.val) = U (x,t) := by
      dsimp only [uExt]
      rw [dif_pos t.property]
    rw [hval]
    exact hx
  obtain ⟨ξdot,hξAC,hξder,hξLp',hξdotLp,hξdotScalar⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.compact_joint_test_C1_dirichlet_profile φ ξ hξscalar
  have hpair := backward_compact_joint_test_pairing hbt hderiv (Lp.memLp d)
    uExt huExt hrep φ (fun t => ξ t.val) hξLp'
      (Filter.Eventually.of_forall fun t => hξscalar t.val)
  have htrans := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_spaceTimeMeasure
    D.carrier b τ (fun y => uExt y *
      PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y)
  have huPairEq :
      (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
        uExt (q.1,q.2.val) * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative
          φ.val (q.1,q.2.val)) =ᵐ[μQ] fun q => U q *
            PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val (q.1,q.2.val) :=
    ae_of_all μQ fun q => by
      have hval : uExt (q.1,q.2.val) = U q := by
        dsimp only [uExt]
        rw [dif_pos q.2.property]
      change uExt (q.1,q.2.val) * _ = U q * _
      rw [hval]
  have hraw :
      (∫ y, uExt y * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y
        ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ) =
      ∫ q, U q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
        (q.1,q.2.val) ∂μQ := by
    calc
      _ = ∫ q, uExt (q.1,q.2.val) *
          PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
            (q.1,q.2.val) ∂μQ := htrans.symm
      _ = _ := integral_congr_ae huPairEq
  rw [hraw] at hpair
  exact hpair


private theorem backward_smooth_test_identity
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : PParabolic.GeneralReference.ReferenceDomain n} {b τ : ℝ}
    (hbt : b < τ) (hp2 : 2 < p.val)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (W : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
      D.geometry.1 D.geometry.2.2.1) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hderiv : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p D.geometry.1 D.geometry.2.2.1
      (PParabolic.old_energy_exponent_bridge hn hp2) W (fun t => d t))
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ)
    (G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → PParabolic.HilbertVec n)
    (hUrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior W t : PParabolic.Space n → ℝ))
    (hUmem : MemLp U 2
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (hGmem : MemLp G p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (hForward : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
        Integrable (fun x => inner ℝ (F (x,t)) (η.gradientLp x))
          (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
        Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
          (η.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
        d t η + (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
          (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) =
          ∫ x, inner ℝ (F (x,t)) (η.gradientLp x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier)
    (φ : PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo b τ)) :
    (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
      U q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
        (q.1,q.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) +
      (∫ q, inner ℝ (F q)
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (q.1,q.2.val))
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) =
      ∫ q, inner ℝ (PParabolic.Equation.pFlux p (G q))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (q.1,q.2.val))
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ := by
  classical
  let μQ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ
  let μD := PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let ξ : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 :=
    Classical.choose (PParabolic.FunctionSpaces.Internal.Evolution.exists_supported_smooth_joint_section hn p D.geometry.1
      D.geometry.2.2.1 φ.val φ.property.1 φ.property.2.1 φ.property.2.2)
  have hξscalar := (Classical.choose_spec
    (PParabolic.FunctionSpaces.Internal.Evolution.exists_supported_smooth_joint_section hn p D.geometry.1
      D.geometry.2.2.1 φ.val φ.property.1 φ.property.2.1 φ.property.2.2)).1
  have hξgradient := (Classical.choose_spec
    (PParabolic.FunctionSpaces.Internal.Evolution.exists_supported_smooth_joint_section hn p D.geometry.1
      D.geometry.2.2.1 φ.val φ.property.1 φ.property.2.1 φ.property.2.2)).2
  obtain ⟨ξdot,hξAC,hξder,hξLp,hξdotLp,hξdotScalar⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.compact_joint_test_C1_dirichlet_profile φ ξ hξscalar
  have hgrad : MemLp
      (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
        PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (q.1,q.2.val))
      p.q μQ := by
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D.carrier) :=
      isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Ioo b τ)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ) :=
      inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D.carrier).prod
        (volume.restrict (Ioo b τ))))
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff).mpr
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
      φ.property.1 φ.property.2.1 p.q
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ)
  have hFprod : Integrable
      (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
        inner ℝ (F q) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
          φ.val (q.1,q.2.val))) μQ :=
    PParabolic.Analysis.Internal.integrable_dual_inner p (Lp.memLp F) hgrad
  have hGprod : Integrable
      (fun q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ =>
        inner ℝ (PParabolic.Equation.pFlux p (G q))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (q.1,q.2.val))) μQ :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p
      hGmem hgrad
  obtain ⟨_, hFtime, hFub, _, _, _⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_fubini
      D.carrier b τ (fun q => inner ℝ (F q)
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
          (q.1,q.2.val))) hFprod
  obtain ⟨_, hGtime, hGub, _, _, _⟩ :=
    PParabolic.FunctionSpaces.Internal.BochnerFoundations.bochner_fubini
      D.carrier b τ (fun q => inner ℝ (PParabolic.Equation.pFlux p (G q))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
          (q.1,q.2.val))) hGprod
  have hEqTime : ∀ᵐ t ∂ν,
      d t (ξ t.val) +
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) ∂μD) =
        ∫ x, inner ℝ (F (x,t))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) ∂μD := by
    filter_upwards [hForward] with t ht
    have hgradξ : (ξ t.val).gradientLp =ᵐ[μD]
        (fun x => PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) := by
      have hslice (x : PParabolic.Space n) :
          PParabolic.FunctionSpaces.smoothSpatialGradient (fun y => φ.val (y,t.val)) x =
            PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val) :=
        PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
          (φ.property.1.differentiable (by norm_num) (x,t.val))
      filter_upwards [hξgradient t.val] with x hx
      exact hx.trans (hslice x)
    obtain ⟨_, _, heq⟩ := ht (ξ t.val)
    have hFae : (fun x => inner ℝ (F (x,t)) ((ξ t.val).gradientLp x)) =ᵐ[μD]
        fun x => inner ℝ (F (x,t))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) := by
      filter_upwards [hgradξ] with x hx
      rw [hx]
    have hGae : (fun x => inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
        ((ξ t.val).gradientLp x)) =ᵐ[μD]
        fun x => inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) := by
      filter_upwards [hgradξ] with x hx
      rw [hx]
    calc
      _ = d t (ξ t.val) + ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
          ((ξ t.val).gradientLp x) ∂μD := by rw [integral_congr_ae hGae]
      _ = ∫ x, inner ℝ (F (x,t)) ((ξ t.val).gradientLp x) ∂μD := heq
      _ = _ := integral_congr_ae hFae
  have hdi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b τ =>
      d t (ξ t.val)) ν :=
    PParabolic.FunctionSpaces.Internal.Evolution.integrable_dual_pairing_time p
      (Lp.memLp d) hξLp
  have hEqInt :
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time b τ, d t (ξ t.val) ∂ν) +
        (∫ t, ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) ∂μD ∂ν) =
        ∫ t, ∫ x, inner ℝ (F (x,t))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) ∂μD ∂ν := by
    calc
      _ = ∫ t, (d t (ξ t.val) + ∫ x,
          inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
            (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) ∂μD) ∂ν := by
          rw [integral_add hdi hGtime]
      _ = _ := integral_congr_ae hEqTime
  have hpair := backward_smooth_test_time_pairing hbt hp2 W d hderiv U
    (hUrep := hUrep) hUmem φ ξ hξscalar
  have hFubEq : ∫ t, ∫ x, inner ℝ (F (x,t))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) ∂μD ∂ν =
      ∫ q, inner ℝ (F q) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient
        φ.val (q.1,q.2.val)) ∂μQ := hFub.symm
  have hGubEq : ∫ t, ∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
      (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (x,t.val)) ∂μD ∂ν =
      ∫ q, inner ℝ (PParabolic.Equation.pFlux p (G q))
        (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val (q.1,q.2.val)) ∂μQ := hGub.symm
  rw [hFubEq, hGubEq] at hEqInt
  rw [hpair] at hEqInt
  linarith

private theorem backward_gradientLp_ofSupportedSmooth
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : PParabolic.GeneralReference.ReferenceDomain n}
    (φ : PParabolic.Space n → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D.carrier) :
    PParabolic.FunctionSpaces.DirichletSpace.gradientLp
      (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
        φ hφ hc hs) =
      (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p hφ hc).toLp
        (PParabolic.FunctionSpaces.smoothSpatialGradient φ) := by
  simp [PParabolic.FunctionSpaces.DirichletSpace.gradientLp,
    PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth,
    PParabolic.FunctionSpaces.DirichletSpace.fromClass,
    PParabolic.FunctionSpaces.Internal.supportedSmoothPair]


private theorem backward_finite_profile_gradient_energy
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : PParabolic.GeneralReference.ReferenceDomain n} (b τ : ℝ)
    (U : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (Φ : PParabolic.Space n × ℝ → ℝ)
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hcΦ : HasCompactSupport Φ)
    (Z : PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1)
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hU : U = hZ.toLp Z)
    (hZslice : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b τ,
      ∃ (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => Φ (x, t.val)))
        (hcψ : HasCompactSupport (fun x => Φ (x, t.val)))
        (hsψ : tsupport (fun x => Φ (x, t.val)) ⊆ D.carrier),
        Z t = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          (fun x => Φ (x, t.val)) hψ hcψ hsψ) :
    ENNReal.ofReal ‖U‖ ^ p.val =
      ∫⁻ z, ENNReal.ofReal
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Φ
          (z.1, z.2.val)‖ ^ p.val
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ := by
  let μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b τ
  let grad : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
      PParabolic.HilbertVec n := fun z =>
    PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient Φ (z.1, z.2.val)
  have hgrad : MemLp grad p.q μ := by
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D.carrier) :=
      isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict (Set.Ioo b τ)) :=
      isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
    let : IsFiniteMeasure
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ) :=
      inferInstanceAs (IsFiniteMeasure
        ((PParabolic.FunctionSpaces.spatialMeasure D.carrier).prod
          (volume.restrict (Set.Ioo b τ))))
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_testSpatialGradient
      hΦ hcΦ p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D.carrier b τ)
  let e : Lp (PParabolic.HilbertVec n) p.q μ ≃ₗᵢ[ℝ]
      Lp (Lp (PParabolic.HilbertVec n) p.q
        (PParabolic.FunctionSpaces.spatialMeasure D.carrier)) p.q ν :=
    Classical.choose
      (PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
        (D := D.carrier) D.geometry.2.2.1 b τ
        (E := PParabolic.HilbertVec n) p)
  have he := (Classical.choose_spec
    (PParabolic.FunctionSpaces.Internal.Evolution.exists_spaceTimeLp_equiv_iteratedLp
      (D := D.carrier) D.geometry.2.2.1 b τ
      (E := PParabolic.HilbertVec n) p)).1
  let timeGrad := PParabolic.FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry
    (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) b τ
  let G := e.symm.toLinearIsometry.comp timeGrad
  have hiter : timeGrad U = e (hgrad.toLp grad) := by
    apply Lp.ext
    have hTU := PParabolic.FunctionSpaces.Internal.Evolution.timeGradientLinearIsometry_ae
      (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1) b τ U
    have hE := he (hgrad.toLp grad)
    have hgradSections := PParabolic.FunctionSpaces.Internal.LocalEnergy.Caccioppoli.ae_spatial_sections
      (μ := PParabolic.FunctionSpaces.spatialMeasure D.carrier) (ν := ν)
      hgrad.coeFn_toLp
    have hUae : ∀ᵐ t ∂ν, U t = Z t := by
      filter_upwards [hZ.coeFn_toLp] with t ht
      rw [hU]
      exact ht
    filter_upwards [hTU, hE, hUae, hgradSections] with t hTUt hEt hUt hgradt
    obtain ⟨hψ, hcψ, hsψ, hZt⟩ := hZslice t
    have hgradientLp := backward_gradientLp_ofSupportedSmooth
      hn p (fun x => Φ (x, t.val)) hψ hcψ hsψ
    have hsliceAE :
        ((PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          (fun x => Φ (x, t.val)) hψ hcψ hsψ).gradientLp :
          PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[
            PParabolic.FunctionSpaces.spatialMeasure D.carrier]
          PParabolic.FunctionSpaces.smoothSpatialGradient
            (fun x => Φ (x, t.val)) := by
      rw [hgradientLp]
      exact (PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient
        (D := D.carrier) p hψ hcψ).coeFn_toLp
    apply Lp.ext
    filter_upwards [hEt, hsliceAE, hgradt] with x hEx hslice hgradx
    calc
      timeGrad U t x = (U t).gradientLp x := by rw [hTUt]
      _ = (Z t).gradientLp x := by rw [hUt]
      _ = (PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
        (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
        (fun x => Φ (x, t.val)) hψ hcψ hsψ).gradientLp x := by rw [hZt]
      _ = PParabolic.FunctionSpaces.smoothSpatialGradient
        (fun x => Φ (x, t.val)) x := hslice
      _ = grad (x, t) := by
        dsimp [grad]
        exact PParabolic.Regularity.Internal.LocalEnergy.Power.smoothSpatialGradient_slice
          (hΦ.differentiable (by simp) (x, t.val))
      _ = (hgrad.toLp grad) (x, t) := hgradx.symm
      _ = (e (hgrad.toLp grad) t) x := by
        simpa only [e] using hEx.symm
  have hsections : (G U : Lp (PParabolic.HilbertVec n) p.q μ) = hgrad.toLp grad := by
    apply e.injective
    change e (e.symm (timeGrad U)) = e (hgrad.toLp grad)
    rw [e.apply_symm_apply]
    exact hiter
  have hnorm : ‖U‖ = ‖hgrad.toLp grad‖ := by
    rw [← G.norm_map U, hsections]
  have hInt : Integrable (fun z => ‖grad z‖ ^ p.val) μ := by
    have hr := hgrad.norm_rpow (ENNReal.ofReal_pos.mpr p.pos).ne'
      ENNReal.ofReal_ne_top
    exact memLp_one_iff_integrable.mp (by
      simpa only [PParabolic.Exponent.q_toReal] using hr)
  calc
    ENNReal.ofReal ‖U‖ ^ p.val = ENNReal.ofReal (‖U‖ ^ p.val) := by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg U) p.pos.le]
    _ = ENNReal.ofReal (‖hgrad.toLp grad‖ ^ p.val) := by rw [hnorm]
    _ = ENNReal.ofReal
        (∫ z, ‖(hgrad.toLp grad : _ → _) z‖ ^ p.val ∂μ) := by
      rw [PParabolic.Analysis.Internal.lp_norm_rpow_integral p (hgrad.toLp grad)]
    _ = ENNReal.ofReal (∫ z, ‖grad z‖ ^ p.val ∂μ) := by
      congr 1
      exact integral_congr_ae (hgrad.coeFn_toLp.fun_comp fun v => ‖v‖ ^ p.val)
    _ = ∫⁻ z, ENNReal.ofReal (‖grad z‖ ^ p.val) ∂μ :=
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt
        (Filter.Eventually.of_forall fun z => by positivity)
    _ = ∫⁻ z, ENNReal.ofReal ‖grad z‖ ^ p.val ∂μ := by
      congr 1
      funext z
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (grad z)) p.pos.le]


private theorem backward_smooth_test_unit_bound
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {D : PParabolic.GeneralReference.ReferenceDomain n} {b τ : ℝ}
    (hbt : b < τ) (hp2 : 2 < p.val)
    (W : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
      D.geometry.1 D.geometry.2.2.1) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hderiv : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p D.geometry.1 D.geometry.2.2.1
      (PParabolic.old_energy_exponent_bridge hn hp2) W (fun t => d t))
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ)
    (hUrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior W t : PParabolic.Space n → ℝ))
    (hUmem : MemLp U 2
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (ψ : {f : PParabolic.Space n × ℝ → ℝ //
      ContDiff ℝ (∞ : ℕ∞ω) f ∧ HasCompactSupport f ∧
        tsupport f ⊆ D.carrier ×ˢ Ioo b τ ∧
        (∫⁻ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
          ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient f
            (q.1,q.2.val)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) ≤ 1}) :
    ENNReal.ofReal |∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
      U q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val
        (q.1,q.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ| ≤
      ENNReal.ofReal ‖d‖ := by
  let φ : PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo b τ) :=
    ⟨ψ.val, ψ.property.1, ψ.property.2.1, ψ.property.2.2.1⟩
  let ξ : ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1 :=
    Classical.choose (PParabolic.FunctionSpaces.Internal.Evolution.exists_supported_smooth_joint_section hn p D.geometry.1
      D.geometry.2.2.1 ψ.val ψ.property.1 ψ.property.2.1 ψ.property.2.2.1)
  have hξscalar := (Classical.choose_spec
    (PParabolic.FunctionSpaces.Internal.Evolution.exists_supported_smooth_joint_section hn p D.geometry.1
      D.geometry.2.2.1 ψ.val ψ.property.1 ψ.property.2.1 ψ.property.2.2.1)).1
  obtain ⟨ξdot,hξAC,hξder,hξLp,hξdotLp,hξdotScalar⟩ :=
    PParabolic.FunctionSpaces.Internal.Evolution.compact_joint_test_C1_dirichlet_profile φ ξ hξscalar
  have hpair := backward_smooth_test_time_pairing hbt hp2 W d hderiv U
    (hUrep := hUrep) hUmem φ ξ hξscalar
  have hξslice : ∀ t : PParabolic.FunctionSpaces.Evolution.Time b τ,
      ∃ (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => ψ.val (x, t.val)))
        (hcψ : HasCompactSupport (fun x => ψ.val (x, t.val)))
        (hsψ : tsupport (fun x => ψ.val (x, t.val)) ⊆ D.carrier),
        ξ t.val = PParabolic.FunctionSpaces.DirichletSpace.ofSupportedSmooth
          (hn := hn) (p := p) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
          (fun x => ψ.val (x, t.val)) hψ hcψ hsψ := by
    intro t
    have hψ : ContDiff ℝ (⊤ : ℕ∞) (fun x => ψ.val (x, t.val)) :=
      ψ.property.1.comp (contDiff_id.prodMk contDiff_const)
    have hcψ : HasCompactSupport (fun x => ψ.val (x, t.val)) :=
      HasCompactSupport.of_support_subset_isCompact
        (ψ.property.2.1.isCompact.image continuous_fst)
        (by
          intro x hx
          change ψ.val (x, t.val) ≠ 0 at hx
          exact ⟨(x, t.val), subset_tsupport ψ.val hx, rfl⟩)
    have hsψ : tsupport (fun x => ψ.val (x, t.val)) ⊆ D.carrier := by
      intro x hx
      have hK : IsCompact (Prod.fst '' tsupport ψ.val) :=
        ψ.property.2.1.isCompact.image continuous_fst
      have hsupp : Function.support (fun x => ψ.val (x, t.val)) ⊆
          Prod.fst '' tsupport ψ.val := by
        intro y hy
        change ψ.val (y, t.val) ≠ 0 at hy
        exact ⟨(y, t.val), subset_tsupport ψ.val hy, rfl⟩
      have hts : tsupport (fun x => ψ.val (x, t.val)) ⊆
          Prod.fst '' tsupport ψ.val := by
        intro y hy
        obtain ⟨z, hz, hzy⟩ := closure_minimal hsupp hK.isClosed hy
        exact ⟨z, hz, hzy⟩
      obtain ⟨z, hz, hzy⟩ := hts hx
      have hzD := (ψ.property.2.2.1 hz).1
      rw [hzy] at hzD
      exact hzD
    refine ⟨hψ, hcψ, hsψ, ?_⟩
    apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
      (D := D.carrier) (ho := D.geometry.1) (hb := D.geometry.2.2.1)
    apply Lp.ext
    filter_upwards [hξscalar t,
      PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.ofSupportedSmooth_value_ae
        (fun x => ψ.val (x, t.val)) hψ hcψ hsψ] with x hξ hx
    exact hξ.trans hx.symm
  let P := hξLp.toLp
    (fun t : PParabolic.FunctionSpaces.Evolution.Time b τ => ξ t.val)
  have hEnergy := backward_finite_profile_gradient_energy
    (hn := hn) (p := p) (D := D) b τ P ψ.val ψ.property.1 ψ.property.2.1
    (fun t => ξ t.val) hξLp rfl hξslice
  have hpow : ‖P‖ ^ p.val ≤ 1 := by
    apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).mp
    simpa only [← ENNReal.ofReal_one] using (calc
      ENNReal.ofReal (‖P‖ ^ p.val) = ENNReal.ofReal ‖P‖ ^ p.val := by
        rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg P) p.pos.le]
      _ = ∫⁻ q, ENNReal.ofReal
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ.val
            (q.1,q.2.val)‖ ^ p.val
          ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ := hEnergy
      _ ≤ 1 := ψ.property.2.2.2)
  have hPnorm : ‖P‖ ≤ 1 := by
    by_contra hnot
    have hgt : 1 < ‖P‖ := lt_of_not_ge hnot
    have hpowgt : 1 < ‖P‖ ^ p.val := Real.one_lt_rpow hgt p.pos
    exact (not_lt_of_ge hpow) hpowgt
  let L := backwardDerivativeFunctional hn p D b τ d
  have hLnorm : ‖L‖ ≤ ‖d‖ := backward_derivative_functional_norm_le hn p D b τ d
  have hLbound : |L P| ≤ ‖d‖ := by
    calc
      _ = ‖L P‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L‖ * ‖P‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖d‖ := by
        calc
          ‖L‖ * ‖P‖ ≤ ‖d‖ * ‖P‖ :=
            mul_le_mul_of_nonneg_right hLnorm (norm_nonneg P)
          _ ≤ ‖d‖ := mul_le_of_le_one_right (norm_nonneg d) hPnorm
  have hLapply : L P =
      -(∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
        U q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val
          (q.1,q.2.val)
        ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) := by
    have hξapply := backward_derivative_functional_apply hn p D b τ d
      P
    calc
      L P = ∫ t, d t (P t) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ := hξapply
      _ = ∫ t, d t (ξ t.val) ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ := by
        apply integral_congr_ae
        filter_upwards [hξLp.coeFn_toLp] with t ht
        exact congrArg (fun v => d t v) ht
      _ = _ := hpair
  have hI : (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
      U q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative ψ.val
        (q.1,q.2.val)
      ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) = -L P := by
    linarith [hLapply]
  apply ENNReal.ofReal_le_ofReal
  rw [hI, abs_neg]
  exact hLbound


/-- from the exact premises, produce one shared forward tuple, its signed compact-test identity, the
derivative functional with its norm bound, and the normalized smooth-test supremum estimate. -/
theorem backward_smooth_testing_membership
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n)
    (b τ : ℝ) (hbt : b < τ)
    (F : Lp (PParabolic.HilbertVec n) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ))
    (h : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (W : PParabolic.FunctionSpaces.Evolution.HPath D.carrier b τ)
    (z : Lp (PParabolic.FunctionSpaces.DirichletSpace hn p
      D.geometry.1 D.geometry.2.2.1) p.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (d : Lp (PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
      D.geometry.1 D.geometry.2.2.1) p.dual.q
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b τ))
    (hvalue : (fun t => PParabolic.FunctionSpaces.DirichletSpace.toValueContinuousLinearMap
        (PParabolic.old_energy_exponent_bridge hn hp2) (z t)) =ᵐ[
          PParabolic.FunctionSpaces.Evolution.timeMeasure b τ] W.interior)
    (hderiv : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative
      hn p D.geometry.1 D.geometry.2.2.1
      (PParabolic.old_energy_exponent_bridge hn hp2) W (fun t => d t))
    (hinit : W (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = h)
    (hflux : d = PParabolic.Equation.Internal.fluxFunctionalMap hn p
        D.geometry.1 D.geometry.2.2.1 b τ F -
      PParabolic.Equation.Internal.fluxFunctionalMap hn p
        D.geometry.1 D.geometry.2.2.1 b τ
        (PParabolic.Equation.Internal.pFluxLp p
          (PParabolic.Equation.Internal.timeSliceGradientMap hn p
            D.geometry.1 D.geometry.2.2.1 b τ z))) :
    PParabolic.Existence.Internal.Replacement.IsForwardFluxSolution
        hn p hp2 D b τ hbt F h W z d ∧
      ∃ U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ → ℝ,
        ∃ G : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ →
          PParabolic.HilbertVec n,
        PParabolic.FunctionSpaces.Evolution.AreJointRepresentatives
          hn p D.geometry.1 D.geometry.2.2.1 W (fun t => z t) U G ∧
        MemLp U 2 (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) ∧
        MemLp G p.q (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
          ∀ η : PParabolic.FunctionSpaces.DirichletSpace hn p D.geometry.1 D.geometry.2.2.1,
            Integrable (fun x => inner ℝ (F (x,t)) (η.gradientLp x))
              (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
            Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
              (η.gradientLp x)) (PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
            d t η + (∫ x, inner ℝ (PParabolic.Equation.pFlux p (G (x,t)))
              (η.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) =
              ∫ x, inner ℝ (F (x,t)) (η.gradientLp x)
                ∂PParabolic.FunctionSpaces.spatialMeasure D.carrier) ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule (D.carrier ×ˢ Ioo b τ),
          (∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
            U q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
              (q.1,q.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) +
            (∫ q, inner ℝ (F q)
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
                (q.1,q.2.val))
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) =
            ∫ q, inner ℝ (PParabolic.Equation.pFlux p (G q))
              (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val
                (q.1,q.2.val))
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) ∧
        ‖backwardDerivativeFunctional hn p D b τ d‖ ≤ ‖d‖ ∧
        (⨆ φ : {ψ : PParabolic.Space n × ℝ → ℝ //
          ContDiff ℝ (∞ : ℕ∞ω) ψ ∧ HasCompactSupport ψ ∧
            tsupport ψ ⊆ D.carrier ×ˢ Ioo b τ ∧
            (∫⁻ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
              ENNReal.ofReal ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient ψ
                (q.1,q.2.val)‖ ^ p.val
              ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ) ≤ 1},
          ENNReal.ofReal |∫ q : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b τ,
            U q * PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val
              (q.1,q.2.val)
            ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D.carrier b τ|) ≤
          ENNReal.ofReal ‖d‖ := by
  obtain ⟨hforward,U,G,hJoint,hUmem,hGmem,hForward⟩ :=
    PParabolic.Existence.Internal.Replacement.exists_forward_flux_joint_fields hn p hp2 D b τ hbt
      F h W z d hvalue hderiv hinit hflux
  have hDnorm : ‖backwardDerivativeFunctional hn p D b τ d‖ ≤ ‖d‖ :=
    backward_derivative_functional_norm_le hn p D b τ d
  have hUrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b τ,
      (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        (PParabolic.FunctionSpaces.Evolution.HPath.interior W t : PParabolic.Space n → ℝ) := by
    filter_upwards [hJoint.2.2] with t ht
    exact ht.1
  refine ⟨hforward,U,G,hJoint,hUmem,hGmem,hForward,?_,hDnorm,?_⟩
  · intro φ
    exact backward_smooth_test_identity hbt hp2 F W d hderiv U G
      hUrep hUmem hGmem hForward φ
  · refine iSup_le fun ψ => ?_
    exact backward_smooth_test_unit_bound hbt hp2 W d hderiv U
      hUrep hUmem ψ


end PParabolic.Existence.Internal.Replacement
end
