/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import PParabolic.Analysis.ConjugateExponent
import PParabolic.Analysis.MinimizingSequence
public import PParabolic.Elliptic.Dirichlet.AffineLoad
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Elliptic.IsPHarmonic
public import PParabolic.Existence.Rothe.Variational.StepFunctional
public import PParabolic.FunctionSpaces.Sobolev.SobolevLinear

/-! Variational solutions and harmonic comparison for affine Dirichlet data. -/

@[expose] public section
noncomputable section

namespace PParabolic.Elliptic.Internal.Comparison

section
open Filter MeasureTheory
open scoped ContDiff


set_option linter.style.haveILetI false in
/-- The theorem supplies a real-valued power functional on the actual Dirichlet
space, using the physical gradient lift of `g`, the library gradient isometry,
and the scalar load `f ∫_D v`. For every Dirichlet element `z`, there is a
matching affine `W1pFunction` with datum `g`, whose value and weak gradient
are the sums of the datum and Dirichlet components. -/
theorem exists_affine_dirichlet_functional {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ ∞ g) (f : ℝ) :
    ∃ a : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D),
    ∃ Lf : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →L[ℝ] ℝ,
    ∃ J : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb → ℝ,
      (∀ z, Lf z = f * ∫ x in D,
        PParabolic.FunctionSpaces.DirichletSpace.scalarLp z x) ∧
      (∀ z, J z =
        ‖a + PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry z‖ ^ p.val /
            p.val - Lf z) ∧
      (∀ᵐ x ∂volume.restrict D,
        a x = PParabolic.HilbertVec.ofVec
          (fun i => fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      (∀ z : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
        ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q,
          PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧
          b.toFun =ᵐ[volume.restrict D]
            (fun x => g x + PParabolic.FunctionSpaces.DirichletSpace.scalarLp z x) ∧
          (fun x => PParabolic.HilbertVec.ofVec (b.grad x)) =ᵐ[volume.restrict D]
            (fun x => (a +
              PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry z) x)) := by
  letI c_e2a_functional_finiteMeasure : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  obtain ⟨u, hu, hgrad_u⟩ :=
    PParabolic.Elliptic.Internal.Comparison.exists_smooth_lifting_w1p p hD hDb g hg
  let X := PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb
  let G : X →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry
  have hGu : MemLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x)) p.q
      (volume.restrict D) := MemLp.of_eval_piLp u.gradMemLp
  let a : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) :=
    hGu.toLp (fun x => PParabolic.HilbertVec.ofVec (u.grad x))
  let Q : X →L[ℝ] Lp ℝ p.q (volume.restrict D) :=
    ⟨PParabolic.FunctionSpaces.DirichletSpace.scalarLpLinear,
      PParabolic.FunctionSpaces.DirichletSpace.continuous_scalarLp⟩
  letI c_e2a_functional_holderConjugate : ENNReal.HolderConjugate p.dual.q p.q :=
    p.holder_conjugate.symm
  have h1 : MemLp (fun _ : PParabolic.Space n => (1 : ℝ)) p.dual.q
      (volume.restrict D) := memLp_const 1
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing
    (volume.restrict D) p.dual.q p.q
  let L0 : X →L[ℝ] ℝ :=
    (P (h1.toLp (fun _ => (1 : ℝ)))).comp Q
  let Lf : X →L[ℝ] ℝ := f • L0
  let J : X → ℝ := fun z => ‖a + G z‖ ^ p.val / p.val - Lf z
  have hL0 (z : X) : L0 z = ∫ x in D, z.scalarLp x := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [h1.coeFn_toLp] with x hx
    change h1.toLp _ x * (Q z) x = z.scalarLp x
    rw [hx, one_mul]
    rfl
  have hLf (z : X) : Lf z = f * ∫ x in D, z.scalarLp x := by
    change (f • L0) z = f * ∫ x in D, z.scalarLp x
    rw [smul_apply, smul_eq_mul, hL0]
  have ha : (fun x => a x) =ᵐ[volume.restrict D]
      (fun x => PParabolic.HilbertVec.ofVec
        (fun i => fderiv ℝ g x (PParabolic.FunctionSpaces.Internal.basisVec i))) := by
    filter_upwards [hGu.coeFn_toLp] with x hx
    change hGu.toLp _ x = _
    rw [hx, hgrad_u]
  refine ⟨a, Lf, J, ?_⟩
  refine ⟨hLf, ?_, ?_, ?_⟩
  · intro z
    rfl
  · exact ha
  · intro z
    obtain ⟨w, hwv, hwg⟩ := z.toClass.property
    let b : PParabolic.FunctionSpaces.W1pFunction D p.q := {
      toFun := fun x => u.toFun x + w.toW1pFunction.toFun x
      grad := fun x i => u.grad x i + w.toW1pFunction.grad x i
      memLp := u.memLp.add w.toW1pFunction.memLp
      gradMemLp := fun i => (u.gradMemLp i).add (w.toW1pFunction.gradMemLp i)
      hasWeakGradient := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp
        hD p u.memLp w.toW1pFunction.memLp u.gradMemLp w.toW1pFunction.gradMemLp
        u.hasWeakGradient w.toW1pFunction.hasWeakGradient
    }
    have hwval : (fun x => z.scalarLp x) =ᵐ[volume.restrict D]
        w.toW1pFunction.toFun := by
      simpa [PParabolic.FunctionSpaces.DirichletSpace.scalarLp] using hwv
    have hwgrad : (fun x => (G z) x) =ᵐ[volume.restrict D]
        (fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) := by
      change (fun x => z.toClass.val.snd x) =ᵐ[volume.restrict D]
        (fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x))
      exact hwg
    have htrace :
        PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b := by
      refine ⟨w, ?_⟩
      exact Eventually.of_forall fun x => by
        change u.toFun x + w.toW1pFunction.toFun x =
          g x + w.toW1pFunction.toFun x
        rw [hu]
    have hvalue : b.toFun =ᵐ[volume.restrict D]
        (fun x => g x + z.scalarLp x) := by
      filter_upwards [hwval] with x hx
      change u.toFun x + w.toW1pFunction.toFun x = g x + z.scalarLp x
      rw [hu, hx]
    have hgradient : (fun x => PParabolic.HilbertVec.ofVec (b.grad x)) =ᵐ[
        volume.restrict D] (fun x => (a + G z) x) := by
      filter_upwards [Lp.coeFn_add a (G z), hGu.coeFn_toLp, hwgrad] with
        x hx ha_x hg_x
      rw [hx, Pi.add_apply, ha_x, hg_x]
      rfl
    exact ⟨b, htrace, hvalue, hgradient⟩

end

section
open Filter MeasureTheory
open scoped ContDiff Topology


set_option linter.style.haveILetI false in
/-- For the fixed affine functional on the actual Dirichlet space, produce a
minimizer and the affine `W1pFunction` witness associated with that element. -/
theorem exists_affine_dirichlet_minimizer {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDb : Bornology.IsBounded D)
    (g : PParabolic.Space n → ℝ) (hg : ContDiff ℝ ∞ g) (f : ℝ) :
    ∃ a : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D),
    ∃ Lf : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb →L[ℝ] ℝ,
    ∃ J : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb → ℝ,
      (∀ z, Lf z = f * ∫ x in D,
        PParabolic.FunctionSpaces.DirichletSpace.scalarLp z x) ∧
      (∀ z, J z =
        ‖a + PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry z‖ ^ p.val /
          p.val - Lf z) ∧
      (∀ᵐ x ∂volume.restrict D,
        a x = PParabolic.HilbertVec.ofVec
          (fun i => fderiv ℝ g x
            (PParabolic.FunctionSpaces.Internal.basisVec i))) ∧
      ∃ z : PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb,
        (∀ w, J z ≤ J w) ∧
        ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q,
          PParabolic.Elliptic.Internal.Comparison.HasAffineTrace p D g b ∧
          b.toFun =ᵐ[volume.restrict D]
            (fun x => g x +
              PParabolic.FunctionSpaces.DirichletSpace.scalarLp z x) ∧
          (fun x => PParabolic.HilbertVec.ofVec (b.grad x)) =ᵐ[volume.restrict D]
            (fun x =>
              (a + PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry z) x) := by
  have _hp_pos : 0 < p.val := lt_trans zero_lt_two hp
  have _hpn : p.val < (n : ℝ) := hpn
  obtain ⟨a, Lf, J, hLf, hJ, ha, hb⟩ :=
    PParabolic.Elliptic.Internal.Comparison.exists_affine_dirichlet_functional hn p hD hDb g hg f
  let X := PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb
  let G : X →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry
  letI c_e2a_minimize_completeSpace : CompleteSpace X :=
    PParabolic.FunctionSpaces.DirichletSpace.instCompleteSpace
  obtain ⟨z, hz⟩ := PParabolic.Elliptic.Internal.Comparison.exists_affine_power_minimizer p D G a Lf
  obtain ⟨b, hbTrace, hbValue, hbGradient⟩ := hb z
  refine ⟨a, Lf, J, hLf, hJ, ha, z, ?_, b, hbTrace, ?_, ?_⟩
  · intro w
    rw [hJ z, hJ w]
    exact hz w
  · exact hbValue
  · exact hbGradient

end

section
set_option linter.style.haveILetI false
open MeasureTheory
open Set
open scoped ContDiff Topology


/-- A continuous representative of a
zero-load affine Sobolev solution is elliptic p-harmonic, as are all of its
constant translates.  The displayed gradient is one physical-coordinate
witness for every translate and has Hilbert-valued local `MemLp` bounds. -/
theorem is_p_harmonic_add_const_of_affine_zero_load {n : ℕ} (p : PParabolic.Exponent)
    {V : Set (PParabolic.Space n)} (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (g : PParabolic.Space n → ℝ)
    (b : PParabolic.FunctionSpaces.W1pFunction V p.q)
    (hb : PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p V g 0 b)
    (h : PParabolic.Space n → ℝ) (hh : ContinuousOn h V)
    (hrep : h =ᵐ[volume.restrict V] b.toFun) :
    PParabolic.Elliptic.IsPHarmonic p V hV h ∧
      (∀ δ : ℝ, PParabolic.Elliptic.IsPHarmonic p V hV (fun x => h x - δ)) ∧
      ∃ G : PParabolic.Space n → PParabolic.Space n,
        G = b.grad ∧
        (∀ δ : ℝ, ∀ K : Set (PParabolic.Space n), IsCompact K → K ⊆ V →
          MemLp (fun x => h x - δ) p.q (volume.restrict K) ∧
            MemLp (fun x => PParabolic.HilbertVec.ofVec (G x)) p.q
              (volume.restrict K)) ∧
        (∀ δ : ℝ, PParabolic.FunctionSpaces.HasWeakGradientOn V
          (fun x => h x - δ) G) ∧
        (∀ φ : PParabolic.Space n → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ V →
          (∫ x in V,
            inner ℝ (PParabolic.Equation.pFlux p
              (PParabolic.HilbertVec.ofVec (G x)))
              (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) = 0) := by
  haveI cE2aHarmonicTestFiniteMeasure : IsFiniteMeasure (volume.restrict V) :=
    isFiniteMeasure_restrict.mpr hVb.measure_lt_top.ne
  have hmem : MemLp h p.q (volume.restrict V) := by
    exact (memLp_congr_ae hrep.symm).mp b.memLp
  have hweak : PParabolic.FunctionSpaces.HasWeakGradientOn V h b.grad :=
    PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae
      (hu := b.hasWeakGradient) hrep.symm (fun _ => by filter_upwards with x; rfl)
  have hshiftWeak : ∀ δ : ℝ,
      PParabolic.FunctionSpaces.HasWeakGradientOn V
        (fun x => h x - δ) b.grad := by
    intro δ
    have hconstWeak : PParabolic.FunctionSpaces.HasWeakGradientOn V
        (fun _ : PParabolic.Space n => -δ) (fun _ _ => 0) := by
      have hwhole : PParabolic.FunctionSpaces.HasWeakGradientOn Set.univ
          (fun _ : PParabolic.Space n => -δ)
          (fun x i => (fderiv ℝ (fun _ : PParabolic.Space n => -δ) x)
            (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
        intro i
        exact PParabolic.FunctionSpaces.Internal.HasWeakPartialDerivOn.of_contDiff_univ
          (i := i) (contDiff_const : ContDiff ℝ 1
            (fun _ : PParabolic.Space n => -δ))
      have hrestrict :=
        PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono
          (subset_univ V) hwhole
      simpa only [fderiv_const_apply, zero_apply] using hrestrict
    have hsum := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp
      hV p hmem (memLp_const (-δ)) b.gradMemLp
      (fun _ => (MemLp.zero : MemLp (fun _ : PParabolic.Space n => (0 : ℝ))
        p.q (volume.restrict V))) hweak hconstWeak
    simpa [sub_eq_add_neg] using hsum
  have hflux : ∀ φ : PParabolic.Space n → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ V →
      (∫ x in V,
        inner ℝ (PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec (b.grad x)))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) = 0 := by
    intro φ hφ hc hs
    obtain ⟨T, hTfun, hTgrad⟩ :=
      PParabolic.Elliptic.Internal.Comparison.exists_w10p_compact_smooth_comp
        p hV hVb b (fun _ => (1 : ℝ)) contDiff_const
        0 (by intro t; simp) φ hφ hc hs
    have htest := hb.2 T
    have htest' :
        (∫ x in V,
          inner ℝ (PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec (b.grad x)))
            (PParabolic.HilbertVec.ofVec (T.grad x))) = 0 := by
      simpa [hTfun, hTgrad] using htest
    calc
      (∫ x in V,
        inner ℝ (PParabolic.Equation.pFlux p
          (PParabolic.HilbertVec.ofVec (b.grad x)))
          (PParabolic.FunctionSpaces.smoothSpatialGradient φ x)) =
        (∫ x in V,
          inner ℝ (PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec (b.grad x)))
            (PParabolic.HilbertVec.ofVec (T.grad x))) := by
              apply setIntegral_congr_fun hV.measurableSet
              intro x hx
              simp [PParabolic.FunctionSpaces.smoothSpatialGradient, hTgrad]
      _ = 0 := htest'
  have hlocal : ∀ δ : ℝ, ∀ K : Set (PParabolic.Space n),
      IsCompact K → K ⊆ V →
      MemLp (fun x => h x - δ) p.q (volume.restrict K) ∧
        MemLp (fun x => PParabolic.HilbertVec.ofVec (b.grad x)) p.q
          (volume.restrict K) := by
    intro δ K hK hKV
    have hVK : volume.restrict K ≤ volume.restrict V :=
      Measure.restrict_mono hKV le_rfl
    have hshiftMem : MemLp (fun x => h x - δ) p.q (volume.restrict V) := by
      change MemLp (h - fun _ : PParabolic.Space n => δ) p.q (volume.restrict V)
      exact hmem.sub (memLp_const δ)
    have hvalueK := hshiftMem.mono_measure hVK
    have hgradK : MemLp (fun x => PParabolic.HilbertVec.ofVec (b.grad x))
        p.q (volume.restrict K) := by
      apply MemLp.of_eval_piLp
      intro i
      simpa using (b.gradMemLp i).mono_measure hVK
    exact ⟨hvalueK, hgradK⟩
  have hph : ∀ δ : ℝ,
      PParabolic.Elliptic.IsPHarmonic p V hV (fun x => h x - δ) := by
    intro δ
    refine ⟨hh.sub continuousOn_const, b.grad, ?_, hshiftWeak δ, ?_⟩
    · intro K hK hKV
      exact hlocal δ K hK hKV
    · simpa only [PParabolic.FunctionSpaces.smoothSpatialGradient] using hflux
  have hph0 : PParabolic.Elliptic.IsPHarmonic p V hV h := by
    simpa using hph 0
  refine ⟨hph0, hph, b.grad, rfl, hlocal, hshiftWeak, ?_⟩
  intro φ hφ hc hs
  simpa using hflux φ hφ hc hs

end

section
open MeasureTheory
open scoped ContDiff


/-- The affine minimizer supplies one `W1pFunction` whose trace and physical
flux equation use the same datum and load. -/
theorem exists_has_affine_constant_load {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 < p.val) (hpn : p.val < (n : ℝ))
    {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (hDb : Bornology.IsBounded D) (g : PParabolic.Space n → ℝ)
    (hg : ContDiff ℝ ∞ g) (f : ℝ) :
    ∃ b : PParabolic.FunctionSpaces.W1pFunction D p.q,
      PParabolic.Elliptic.Internal.Comparison.HasAffineConstantLoad p D g f b := by
  obtain ⟨a, Lf, J, hLf, hJ, _, z, hmin, b, htrace, _, hgradient⟩ :=
    PParabolic.Elliptic.Internal.Comparison.exists_affine_dirichlet_minimizer hn p hp hpn hD hDb g hg f
  let X := PParabolic.FunctionSpaces.DirichletSpace hn p hD hDb
  let G : X →ₗᵢ[ℝ]
      Lp (PParabolic.HilbertVec n) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry
  have hmin' (w : X) :
      ‖a + G z‖ ^ p.val / p.val - Lf z ≤
        ‖a + G w‖ ^ p.val / p.val - Lf w := by
    rw [← hJ z, ← hJ w]
    exact hmin w
  refine ⟨b, htrace, ?_⟩
  intro φ
  have hGφ : MemLp
      (fun x => PParabolic.HilbertVec.ofVec (φ.grad x)) p.q
      (volume.restrict D) := MemLp.of_eval_piLp φ.gradMemLp
  let c : PParabolic.FunctionSpaces.ZeroTraceClass p hD :=
    ⟨WithLp.toLp p.q
      (φ.memLp.toLp φ.toFun,
        hGφ.toLp (fun x => PParabolic.HilbertVec.ofVec (φ.grad x))),
      ⟨φ, φ.memLp.coeFn_toLp, hGφ.coeFn_toLp⟩⟩
  let w : X :=
    PParabolic.FunctionSpaces.DirichletSpace.fromClass
      (hn := hn) (hb := hDb) c
  have hwv : (fun x => w.scalarLp x) =ᵐ[volume.restrict D] φ.toFun :=
    φ.memLp.coeFn_toLp
  have hwg : (fun x => (G w) x) =ᵐ[volume.restrict D]
      (fun x => PParabolic.HilbertVec.ofVec (φ.grad x)) :=
    hGφ.coeFn_toLp
  have heq :=
    PParabolic.Elliptic.Internal.Comparison.affine_power_minimizer_equation
      p D G a Lf z hmin' w
  rw [hLf w] at heq
  have hleft :
      (∫ x in D,
        inner ℝ (PParabolic.Equation.pFlux p ((a + G z) x)) ((G w) x)) =
      ∫ x in D,
        inner ℝ
          (PParabolic.Equation.pFlux p
            (PParabolic.HilbertVec.ofVec (b.grad x)))
          (PParabolic.HilbertVec.ofVec (φ.grad x)) := by
    apply integral_congr_ae
    filter_upwards [hgradient.symm, hwg] with x hx hy
    rw [hx, hy]
  rw [hleft, integral_congr_ae hwv] at heq
  exact heq

end
end PParabolic.Elliptic.Internal.Comparison

end
