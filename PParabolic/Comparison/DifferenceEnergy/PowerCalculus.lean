/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.Basic.Definitions
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClasses
public import PParabolic.Equation.Operator.ShiftedCoercivity
public import PParabolic.Analysis.ConjugateExponent
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.MeasureTheory.Function.L2Space
public import PParabolic.Comparison.DifferenceEnergy.MixedFlux
public import PParabolic.Existence.CauchyDirichlet.EnergyPrerequisites.Necessity.DifferenceEnergy.RawProfiles
public import PParabolic.Comparison.DifferenceEnergy.ZeroTraceL2
public import PParabolic.Comparison.DifferenceEnergy.CompactCaps
public import PParabolic.Comparison.DifferenceEnergy.TimePower
public import PParabolic.Equation.Operator.SharpCoercivity
public import PParabolic.Existence.Rothe.Variational.EnergyCalculus
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology

namespace Wiener.Necessity

/-- Assuming the energy bounds `hu` and `hv`, boundedness `hbounded`, and the
power condition `hell`, the cutoff powered difference gradient is integrable. -/
theorem _root_.PParabolic.Comparison.Internal.Necessity.difference_power_gradient_integrable (p : PParabolic.Exponent)
    (n : ℕ) (D : Set (PParabolic.Space n)) (b T : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ v y-u y ∧ v y-u y ≤ M)
    (ell : ℝ) (hell : 2 ≤ ell)
    (eta : ℝ → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta) (hc : HasCompactSupport eta) :
    Integrable (fun y : PParabolic.Space n × ℝ => eta y.2 *
        ‖((ell+p.val-2)/p.val * (v y-u y)^((ell+p.val-2)/p.val-1)) •
          (Gv y-Gu y)‖^p.val) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T
  let r := (ell+p.val-2)/p.val
  have hr : 1 ≤ r := (le_div_iff₀ p.pos).mpr (by linarith)
  have hr0 : 0 ≤ r-1 := sub_nonneg.mpr hr
  have hw := hv.value_memLp.sub hu.value_memLp
  have hg := hv.gradient_memLp.sub hu.gradient_memLp
  obtain ⟨M, hM⟩ := hbounded
  have hcm : AEStronglyMeasurable (fun y : PParabolic.Space n × ℝ =>
      r*(v y-u y)^(r-1)) μ :=
    ((Real.continuous_rpow_const hr0).comp_aestronglyMeasurable hw.aestronglyMeasurable).const_mul r
  have hcb : ∀ᵐ y ∂μ, ‖r*(v y-u y)^(r-1)‖ ≤ |r| *(max 1 M)^(r-1) := by
    filter_upwards [hM] with y hy
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hy.1 _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hy.1 (hy.2.trans (le_max_right 1 M)) hr0) (abs_nonneg r)
  have hcoeff : MemLp (fun y : PParabolic.Space n × ℝ => r*(v y-u y)^(r-1)) ⊤ μ :=
    memLp_top_of_bound hcm _ hcb
  have hgrad : MemLp (fun y : PParabolic.Space n × ℝ =>
      (r*(v y-u y)^(r-1)) • (Gv y-Gu y)) p.q μ := hcoeff.smul hg
  have hi : Integrable (fun y : PParabolic.Space n × ℝ =>
      ‖(r*(v y-u y)^(r-1)) • (Gv y-Gu y)‖^p.val) μ := by
    simpa only [PParabolic.Exponent.q, ENNReal.toReal_ofReal p.pos.le] using
      hgrad.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
  obtain ⟨K,hK⟩ := heta.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
  exact hi.bdd_mul (heta.continuous.comp continuous_snd).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => hK (mem_range_self y.2))
/-- A compact C1 extension agrees with the source power on its entire bounded range. -/
lemma _root_.PParabolic.Comparison.Internal.Necessity.exists_bounded_power_extension (r M : ℝ) (hr : 1 ≤ r) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 1 F ∧ F 0 = 0 ∧
      (∃ A : ℝ, ∀ s, |deriv F s| ≤ A) ∧
      ∀ s ∈ Icc 0 M, F s = s^r ∧ deriv F s = r*s^(r-1) := by
  let K := Icc (0 : ℝ) (max 0 M)
  obtain ⟨chi,hchi,hcchi,_,_,hchi1⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff
    (isCompact_Icc : IsCompact K) isOpen_univ (subset_univ K)
  let F : ℝ → ℝ := fun s => chi s * s^r
  have hpow : ContDiff ℝ 1 (fun s : ℝ => s^r) :=
    (contDiff_id : ContDiff ℝ (1 : ℕ) (fun s : ℝ => s)).rpow_const_of_le (by simpa using hr)
  have hF : ContDiff ℝ 1 F := (hchi.of_le (by norm_num)).mul hpow
  have hcs : HasCompactSupport F := hcchi.mul_right
  obtain ⟨A,hA⟩ := (hF.continuous_deriv (by norm_num)).norm.bddAbove_range_of_hasCompactSupport hcs.deriv.norm
  refine ⟨F,hF,?_,⟨A,fun s => by simpa only [Real.norm_eq_abs] using hA (mem_range_self s)⟩,?_⟩
  · simp only [F, Real.zero_rpow (by linarith : r ≠ 0), mul_zero]
  · intro s hs
    have hsK : s ∈ K := ⟨hs.1,hs.2.trans (le_max_right 0 M)⟩
    have he : F =ᶠ[𝓝 s] (fun s => s^r) := by
      filter_upwards [(eventually_nhdsSet_iff_forall.mp hchi1) s hsK] with z hz
      change chi z*z^r = z^r
      rw [hz,one_mul]
    refine ⟨he.eq_of_nhds,?_⟩
    rw [he.deriv_eq]
    simpa only [one_mul, id_eq] using ((hasDerivAt_id s).rpow_const (Or.inr hr)).deriv

/-- Localize the Lipschitz chain rule to an arbitrary open domain. -/
lemma _root_.PParabolic.Comparison.Internal.Necessity.weakGradient_comp_lipschitz_open {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (p : PParabolic.Exponent) (u : PParabolic.FunctionSpaces.W1pFunction D p.q)
    (F : ℝ → ℝ) (L : NNReal) (hF : LipschitzWith L F) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (F ∘ u.toFun) (fun x i => deriv F (u x)*u.grad x i) := by
  intro i phi hphi hcphi hsphi
  obtain ⟨R,hR⟩ := hcphi.isCompact.isBounded.subset_ball (0 : PParabolic.Space n)
  let E := D ∩ Metric.ball (0 : PParabolic.Space n) R
  have hE : IsOpen E := hD.inter Metric.isOpen_ball
  have hbE : Bornology.IsBounded E := Metric.isBounded_ball.subset inter_subset_right
  have hED : E ⊆ D := inter_subset_left
  let w : PParabolic.FunctionSpaces.W1pFunction E p.q :=
    { toFun := u.toFun
      grad := u.grad
      memLp := u.memLp.mono_measure (Measure.restrict_mono hED le_rfl)
      gradMemLp := fun j => (u.gradMemLp j).mono_measure (Measure.restrict_mono hED le_rfl)
      hasWeakGradient := PParabolic.FunctionSpaces.Internal.CompactSobolev.weakGradient_mono hED u.hasWeakGradient }
  have hsE : tsupport phi ⊆ E := fun x hx => ⟨hsphi hx,hR hx⟩
  have hw := PParabolic.FunctionSpaces.Internal.lipschitz_weakGradient E hE hbE p w F L hF i phi hphi hcphi hsE
  have hds : tsupport (fun x => fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i)) ⊆ E :=
    (tsupport_fderiv_apply_subset ℝ (PParabolic.FunctionSpaces.Internal.basisVec i)).trans hsE
  have hleft : (∫ x in D, (F ∘ u.toFun) x * fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
      ∫ x, (F ∘ u.toFun) x * fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hED (hds h))),mul_zero]
  have hright : (∫ x in D, (deriv F (u x)*u.grad x i)*phi x) =
      ∫ x, (deriv F (u x)*u.grad x i)*phi x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsphi h)),mul_zero]
  rw [hleft,hright]
  change (∫ x in E, (F ∘ u.toFun) x * fderiv ℝ phi x (PParabolic.FunctionSpaces.Internal.basisVec i)) =
    -(∫ x in E, (deriv F (u x)*u.grad x i)*phi x) at hw
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hds h)),mul_zero]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hsE h)),mul_zero])] at hw
  exact hw
/-- The bounded real power has its literal spatial weak gradient on any open domain. -/
private lemma bounded_power_weakGradient {n : ℕ} (D : Set (PParabolic.Space n)) (hD : IsOpen D)
    (p : PParabolic.Exponent) (u : PParabolic.FunctionSpaces.W1pFunction D p.q) (M r : ℝ) (hr : 1 ≤ r)
    (hbound : ∀ᵐ x ∂volume.restrict D, 0 ≤ u x ∧ u x ≤ M) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => (u x)^r)
      (fun x i => (r*(u x)^(r-1))*u.grad x i) := by
  obtain ⟨F,hF,_,⟨A,hA⟩,heq⟩ := PParabolic.Comparison.Internal.Necessity.exists_bounded_power_extension r M hr
  have hw := PParabolic.Comparison.Internal.Necessity.weakGradient_comp_lipschitz_open D hD p u F (Real.toNNReal A)
    (PParabolic.FunctionSpaces.Internal.lipschitzWith_of_global_deriv_bound hF hA)
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw))
  · filter_upwards [hbound] with x hx
    exact (heq (u x) hx).1
  · intro i
    filter_upwards [hbound] with x hx
    rw [(heq (u x) hx).2]

/-- Assuming boundedness `hbounded`, the zero-trace representation `htrace`,
and the power condition `hell`, the powered difference has the stated weak
spatial gradient almost everywhere in time. -/
theorem _root_.PParabolic.Comparison.Internal.Necessity.difference_power_weakGradient (p : PParabolic.Exponent)
    (n : ℕ) (D : Set (PParabolic.Space n)) (hD : IsOpen D) (b T : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ v y-u y ∧ v y-u y ≤ M)
    (htrace : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => v (x,t)-u (x,t)) =ᵐ[volume.restrict D] w.toW1pFunction.toFun ∧
      (fun x i => (Gv (x,t)-Gu (x,t)) i) =ᵐ[volume.restrict D] w.toW1pFunction.grad)
    (ell : ℝ) (hell : 2 ≤ ell) :
    ∀ᵐ t ∂volume.restrict (Ioo b T),
      PParabolic.FunctionSpaces.HasWeakGradientOn D
        (fun x => (v (x,t)-u (x,t))^((ell+p.val-2)/p.val))
        (fun x i => ((ell+p.val-2)/p.val *
          (v (x,t)-u (x,t))^((ell+p.val-2)/p.val-1)) * (Gv (x,t)-Gu (x,t)) i) := by
  let r := (ell+p.val-2)/p.val
  have hr : 1 ≤ r := (le_div_iff₀ p.pos).mpr (by linarith)
  obtain ⟨M,hM⟩ := hbounded
  have hs : ∀ᵐ t ∂volume.restrict (Ioo b T), ∀ᵐ x ∂volume.restrict D,
      0 ≤ v (x,t)-u (x,t) ∧ v (x,t)-u (x,t) ≤ M :=
    Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hM)
  filter_upwards [hs,htrace] with t ht hwt
  obtain ⟨w,hwv,hwg⟩ := hwt
  have hwrange : ∀ᵐ x ∂volume.restrict D, 0 ≤ w.toW1pFunction.toFun x ∧ w.toW1pFunction.toFun x ≤ M := by
    filter_upwards [ht,hwv] with x hx hxe
    rwa [← hxe]
  have hw := Wiener.Necessity.bounded_power_weakGradient D hD p w.toW1pFunction M r hr hwrange
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw))
  · exact hwv.symm.fun_comp (fun z : ℝ => z^r)
  · intro i
    filter_upwards [hwv,hwg] with x hx hgx
    rw [hx,congrFun hgx i]

/-- Genuine uniformly square-integrable slices give product L2 on a finite time slab. -/
lemma _root_.PParabolic.Comparison.Internal.Necessity.memLp_two_of_uniform_slice_square_bound {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (f : PParabolic.Space n × ℝ → ℝ)
    (hf : AEStronglyMeasurable f (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (C : ℝ) (hC : ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => f (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, (f (x,t))^2) ≤ C) :
    MemLp f 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  have hm := hf.pow 2
  have hs : ∀ᵐ t ∂volume.restrict (Ioo b T),
      Integrable (fun x => (f (x,t))^2) (volume.restrict D) :=
    hC.mono fun _ ht => ht.1.integrable_sq
  have hbnd : ∀ᵐ t ∂volume.restrict (Ioo b T),
      ‖∫ x in D, ‖(f (x,t))^2‖‖ ≤ max C 0 := by
    filter_upwards [hC] with t ht
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact ht.2.trans (le_max_left _ _)
  have hi : Integrable (fun t => ∫ x in D, ‖(f (x,t))^2‖)
      (volume.restrict (Ioo b T)) :=
    (integrable_const (max C 0)).mono' hm.norm.prod_swap.integral_prod_right' hbnd
  exact (memLp_two_iff_integrable_sq hf).mpr
    ((integrable_prod_iff' hm).mpr ⟨hs,hi⟩)

/-- Assuming the energy hypotheses `hu` and `hv` and the uniform slice bound
`hL2`, both original functions belong to product `L²`. -/
theorem _root_.PParabolic.Comparison.Internal.Necessity.difference_originals_memLp_two (p : PParabolic.Exponent)
    (n : ℕ) (D : Set (PParabolic.Space n)) (b T : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2) + (∫ x in D, |v (x,t)|^2) ≤ C) :
    MemLp u 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
      MemLp v 2 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  obtain ⟨C,hC⟩ := hL2
  constructor
  · apply PParabolic.Comparison.Internal.Necessity.memLp_two_of_uniform_slice_square_bound D b T u hu.value_memLp.aestronglyMeasurable C
    filter_upwards [hC] with t ht
    refine ⟨ht.1,?_⟩
    simp only [sq_abs] at ht
    have hn : 0 ≤ ∫ x in D, (v (x,t))^2 := integral_nonneg fun _ => sq_nonneg _
    linarith [ht.2.2]
  · apply PParabolic.Comparison.Internal.Necessity.memLp_two_of_uniform_slice_square_bound D b T v hv.value_memLp.aestronglyMeasurable C
    filter_upwards [hC] with t ht
    refine ⟨ht.2.1,?_⟩
    simp only [sq_abs] at ht
    have hn : 0 ≤ ∫ x in D, (u (x,t))^2 := integral_nonneg fun _ => sq_nonneg _
    linarith [ht.2.2]

/-- Bounded nonnegative L2 functions have every source power ell >= 2 integrable. -/
lemma _root_.PParabolic.Comparison.Internal.Necessity.integrable_bounded_nonneg_power {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (w : α → ℝ) (hw : MemLp w 2 μ)
    (M ell : ℝ) (hell : 2 ≤ ell)
    (hb : ∀ᵐ y ∂μ, 0 ≤ w y ∧ w y ≤ M) :
    Integrable (fun y => (w y)^ell) μ := by
  have hm := (Real.continuous_rpow_const (by linarith : 0 ≤ ell)).comp_aestronglyMeasurable hw.aestronglyMeasurable
  apply (hw.integrable_sq.const_mul ((max 1 M)^(ell-2))).mono' hm
  filter_upwards [hb] with y hy
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.1 _)]
  have he : (w y)^ell = (w y)^2*(w y)^(ell-2) := by
    have h := Real.rpow_add_of_nonneg hy.1 (by norm_num : (0:ℝ) ≤ 2)
      (by linarith : 0 ≤ ell-2)
    rw [show (2:ℝ)+(ell-2)=ell by ring,Real.rpow_two] at h
    exact h
  rw [he,mul_comm ((max 1 M)^(ell-2))]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hy.1 (hy.2.trans (le_max_right 1 M)) (by linarith))
    (sq_nonneg _)

/-- Assuming energy bounds `hu` and `hv`, the uniform slice bound `hL2`,
difference boundedness `hbounded`, and `hell`, the source power with exponent
`ell` is integrable on the cylinder. -/
theorem _root_.PParabolic.Comparison.Internal.Necessity.difference_power_value_integrable (p : PParabolic.Exponent)
    (n : ℕ) (D : Set (PParabolic.Space n)) (b T : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2) + (∫ x in D, |v (x,t)|^2) ≤ C)
    (hbounded : ∃ M : ℝ, ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T,
      0 ≤ v y-u y ∧ v y-u y ≤ M)
    (ell : ℝ) (hell : 2 ≤ ell) :
    Integrable (fun y => (v y-u y)^ell) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
  obtain ⟨hu2,hv2⟩ := PParabolic.Comparison.Internal.Necessity.difference_originals_memLp_two p n D b T u v Gu Gv hu hv hL2
  obtain ⟨M,hM⟩ := hbounded
  exact PParabolic.Comparison.Internal.Necessity.integrable_bounded_nonneg_power _ _ (hv2.sub hu2) M ell hell hM

/-- Assuming the energy bounds `hu` and `hv`, the flux difference belongs to
the conjugate `L^q` space. -/
theorem _root_.PParabolic.Comparison.Internal.Necessity.difference_flux_memLp (p : PParabolic.Exponent) (n : ℕ) (D : Set (PParabolic.Space n))
    (b T : ℝ) (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv) :
    MemLp (fun y => PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y)) p.dual.q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
  (PParabolic.Equation.Internal.memLp_pFlux p hv.gradient_memLp).sub (PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp)

/-- Assuming the energy bounds `hu` and `hv`, slice bound `hL2`, and the
nonnegative smooth-test inequality `hres`, the averaged difference satisfies
the mixed residual estimate. -/
theorem _root_.PParabolic.Comparison.Internal.Necessity.difference_averaged_residual (p : PParabolic.Exponent)
    (n : ℕ) (D : Set (PParabolic.Space n)) (b T : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u Gu)
    (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T v Gv)
    (hL2 : ∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Ioo b T),
      MemLp (fun x => u (x,t)) 2 (volume.restrict D) ∧
      MemLp (fun x => v (x,t)) 2 (volume.restrict D) ∧
      (∫ x in D, |u (x,t)|^2) + (∫ x in D, |v (x,t)|^2) ≤ C)
    (hres : ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b T),
      (∀ y, 0 ≤ (φ : PParabolic.Space n × ℝ → ℝ) y) →
      (∫ y, -(v y-u y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ y +
        inner ℝ (PParabolic.Equation.pFlux p (Gv y)-PParabolic.Equation.pFlux p (Gu y))
          (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y)
          ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤ 0)
    (h : ℝ) (hh : 0 < h) :
    let Q := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T (fun y => v y-u y))
    let A := fun y : PParabolic.Space n × ℝ => PParabolic.HilbertVec.ofVec fun i => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension b T
        (fun z => (PParabolic.Equation.pFlux p (Gv z)-PParabolic.Equation.pFlux p (Gu z)) i) (y.1,t)) y.2
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    MemLp Q 2 μ ∧ MemLp A p.dual.q μ ∧
    ∀ φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D b (T-h)),
      (∀ y, 0 ≤ φ.val y) →
      (∫ y, Q y*φ.val y + inner ℝ (A y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ y) ∂μ) ≤ 0 := by
  obtain ⟨hu2,hv2⟩ := PParabolic.Comparison.Internal.Necessity.difference_originals_memLp_two p n D b T u v Gu Gv hu hv hL2
  exact PParabolic.Comparison.Internal.LocalEnergy.Weak.AveragedResidual.mixed_flux_averaged_residual
    (hv.value_memLp.sub hu.value_memLp) (hv2.sub hu2)
    (PParabolic.Comparison.Internal.Necessity.difference_flux_memLp p n D b T u v Gu Gv hu hv) hres hh

/-- Exact source gradient-power normalization, including w=0 and ell=2. -/
private theorem difference_power_gradient_norm (p : PParabolic.Exponent) (n : ℕ)
    (ell w : ℝ) (hell : 2 ≤ ell) (hw : 0 ≤ w) (g : PParabolic.HilbertVec n) :
    ‖((ell+p.val-2)/p.val*w^((ell+p.val-2)/p.val-1)) • g‖^p.val =
      ((ell+p.val-2)/p.val)^p.val * w^(ell-2) * ‖g‖^p.val := by
  have hr : 0 ≤ (ell+p.val-2)/p.val := div_nonneg (by linarith [p.pos]) p.pos.le
  rw [norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hr (Real.rpow_nonneg hw _)),
    Real.mul_rpow (mul_nonneg hr (Real.rpow_nonneg hw _)) (norm_nonneg g),
    Real.mul_rpow hr (Real.rpow_nonneg hw _),← Real.rpow_mul hw]
  have he : ((ell+p.val-2)/p.val-1)*p.val = ell-2 := by
    field_simp [p.pos.ne']
    ring
  rw [he]

/-- The sharp flux bound gives exactly the displayed source power coefficient. -/
theorem _root_.PParabolic.Comparison.Internal.Necessity.difference_power_diffusion_bound (p : PParabolic.Exponent) (hp : 2 < p.val) (n : ℕ)
    (ell w : ℝ) (hell : 2 ≤ ell) (hw : 0 ≤ w) (xi eta : PParabolic.HilbertVec n) :
    ((2:ℝ)^(2-p.val)*p.val^p.val) * (ell*(ell-1)/(ell+p.val-2)^p.val) *
      ‖((ell+p.val-2)/p.val*w^((ell+p.val-2)/p.val-1)) • (xi-eta)‖^p.val ≤
      ell*(ell-1)*w^(ell-2)*inner ℝ (PParabolic.Equation.pFlux p xi-PParabolic.Equation.pFlux p eta) (xi-eta) := by
  rw [Wiener.Necessity.difference_power_gradient_norm p n ell w hell hw]
  have ha : 0 < ell+p.val-2 := by linarith [p.pos]
  have hpp : p.val^p.val ≠ 0 := (Real.rpow_pos_of_pos p.pos _).ne'
  have hap : (ell+p.val-2)^p.val ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  rw [Real.div_rpow ha.le p.pos.le]
  calc
    _ = (ell*(ell-1)*w^(ell-2))*((2:ℝ)^(2-p.val)*‖xi-eta‖^p.val) := by
      field_simp [hpp,hap]
    _ ≤ _ := mul_le_mul_of_nonneg_left (PParabolic.Equation.Internal.Necessity.pFlux_sharp_monotonicity p hp n xi eta)
      (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Real.rpow_nonneg hw _))
end Wiener.Necessity
