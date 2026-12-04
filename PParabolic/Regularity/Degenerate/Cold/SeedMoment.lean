/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Hot.OneStep
public import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Regularity.Degenerate.ColdTailMoment
public import PParabolic.Regularity.Continuity.LocalSourceBounds
public import PParabolic.Regularity.Degenerate.PlateauBoundaryLayer
public import PParabolic.Regularity.Degenerate.PlateauComplement
public import PParabolic.Regularity.Degenerate.PersistenceComposition
import PParabolic.Regularity.Degenerate.Cold.LiteralDefinitions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Order.Filter.Defs
import PParabolic.Regularity.Moser.Iteration.Absorption
import PParabolic.Regularity.Power.Integrability
import PParabolic.Equation.Weak.TruncatedEnergy
import PParabolic.Equation.Weak.Trace.ProductTest
import PParabolic.Regularity.Degenerate.SourceEnergyData
import PParabolic.Regularity.Degenerate.Cold.SmallMoment
import PParabolic.Regularity.Degenerate.Cold.NegativeEnergy
import PParabolic.Regularity.Degenerate.Cold.TransformedSlices
import PParabolic.Regularity.Degenerate.Cold.TransformedRange
import PParabolic.Regularity.Degenerate.Cold.ParabolicGN
import PParabolic.Regularity.Degenerate.Cold.SpatialGN
import PParabolic.Regularity.Moser.Cutoff.Product
import PParabolic.Regularity.Entropy.Estimate.LocalGeometry
import PParabolic.Regularity.Entropy.Calculus.Holder
import PParabolic.Analysis.PositivePartEnergy
import PParabolic.Equation.Weak.Basic.DownwardJump
import PParabolic.Equation.Weak.Affine.AddConstant
import PParabolic.FunctionSpaces.TimeDependent.TimeIntegral
import PParabolic.Existence.HomogeneousReplacement.Degenerate.FullLift
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Degenerate
end Wiener.LocalEnergy.Degenerate

public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal NNReal
namespace Wiener.LocalEnergy.Degenerate

local notation3 "coldTail" => (fun {n : ℕ} (p sigma : ℝ) (u : PParabolic.Space n × ℝ → ℝ) =>
  ∀ k : ℝ, (8 : ℝ)^(1/sigma) ≤ k →
    ∀ᵐ t ∂volume.restrict (Ioo 0 ((2 : ℝ)^p)),
      volume {x : PParabolic.Space n | x ∈ PParabolic.euclideanBall 2 ∧ 8*k^(1+sigma) < u (x,t)} ≤
        ENNReal.ofReal (8*k^(-sigma))*volume (PParabolic.euclideanBall (n := n) 2))

local notation3 "coldMoment" => (fun {n : ℕ} (v : PParabolic.Space n × ℝ → ℝ) (R S q : ℝ) =>
  ∫ z in PParabolic.euclideanBall R ×ˢ Ioo 0 S, (v z)^q)

private theorem exists_sobolev_constant {n : ℕ} (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) [IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D)] (H : ℝ) :
    ∃ a : PParabolic.Sobolev p ho,
      (a.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => H) ∧ a.val.snd = 0 := by
  have hm : MemLp (fun _ : PParabolic.Space n => H) p.q (PParabolic.FunctionSpaces.spatialMeasure D) := memLp_const H
  let f : Lp ℝ p.q (PParabolic.FunctionSpaces.spatialMeasure D) := hm.toLp (fun _ => H)
  have hf : (f : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => H) := hm.coeFn_toLp
  let pair : PParabolic.FunctionSpaces.SobolevLpPair p D := WithLp.toLp p.q (f,0)
  have hp : PParabolic.FunctionSpaces.Internal.IsSobolevPair p D pair := by
    apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := (PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D H)) hf.symm)
    intro i
    filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
    exact (congrArg (fun v : PParabolic.HilbertVec n => v i) hx).symm
  exact ⟨⟨pair,hp⟩,hf,rfl⟩

private theorem integral_time_derivative_zero {b T : ℝ} (hbt : b < T)
    {phi : ℝ → ℝ} (hphi : ContDiff ℝ (⊤ : ℕ∞) phi)
    (hs : tsupport phi ⊆ Ioo b T) :
    (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T, deriv phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = 0 := by
  have hFTC := intervalIntegral.integral_deriv_eq_sub
    (a := b) (b := T) (fun x _ => hphi.differentiable (by simp) x)
    ((hphi.continuous_deriv (by simp)).intervalIntegrable b T)
  have hb : phi b = 0 :=
    image_eq_zero_of_notMem_tsupport (by intro h; exact (hs h).1.false)
  have hT : phi T = 0 :=
    image_eq_zero_of_notMem_tsupport (by intro h; exact (hs h).2.false)
  rw [hb,hT,sub_self] at hFTC
  rw [PParabolic.FunctionSpaces.Internal.Evolution.integral_timeMeasure_comp]
  rw [intervalIntegral.integral_of_le hbt.le, integral_Ioc_eq_integral_Ioo] at hFTC
  exact hFTC

private theorem continuous_closed_integrable {b T : ℝ}
    (F : C(PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ℝ)) :
    Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => F (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
  PParabolic.FunctionSpaces.Internal.Evolution.integrable_timeMeasure_of_continuous_closed F F.continuous

private theorem shifted_path_derivative {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (k : PParabolic.FunctionSpaces.ValueLp D)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hd : PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp P d) :
    PParabolic.FunctionSpaces.Internal.Evolution.HasDistributionalTimeDerivative hn p ho hb hp
      (ContinuousMap.const (PParabolic.FunctionSpaces.Evolution.ClosedTime b T) k + P) d := by
  intro q phi hphi hc hs
  have hi : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      inner ℝ (P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp q) *
        deriv phi t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    exact continuous_closed_integrable ⟨_,
      (P.continuous.inner continuous_const).mul
        ((hphi.continuous_deriv (by simp)).comp continuous_subtype_val)⟩
  have hki : Integrable (fun t : PParabolic.FunctionSpaces.Evolution.Time b T =>
      inner ℝ k (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp q) * deriv phi t.val)
      (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
    exact continuous_closed_integrable ⟨_, continuous_const.mul
      ((hphi.continuous_deriv (by simp)).comp continuous_subtype_val)⟩
  change (∫ t : PParabolic.FunctionSpaces.Evolution.Time b T,
    inner ℝ (k + P (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp hp q) *
      deriv phi t.val ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T) = _
  simp_rw [inner_add_left, add_mul]
  rw [integral_add hki hi, integral_const_mul,
    integral_time_derivative_zero hbt hphi hs, mul_zero, zero_add]
  exact hd q phi hphi hc hs

/-- Source paths shift by a constant on bounded spatial carriers. The full W1p
profile admits constants; the zero-trace dual tests see a constant path whose
compact-time derivative pairing vanishes. -/
private theorem HasLocalSourceEnergyPaths.add_const {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpembed : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    {A : Set (PParabolic.Space n)} {s T : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpembed A s T u G) (k : ℝ) :
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpembed A s T (fun y => u y+k) G := by
  intro D ho hb hDc hDA a c hsa hac hcT
  obtain ⟨P,z,d,hE,hshare⟩ := h D ho hb hDc hDA a c hsa hac hcT
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let kLp : PParabolic.FunctionSpaces.ValueLp D := PParabolic.Analysis.Internal.Analysis.constantThreshold (μ := PParabolic.FunctionSpaces.spatialMeasure D) k
  have hkLp : (kLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => k) :=
    PParabolic.Analysis.Internal.Analysis.coeFn_constantThreshold k
  obtain ⟨kSob,hkSob,hgSob⟩ := exists_sobolev_constant p ho k
  let P' : PParabolic.FunctionSpaces.Evolution.HPath D a c := ContinuousMap.const _ kLp + P
  let z' : PParabolic.FunctionSpaces.Evolution.Time a c → PParabolic.Sobolev p ho := fun t => kSob+z t
  have hderiv := shifted_path_derivative hn p ho hb hpembed hac P kLp d hE.2.2.2
  have hshared : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (z' t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P'.interior t : PParabolic.Space n → ℝ) := by
    filter_upwards [hE.2.2.1] with t ht
    have hzadd : (z' t).val.fst =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => kSob.val.fst x+(z t).val.fst x) := by
      change ((kSob+z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
      exact Lp.coeFn_add kSob.val.fst (z t).val.fst
    have hpadd : (P'.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => kLp x+(P.interior t) x) := by
      change ((kLp+P.interior t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
      exact Lp.coeFn_add kLp (P.interior t)
    filter_upwards [hzadd,hpadd,hkSob, hkLp, ht] with x hza hpa hks hkl hzt
    rw [hza,hpa,hks,hkl,hzt]
  have hE' : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hpembed P' z' d := by
    refine ⟨(memLp_const kSob).add hE.1,hE.2.1,hshared,hderiv⟩
  have hshare' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (fun x => u (x,t.val)+k) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P'.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        ((z' t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hshare] with t ht
    have hpadd : (P'.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
        (fun x => kLp x+(P.interior t) x) := by
      change ((kLp+P.interior t : PParabolic.FunctionSpaces.ValueLp D) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
      exact Lp.coeFn_add kLp (P.interior t)
    refine ⟨?_,?_⟩
    · filter_upwards [hkLp,hpadd,ht.1] with x hk hp hu
      rw [hp, hk, hu]
      ring
    · have hgrad : (z' t).val.snd = (z t).val.snd := by
        change kSob.val.snd + (z t).val.snd = (z t).val.snd
        rw [hgSob,zero_add]
      simpa only [hgrad] using ht.2
  exact ⟨P',z',d,hE',hshare'⟩

private theorem integral_add_zero_on {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (f g : α → ℝ) (hg : Integrable g μ)
    (hzero : (∫ x, g x ∂μ) = 0) :
    (∫ x, f x + g x ∂μ) = ∫ x, f x ∂μ := by
  by_cases hf : Integrable f μ
  · rw [integral_add hf hg, hzero, add_zero]
  · rw [integral_undef ((integrable_add_iff_integrable_left' hg).not.mpr hf),
      integral_undef hf]

private theorem weak_gradient_add_constant {n : ℕ} {D : Set (PParabolic.Space n)}
    {u : PParabolic.Space n → ℝ} {g : PParabolic.Space n → PParabolic.Space n}
    (h : PParabolic.FunctionSpaces.HasWeakGradientOn D u g) (k : ℝ) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u x+k) g := by
  intro i phi hphi hc hs
  have hd : Continuous (fun x => (fderiv ℝ phi x) (PParabolic.FunctionSpaces.Internal.basisVec i)) :=
    (hphi.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc := hc.fderiv_apply (𝕜 := ℝ) (PParabolic.FunctionSpaces.Internal.basisVec i)
  have hi : Integrable (fun x => k*(fderiv ℝ phi x) (PParabolic.FunctionSpaces.Internal.basisVec i))
      (volume.restrict D) :=
    ((hd.integrable_of_hasCompactSupport hdc (μ := volume)).mono_measure
      Measure.restrict_le_self).const_mul k
  have hzero : (∫ x in D, k*(fderiv ℝ phi x) (PParabolic.FunctionSpaces.Internal.basisVec i)) = 0 := by
    simpa only [zero_mul,integral_zero,neg_zero] using
      PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D k i phi hphi hc hs
  simp_rw [add_mul]
  rw [integral_add_zero_on _ _ hi hzero]
  exact h i phi hphi hc hs

private theorem has_energy_add_constant {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hDc : IsCompact (closure D))
    (_hab : a < b) (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G) (k : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (fun y => u y+k) G := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr
    (hDc.isBounded.subset subset_closure).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  refine ⟨h.value_memLp.add (memLp_const k),h.gradient_memLp,?_⟩
  filter_upwards [h.weakGradient] with t ht
  exact weak_gradient_add_constant ht k

private theorem raw_energy_add_constant {n : ℕ} (p : PParabolic.Exponent)
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) (k : ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U (fun y => u y+k) G := by
  refine ⟨h.1.add_const k,h.2.1,?_⟩
  intro D hD hDc a b hab hsubset
  exact has_energy_add_constant p hDc hab (h.2.2 D hD hDc a b hab hsubset) k

private theorem raw_supersolution_add_constant {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a b) u G) (k : ℝ) :
    PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo a b) (fun y => u y+k) G := by
  refine ⟨raw_energy_add_constant p h.1 k,?_⟩
  intro phi hphi
  have heq := PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_add_const
    (p := p) (V := u) (G := G) (D := D) (b := a) (T := b) phi k
  have heqSet : (∫ y in D ×ˢ Ioo a b,
      PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => u y+k) G phi y) =
      ∫ y in D ×ˢ Ioo a b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G phi y := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,PParabolic.spaceTimeCylinder,Measure.prod_restrict,
      ← Measure.volume_eq_prod] using heq
  rw [heqSet]
  exact h.2 phi hphi

private theorem shift_coldLocalL2Path {n : ℕ} {D : Set (PParabolic.Space n)}
    {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (h : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldLocalL2Path D a b u) (k : ℝ) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldLocalL2Path D a b (fun y => u y+k) := by
  intro E hE hEc hED t ht
  obtain ⟨hm,hlim⟩ := h E hE hEc hED t ht
  let μ : Measure (PParabolic.Space n) := volume.restrict E
  have hEb : Bornology.IsBounded E := hEc.isBounded.subset subset_closure
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hEb.measure_lt_top.ne
  have hmem : MemLp (fun x => u (x,t)+k) 2 μ := by
    exact hm.add (memLp_const k)
  refine ⟨hmem,?_⟩
  have heq (tau : ℝ) :
      (fun x => (u (x,tau)+k)-(u (x,t)+k)) =
        (fun x => u (x,tau)-u (x,t)) := by
    funext x
    ring
  simpa only [heq] using hlim

private theorem HasBoundedEnergyTrace.local_l2_path {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} {s T : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldLocalL2Path (PParabolic.euclideanBall 8) s T u := by
  intro E hE hEc hED t ht
  exact (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := h) E hEc hED t ht)

private theorem HasBoundedEnergyTrace.shifted_source_paths {n : ℕ}
    {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (hp : 2 < p.val)
    (hpembed : 2*(n:ℝ)/((n:ℝ)+2) < p.val) :
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpembed (PParabolic.euclideanBall 8) s T
      (fun y => u y+1) G := by
  have hpaths := (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.local_source_energy_paths (hu := h) hp)
  exact HasLocalSourceEnergyPaths.add_const hn p hpembed hpaths 1

private theorem HasBoundedEnergyTrace.shifted_raw_supersolution {n : ℕ}
    {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G) :
    PParabolic.IsWeakSupersolutionWith p
      ({x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo s T)
      (fun y => u y+1) G := by
  exact raw_supersolution_add_constant p h.1 1

private theorem HasBoundedEnergyTrace.shifted_range {n : ℕ}
    {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G) :
    ∃ L : ℝ, ∀ᵐ z ∂volume.restrict
      ({x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo s T),
      1 ≤ u z+1 ∧ u z+1 ≤ L := by
  obtain ⟨M,hM⟩ := h.2.1
  refine ⟨M+1,?_⟩
  filter_upwards [hM] with z hz
  constructor <;> linarith

private theorem HasBoundedEnergyTrace.shifted_l2_path {n : ℕ}
    {hn : 2 ≤ n} {p : PParabolic.Exponent} {s T : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} {D : Set (PParabolic.Space n)}
    (h : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p s T u G)
    (hD8 : closure D ⊆ PParabolic.euclideanBall 8) :
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldLocalL2Path D s T (fun y => u y+1) := by
  apply shift_coldLocalL2Path _ 1
  intro E hE hEc hED t ht
  exact (PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace.Internal.l2_trace_on_compact (hu := h) E hEc (hED.trans (subset_closure.trans hD8)) t ht)

private theorem shifted_negative_energy_hypotheses {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    (hpembed : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {T tau : ℝ}
    (htau : tau < T) {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (htrace : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 T u G)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hD8 : closure D ⊆ PParabolic.euclideanBall 8) :
    PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo 0 tau) (fun y => u y+1) G ∧
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpembed D 0 tau (fun y => u y+1) G ∧
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldLocalL2Path D 0 tau (fun y => u y+1) ∧
      ∃ L : ℝ, ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo 0 tau),
        1 ≤ u z+1 ∧ u z+1 ≤ L := by
  have hVU : D ×ˢ Ioo 0 tau ⊆
      ({x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo 0 T) := by
    intro z hz
    exact ⟨by simpa only [PParabolic.euclideanBall] using hD8 (subset_closure hz.1),
      hz.2.1, hz.2.2.trans htau⟩
  have hraw := HasBoundedEnergyTrace.shifted_raw_supersolution htrace
  have hraw' := hraw.restrict_open hVU (hD.prod isOpen_Ioo)
  have hsource := HasBoundedEnergyTrace.shifted_source_paths htrace hp hpembed
  have hsource' : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpembed D 0 tau
      (fun y => u y+1) G := by
    intro E hE hEb hEc hED a c h0a hac hct
    exact hsource E hE hEb hEc (hED.trans (subset_closure.trans hD8))
      a c h0a hac (hct.trans htau)
  have hl2all := HasBoundedEnergyTrace.shifted_l2_path htrace hD8
  have hl2 : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldLocalL2Path D 0 tau (fun y => u y+1) := by
    intro E hE hEc hED t ht
    obtain ⟨hm,hl⟩ := hl2all E hE hEc hED t ⟨ht.1, ht.2.trans htau⟩
    have hl' := hl.mono_left (nhdsWithin_mono _ (show Ico 0 tau ⊆ Ico 0 T from
      fun t ht => ⟨ht.1, ht.2.trans htau⟩))
    exact ⟨hm,hl'⟩
  obtain ⟨L,hL⟩ := HasBoundedEnergyTrace.shifted_range htrace
  refine ⟨hraw',hsource',hl2,L,?_⟩
  exact ae_mono (Measure.restrict_mono hVU le_rfl) hL

private theorem cold_small_moment_from_trace {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) {sigma : ℝ} (hsigma : 0 < sigma)
    {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (htrace : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2:ℝ)^p.val) u G)
    (hcold : coldTail p.val sigma u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ t ∂volume.restrict (Ioo 0 ((2:ℝ)^p.val)),
      (∫ x in PParabolic.euclideanBall (n := n) 2,
        (u (x,t)+1)^(sigma/(2+2*sigma))) ≤ C := by
  obtain ⟨C1,C2,C3,hC1,hC2,hC3,hsmall⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_small_moment_split_constants n p.val sigma hsigma
  let T : ℝ := (2:ℝ)^p.val
  let I : Set ℝ := Ioo 0 T
  let B2 : Set (PParabolic.Space n) := PParabolic.euclideanBall 2
  let B8 : Set (PParabolic.Space n) := {x : PParabolic.Space n | PParabolic.spatialLength x < 8}
  have hU : B2 ×ˢ I ⊆ B8 ×ˢ I := by
    intro z hz
    refine ⟨?_,hz.2⟩
    have hx2 : z.1 ∈ PParabolic.euclideanBall 2 := hz.1
    have hx : PParabolic.spatialLength z.1 < 2 := by
      change z.1 ∈ {x : PParabolic.Space n | PParabolic.spatialLength x < 2} at hx2
      exact hx2
    change PParabolic.spatialLength z.1 < 8
    linarith only [hx]
  have hmeas : AEStronglyMeasurable u
      ((volume.restrict B2).prod (volume.restrict I)) := by
    have h := htrace.1.1.1.mono_measure (Measure.restrict_mono hU le_rfl)
    simpa only [Measure.prod_restrict,Measure.volume_eq_prod,T,I,B2,B8] using h
  obtain ⟨M,hM⟩ := htrace.2.1
  have hnonneg : ∀ᵐ z ∂(volume.restrict B2).prod (volume.restrict I), 0 ≤ u z := by
    have hbound : ∀ᵐ z ∂volume.restrict (B2 ×ˢ I), 0 ≤ u z := ae_mono (Measure.restrict_mono hU le_rfl)
      (hM.mono fun z hz => hz.1)
    simpa only [Measure.prod_restrict,Measure.volume_eq_prod] using hbound
  have hslice : ∀ᵐ t ∂volume.restrict I,
      AEStronglyMeasurable (fun x => u (x,t)) (volume.restrict B2) ∧
        (∀ᵐ x ∂volume.restrict B2, 0 ≤ u (x,t)) := by
    filter_upwards [hmeas.prodMk_right,
      Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae hnonneg)]
      with t ht horder
    exact ⟨ht,horder⟩
  have hbound := hsmall u hslice hcold
  refine ⟨C3,hC3,?_⟩
  filter_upwards [hbound] with t ht
  exact (ht.2.2.2.1).trans ht.2.2.2.2

private theorem exists_cold_spatial_cutoff {n : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 7/4 ≤ a → a < b → b ≤ 2 →
      ∃ eta : PParabolic.Space n → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) eta ∧ HasCompactSupport eta ∧
        tsupport eta ⊆ PParabolic.euclideanBall (n := n) b ∧
        (∀ x, 0 ≤ eta x ∧ eta x ≤ 1) ∧
        (∀ x ∈ PParabolic.euclideanBall (n := n) a, eta x = 1) ∧
        ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient eta x‖ ≤ C/(b-a) := by
  obtain ⟨C0,hC0,hcut⟩ := PParabolic.Regularity.Internal.LocalEnergy.Moser.exists_quantitative_cutoffs n
  let C := C0+1
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro a b ha hab hb
  obtain ⟨hsm,hcompact,hsupp,hbounds,hone,hgrad,_,_,_,_⟩ :=
    hcut a b 0 1 (by linarith : 0 ≤ a) hab (by norm_num : (0:ℝ)<1)
  refine ⟨PParabolic.Regularity.Internal.LocalEnergy.Moser.spatialCutoff a b,hsm,hcompact,hsupp,hbounds,hone,?_⟩
  intro x
  have hgradx := hgrad x
  dsimp [C]
  exact hgradx.trans (div_le_div_of_nonneg_right (by linarith) (sub_nonneg.mpr hab.le))



private theorem terminal_window_data {tau e : ℝ} (_htau : 0 < tau)
    (he : 0 < e) (he1 : e ≤ 1/4) (het : 3*e < tau) :
    let theta := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow (-2) (tau-2*e) e
    ContDiff ℝ (⊤ : ℕ∞) theta ∧ HasCompactSupport theta ∧
    (∀ t, 0 ≤ theta t ∧ theta t ≤ 1) ∧
    (∀ t, 0 ≤ t → t ≤ tau-2*e → theta t = 1) ∧
    (∀ t, tau-e ≤ t → theta t = 0) ∧
    (∀ t, 0 < t → deriv theta t = -PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (tau-2*e-t)) := by
  dsimp only
  have hgap : (-2:ℝ)+e ≤ tau-2*e := by linarith
  have hs := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_support he hgap
  refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_contDiff _ _ _,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs,
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_unit_interval he hgap,?_,?_,?_⟩
  · intro t ht hupper
    unfold PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow
    have hu : 1 ≤ 1+(tau-2*e-t)/e := by
      exact le_add_of_nonneg_right (div_nonneg (by linarith) he.le)
    have hl : 1+((-2:ℝ)+e-t)/e ≤ 0 := by
      have hh : ((-2:ℝ)+e-t)/e ≤ -1 := (div_le_iff₀ he).mpr (by linarith)
      linarith
    rw [Real.smoothTransition.one_of_one_le hu,Real.smoothTransition.zero_of_nonpos hl]
    norm_num
  · intro t ht
    unfold PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow
    have hu : 1+(tau-2*e-t)/e ≤ 0 := by
      have hh : (tau-2*e-t)/e ≤ -1 := (div_le_iff₀ he).mpr (by linarith)
      linarith
    have hl : 1+((-2:ℝ)+e-t)/e ≤ 0 := by
      have hh : ((-2:ℝ)+e-t)/e ≤ -1 := (div_le_iff₀ he).mpr (by linarith)
      linarith
    rw [Real.smoothTransition.zero_of_nonpos hu,Real.smoothTransition.zero_of_nonpos hl]
    norm_num
  · intro t ht
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow_deriv]
    have hz : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e ((-2:ℝ)+e-t) = 0 := by
      by_contra hne
      have hh := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support he hne
      linarith only [hh.1,he1,ht]
    rw [hz,zero_sub]

private theorem terminal_kernel_data (c : ℝ) {e : ℝ} (he : 0 < e) :
    Integrable (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (c-t)) volume ∧
    (∫ t, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (c-t)) = 1 := by
  have hc : HasCompactSupport (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_support he)
  have hi : Integrable (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e) volume :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_contDiff e).continuous.integrable_of_hasCompactSupport hc
  refine ⟨(Measure.measurePreserving_sub_left (volume : Measure ℝ) c).integrable_comp_of_integrable hi,?_⟩
  rw [integral_sub_left_eq_self,PParabolic.Equation.Internal.LocalEnergy.Weak.integral_cappedEnergyTimeKernel he]




private theorem terminal_product_data {n : ℕ} (p : PParabolic.Exponent)
    (eta : PParabolic.Space n → ℝ) (heta : ContDiff ℝ (⊤ : ℕ∞) eta)
    (hceta : HasCompactSupport eta) (heta01 : ∀ x, 0 ≤ eta x ∧ eta x ≤ 1)
    {B : ℝ} (hgrad : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient eta x‖ ≤ B)
    {tau e : ℝ} (htau : 0 < tau) (he : 0 < e)
    (he1 : e ≤ 1/4) (het : 3*e < tau) :
    let theta := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow (-2) (tau-2*e) e
    let phi := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest eta theta
    ContDiff ℝ (⊤ : ℕ∞) phi ∧ HasCompactSupport phi ∧
    (∃ K : ℝ≥0, LipschitzWith K phi) ∧
    (∀ z, 0 ≤ phi z ∧ phi z ≤ 1) ∧
    (∀ t, tsupport (fun x => phi (x,t)) ⊆ tsupport eta) ∧
    (∀ x, phi (x,tau) = 0) ∧
    (∀ z, ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖ ≤ B) ∧
    (∀ z, 0 < z.2 → max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi y)^p.val) z) 0 ≤
      (eta z.1)^p.val*(p.val*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (tau-2*e-z.2))) := by
  dsimp only
  let theta := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow (-2) (tau-2*e) e
  let phi := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest eta theta
  obtain ⟨hth,hcth,hth01,_hplateau,hzero,hderiv⟩ := terminal_window_data htau he he1 het
  have hphiC : ContDiff ℝ (⊤ : ℕ∞) phi := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest heta hth
  have hphiCompact : HasCompactSupport phi :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.hasCompactSupport_productTest hceta hcth
  obtain ⟨K,hLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hphiCompact hphiC (by simp)
  have hphi01 : ∀ z, 0 ≤ phi z ∧ phi z ≤ 1 := by
    intro z
    exact ⟨mul_nonneg (heta01 z.1).1 (hth01 z.2).1,
      mul_le_one₀ (heta01 z.1).2 (hth01 z.2).1 (hth01 z.2).2⟩
  refine ⟨hphiC,hphiCompact,⟨K,hLip⟩,hphi01,?_,?_,?_,?_⟩
  · intro t
    exact tsupport_mul_subset_left
  · intro x
    change eta x*theta tau = 0
    exact mul_eq_zero.mpr (Or.inr (hzero tau (by linarith)))
  · intro z
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient heta hth,norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (hth01 z.2).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hth01 z.2).2).trans (hgrad z.1)
  · intro z ht
    have hdt := (PParabolic.Regularity.Internal.LocalEnergy.Weak.Raw.source_cutoff_power_data p hphiC hphiCompact hphi01).2.2.2.2 z
    have hdphi : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative phi z =
        eta z.1*(-PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (tau-2*e-z.2)) := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_timeDerivative heta hth,hderiv z.2 ht]
    rw [hdt,hdphi]
    have hk0 := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg he (tau-2*e-z.2)
    have hc0 : 0 ≤ p.val*(phi z)^(p.val-1)*eta z.1*
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (tau-2*e-z.2) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg p.pos.le
        (Real.rpow_nonneg (hphi01 z).1 _)) (heta01 z.1).1) hk0
    rw [show -(p.val*(phi z)^(p.val-1)*(eta z.1*
        -PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (tau-2*e-z.2))) =
        p.val*(phi z)^(p.val-1)*eta z.1*
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (tau-2*e-z.2) by ring,
      max_eq_left hc0]
    have hphile : phi z ≤ eta z.1 :=
      mul_le_of_le_one_right (heta01 z.1).1 (hth01 z.2).2
    have hpw := Real.rpow_le_rpow (hphi01 z).1 hphile (sub_nonneg.mpr p.one_lt.le)
    calc
      _ ≤ p.val*(eta z.1)^(p.val-1)*eta z.1*
          PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (tau-2*e-z.2) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpw p.pos.le)
            (heta01 z.1).1) hk0
      _ = (eta z.1)^p.val*(p.val*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel e (tau-2*e-z.2)) := by
        rw [show (eta z.1)^p.val = (eta z.1)^(p.val-1)*eta z.1 by
          simpa only [sub_add_cancel] using
            (Real.rpow_add_one' (heta01 z.1).1 (by simpa only [sub_add_cancel] using p.pos.ne') :
              (eta z.1)^(p.val-1+1) = (eta z.1)^(p.val-1)*eta z.1)]
        ring



private theorem terminal_scale_data {tau : ℝ} (htau : 0 < tau) :
    let e : ℕ → ℝ := fun j => (min tau 1/8)*(1/((j:ℝ)+1))
    (∀ j, 0 < e j ∧ e j ≤ 1/4 ∧ 3*e j < tau) ∧
      Tendsto e atTop (𝓝 0) := by
  dsimp only
  have hm : 0 < min tau 1 := lt_min htau (by norm_num)
  constructor
  · intro j
    have hrec0 : 0 < 1/((j:ℝ)+1) := by positivity
    have hrec1 : 1/((j:ℝ)+1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
    have hle := mul_le_mul_of_nonneg_left hrec1 (show 0 ≤ min tau 1/8 by positivity)
    have hmin1 := min_le_right tau (1:ℝ)
    have hmint := min_le_left tau (1:ℝ)
    refine ⟨mul_pos (div_pos hm (by norm_num)) hrec0,?_,?_⟩ <;> linarith
  · simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (min tau 1/8)

private theorem exists_terminal_weighted_energy_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (delta : ℝ) (hd : 0 < delta) (hd1 : delta < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (PParabolic.Space n)), IsOpen D → Bornology.IsBounded D →
      ∀ tau : ℝ, 0 < tau → ∀ (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.IsWeakSupersolutionWith p (D ×ˢ Ioo 0 tau) v G →
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) D 0 tau v G →
      PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldLocalL2Path D 0 tau v →
      (∃ L : ℝ, ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo 0 tau), 1 ≤ v z ∧ v z ≤ L) →
      ∀ (eta : PParabolic.Space n → ℝ), ContDiff ℝ (⊤ : ℕ∞) eta → HasCompactSupport eta →
      tsupport eta ⊆ D → (∀ x, 0 ≤ eta x ∧ eta x ≤ 1) →
      ∀ B : ℝ, 0 ≤ B → (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient eta x‖ ≤ B) →
      ∀ S : ℝ, 0 ≤ S →
      (∀ᵐ t ∂volume.restrict (Ioo 0 tau),
        (∫⁻ x in D, ENNReal.ofReal ((v (x,t))^delta*(eta x)^p.val)) ≤ ENNReal.ofReal S) →
      Integrable (fun z => (v z)^(p.val-2+delta))
        (volume.restrict (D ×ˢ Ioo 0 tau)) ∧
      Integrable (fun z => (v z)^(delta-2)*‖G z‖^p.val*(eta z.1)^p.val)
        (volume.restrict (D ×ˢ Ioo 0 tau)) ∧
      (abs (delta-1))*(∫ z in D ×ˢ Ioo 0 tau,
        (v z)^(delta-2)*‖G z‖^p.val*(eta z.1)^p.val) ≤
      (C/(abs (delta-1))^(p.val-1))*B^p.val*
        (∫ z in D ×ˢ Ioo 0 tau, (v z)^(p.val-2+delta))+
      (C/((abs (delta-1))*delta))*(S*p.val) := by
  obtain ⟨C,hC,hNeg⟩ := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_negative_energy_constant n hn p hp
    (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
  refine ⟨C,hC,?_⟩
  intro D hD hDb tau htau v G hraw hpaths hpath hbound eta heta hceta hsupp heta01
    B hB hgrad S hS hsmall
  let Q := D ×ˢ Ioo 0 tau
  let mu : Measure (PParabolic.Space n × ℝ) := volume.restrict Q
  let mt : Measure ℝ := volume.restrict (Ioo 0 tau)
  let mx : Measure (PParabolic.Space n) := volume.restrict D
  have hmueq : mu = mx.prod mt := by
    simp only [mu,Q,mx,mt,Measure.prod_restrict,← Measure.volume_eq_prod]
  let : IsFiniteMeasure mx := isFiniteMeasure_restrict.mpr hDb.measure_lt_top.ne
  let : IsFiniteMeasure mt := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure mu := hmueq ▸ inferInstance
  obtain ⟨L,hL⟩ := hbound
  have hv1 : ∀ᵐ z ∂mu, 1 ≤ v z := hL.mono fun _ hz => hz.1
  have hvpow (q : ℝ) : AEStronglyMeasurable (fun z => (v z)^q) mu :=
    PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hraw.1.1 hv1 q
  have hlow : Integrable (fun z => (v z)^(p.val-2+delta)) mu := by
    apply (integrable_const (max 1 (L^(p.val-2+delta)))).mono'
      (hvpow (p.val-2+delta))
    exact hL.mono fun z hz => PParabolic.Regularity.Internal.LocalEnergy.Power.rpow_bound_of_one_le hz.1 hz.2
  let J : ℝ := ∫ z, (v z)^(p.val-2+delta) ∂mu
  have hJ0 : 0 ≤ J := integral_nonneg_of_ae (hv1.mono fun z hz =>
    Real.rpow_nonneg (zero_le_one.trans hz) _)
  have hJl : (∫⁻ z, ENNReal.ofReal ((v z)^(p.val-2+delta)) ∂mu) = ENNReal.ofReal J :=
    (ofReal_integral_eq_lintegral_ofReal hlow (hv1.mono fun z hz =>
      Real.rpow_nonneg (zero_le_one.trans hz) _)).symm
  let R : ℝ := (C/(abs (delta-1))^(p.val-1))*B^p.val*J+(C/((abs (delta-1))*delta))*(S*p.val)
  have heabs : 0 < (abs (delta-1)) := abs_pos.mpr (by linarith : delta-1 ≠ 0)
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  let e : ℕ → ℝ := fun j => (min tau 1/8)*(1/((j:ℝ)+1))
  obtain ⟨he,helim⟩ := terminal_scale_data htau
  let theta := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeWindow (-2) (tau-2*e j) (e j)
  let phi := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest eta (theta j)
  let f := fun j (z : PParabolic.Space n × ℝ) => (v z)^(delta-2)*‖G z‖^p.val*(phi j z)^p.val
  let f0 := fun z : PParabolic.Space n × ℝ => (v z)^(delta-2)*‖G z‖^p.val*(eta z.1)^p.val
  have hGpow : AEStronglyMeasurable (fun z => ‖G z‖^p.val) mu :=
    (hraw.1.2.1.norm.aemeasurable.pow_const p.val).aestronglyMeasurable
  have hfmeas (j : ℕ) : AEStronglyMeasurable (f j) mu := by
    have hphic := (terminal_product_data p eta heta hceta heta01 hgrad htau
      (he j).1 (he j).2.1 (he j).2.2).1.continuous
    exact ((hvpow (delta-2)).mul hGpow).mul
      (hphic.aemeasurable.pow_const p.val).aestronglyMeasurable
  have hf0meas : AEStronglyMeasurable f0 mu :=
    ((hvpow (delta-2)).mul hGpow).mul
      (((heta.continuous.comp continuous_fst).aemeasurable.pow_const p.val).aestronglyMeasurable)
  have hf00 : ∀ᵐ z ∂mu, 0 ≤ f0 z := hv1.mono fun z hz =>
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hz) _)
      (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (heta01 z.1).1 _)
  have hbound (j : ℕ) : ENNReal.ofReal (abs (delta-1))*
      (∫⁻ z, ENNReal.ofReal (f j z) ∂mu) ≤ ENNReal.ofReal R := by
    obtain ⟨_hphic,_hcphi,hLip,hphi01,hsphi,htop,hsp,hdt⟩ :=
      terminal_product_data p eta heta hceta heta01 hgrad htau
        (he j).1 (he j).2.1 (he j).2.2
    have hscompact : ∃ Kset : Set (PParabolic.Space n), IsCompact Kset ∧ Kset ⊆ D ∧
        ∀ t ∈ Icc 0 tau, tsupport (fun x => phi j (x,t)) ⊆ Kset :=
      ⟨tsupport eta,hceta.isCompact,hsupp,fun t _ => hsphi t⟩
    have hne := hNeg D hD 0 tau htau v G hraw hpaths hpath ⟨L,hL⟩
      (delta-1) (by linarith) (by linarith) (phi j) hLip
      (fun z _ => hphi01 z) hscompact (fun x _ => htop x)
    have hspace : (∫⁻ z in Q, ENNReal.ofReal
        ((v z)^(p.val-1+(delta-1))*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (phi j) z‖^p.val)) ≤
        ENNReal.ofReal (B^p.val*J) := by
      have hh : (∫⁻ z in Q, ENNReal.ofReal
          ((v z)^(p.val-1+(delta-1))*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient (phi j) z‖^p.val)) ≤
          ∫⁻ z, ENNReal.ofReal ((v z)^(p.val-2+delta))*ENNReal.ofReal (B^p.val) ∂mu := by
        apply lintegral_mono_ae
        filter_upwards [hv1] with z hz
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (zero_le_one.trans hz) _)]
        apply ENNReal.ofReal_le_ofReal
        rw [show p.val-1+(delta-1) = p.val-2+delta by ring]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (hsp z) p.pos.le)
          (Real.rpow_nonneg (zero_le_one.trans hz) _)
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,hJl] at hh
      simpa only [ENNReal.ofReal_mul (Real.rpow_nonneg hB _),mul_comm] using hh
    let ker := fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel (e j) (tau-2*e j-t)
    have hk0 (t : ℝ) : 0 ≤ ker t := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_nonneg (he j).1 _
    obtain ⟨hki,hkmass⟩ := terminal_kernel_data (tau-2*e j) (he j).1
    have hkmass' : (∫ t in Ioo 0 tau, ker t) ≤ 1 :=
      (integral_mono_measure Measure.restrict_le_self (ae_of_all _ hk0) hki).trans_eq hkmass
    have hkpl : (∫⁻ t in Ioo 0 tau, ENNReal.ofReal (p.val*ker t)) ≤ ENNReal.ofReal p.val := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hki.integrableOn.const_mul p.val)
        (ae_of_all _ fun t => mul_nonneg p.pos.le (hk0 t)),integral_const_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right p.pos.le hkmass')
    have htime : (∫⁻ z in Q, ENNReal.ofReal ((v z)^(1+(delta-1))*
        max (-PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative (fun y => (phi j y)^p.val) z) 0)) ≤
        ENNReal.ofReal (S*p.val) := by
      have hmajorMeas : AEMeasurable (fun z => ENNReal.ofReal
          ((v z)^delta*(eta z.1)^p.val)*ENNReal.ofReal (p.val*ker z.2)) (mx.prod mt) := by
        rw [← hmueq]
        exact (((hvpow delta).mul
          (((heta.continuous.comp continuous_fst).aemeasurable.pow_const p.val).aestronglyMeasurable)).aemeasurable.ennreal_ofReal).mul
          (((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedEnergyTimeKernel_contDiff (e j)).continuous.comp
            (continuous_const.sub continuous_snd)).aemeasurable.const_mul p.val |>.ennreal_ofReal)
      calc
        _ ≤ ∫⁻ z, ENNReal.ofReal ((v z)^delta*(eta z.1)^p.val)*
            ENNReal.ofReal (p.val*ker z.2) ∂mu := by
          apply lintegral_mono_ae
          filter_upwards [hv1,ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz hzt
          rw [← ENNReal.ofReal_mul (mul_nonneg
            (Real.rpow_nonneg (zero_le_one.trans hz) _) (Real.rpow_nonneg (heta01 z.1).1 _))]
          apply ENNReal.ofReal_le_ofReal
          rw [show 1+(delta-1)=delta by ring]
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hdt z hzt.2.1)
            (Real.rpow_nonneg (zero_le_one.trans hz) delta)
        _ = ∫⁻ t in Ioo 0 tau, (∫⁻ x in D, ENNReal.ofReal ((v (x,t))^delta*(eta x)^p.val))*
            ENNReal.ofReal (p.val*ker t) := by
          rw [hmueq,lintegral_prod_symm _ hmajorMeas]
          congr 1
          funext t
          exact lintegral_mul_const' (μ := mx) (ENNReal.ofReal (p.val*ker t))
            (fun x => ENNReal.ofReal ((v (x,t))^delta*(eta x)^p.val)) ENNReal.ofReal_ne_top
        _ ≤ ∫⁻ t in Ioo 0 tau, ENNReal.ofReal S*ENNReal.ofReal (p.val*ker t) := by
          apply lintegral_mono_ae
          exact hsmall.mono fun t ht => mul_le_mul_left ht _
        _ = ENNReal.ofReal S*(∫⁻ t in Ioo 0 tau, ENNReal.ofReal (p.val*ker t)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal S*ENNReal.ofReal p.val := mul_le_mul_right hkpl _
        _ = ENNReal.ofReal (S*p.val) := (ENNReal.ofReal_mul hS).symm
    have hne' := (le_add_of_nonneg_right (show (0:ℝ≥0∞) ≤
      essSup (fun t => ∫⁻ x in D, ENNReal.ofReal
        ((v (x,t))^(1+(delta-1))*(phi j (x,t))^p.val)) mt from bot_le)).trans hne
    change ENNReal.ofReal (abs (delta-1))*(∫⁻ z, ENNReal.ofReal (f j z) ∂mu) ≤ _
    simp only [show delta-1-1=delta-2 by ring] at hne'
    have hh := hne'.trans (add_le_add (mul_le_mul_right hspace _)
      (mul_le_mul_right htime _))
    have hRform : R = (C/(abs (delta-1))^(p.val-1))*(B^p.val*J)+
        (C/((abs (delta-1))*delta))*(S*p.val) := by dsimp [R]; ring
    have hRof : ENNReal.ofReal R =
        ENNReal.ofReal (C/(abs (delta-1))^(p.val-1))*ENNReal.ofReal (B^p.val*J)+
        ENNReal.ofReal (C/((abs (delta-1))*delta))*ENNReal.ofReal (S*p.val) := by
      rw [hRform,ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity : 0 ≤ C/(abs (delta-1))^(p.val-1)),
        ENNReal.ofReal_mul (by positivity : 0 ≤ C/((abs (delta-1))*delta))]
    rw [hRof]
    simpa only [f,mu,Q,show 1+(delta-1)=delta by ring] using hh
  have hlimit : ENNReal.ofReal (abs (delta-1))*(∫⁻ z, ENNReal.ofReal (f0 z) ∂mu) ≤
      ENNReal.ofReal R := by
    have htend : ∀ᵐ z ∂mu, Tendsto (fun j => ENNReal.ofReal (abs (delta-1))*
        ENNReal.ofReal (f j z)) atTop
        (𝓝 (ENNReal.ofReal (abs (delta-1))*ENNReal.ofReal (f0 z))) := by
      filter_upwards [ae_restrict_mem (hD.prod isOpen_Ioo).measurableSet] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [helim.eventually (gt_mem_nhds
        (show (0:ℝ) < (tau-z.2)/2 by linarith [hz.2.2]))] with j hj
      have hone := (terminal_window_data htau (he j).1 (he j).2.1 (he j).2.2).2.2.2.1
        z.2 hz.2.1.le (by linarith)
      change theta j z.2 = 1 at hone
      have hphiEq : phi j z = eta z.1 := by
        change eta z.1*theta j z.2 = eta z.1
        rw [hone,mul_one]
      simp only [f,f0,hphiEq]
    calc
      _ = ∫⁻ z, ENNReal.ofReal (abs (delta-1))*ENNReal.ofReal (f0 z) ∂mu :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ z, liminf (fun j => ENNReal.ofReal (abs (delta-1))*ENNReal.ofReal (f j z)) atTop ∂mu :=
        lintegral_congr_ae (htend.mono fun _ hz => hz.liminf_eq.symm)
      _ ≤ liminf (fun j => ∫⁻ z, ENNReal.ofReal (abs (delta-1))*ENNReal.ofReal (f j z) ∂mu) atTop :=
        lintegral_liminf_le' (fun j => aemeasurable_const.mul (hfmeas j).aemeasurable.ennreal_ofReal)
      _ ≤ liminf (fun _j : ℕ => ENNReal.ofReal R) atTop := by
        exact liminf_le_liminf (Eventually.of_forall fun j => by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact hbound j)
      _ = _ := tendsto_const_nhds.liminf_eq
  have hfinite : (∫⁻ z, ENNReal.ofReal (f0 z) ∂mu) ≠ ⊤ := by
    intro heq
    have hcoef : ENNReal.ofReal (abs (delta-1)) ≠ 0 := (ENNReal.ofReal_pos.mpr heabs).ne'
    rw [heq,ENNReal.mul_top hcoef] at hlimit
    exact (not_lt_of_ge hlimit) ENNReal.ofReal_lt_top
  have hint : Integrable f0 mu :=
    (lintegral_ofReal_ne_top_iff_integrable hf0meas hf00).mp hfinite
  refine ⟨hlow,hint,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hR0).mp
  rw [ENNReal.ofReal_mul heabs.le,ofReal_integral_eq_lintegral_ofReal hint hf00]
  exact hlimit



private theorem exists_cold_small_moment_from_trace_constant (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (sigma : ℝ) (hsigma : 0 < sigma) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2:ℝ)^p.val) u G → coldTail p.val sigma u →
      ∀ᵐ t ∂volume.restrict (Ioo 0 ((2:ℝ)^p.val)),
        IntegrableOn (fun x => (u (x,t)+1)^(sigma/(2+2*sigma))) (PParabolic.euclideanBall (n := n) 2) ∧
        (∫ x in PParabolic.euclideanBall (n := n) 2, (u (x,t)+1)^(sigma/(2+2*sigma))) ≤ C ∧
        (∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) 2), 1 ≤ u (x,t)+1) := by
  obtain ⟨C1,C2,C3,hC1,hC2,hC3,hsmall⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_small_moment_split_constants n p.val sigma hsigma
  refine ⟨C3,hC3,?_⟩
  intro u G htrace hcold
  let T : ℝ := (2:ℝ)^p.val
  let I : Set ℝ := Ioo 0 T
  let B2 : Set (PParabolic.Space n) := PParabolic.euclideanBall 2
  let B8 : Set (PParabolic.Space n) := {x : PParabolic.Space n | PParabolic.spatialLength x < 8}
  have hU : B2 ×ˢ I ⊆ B8 ×ˢ I := by
    intro z hz
    refine ⟨?_,hz.2⟩
    have hx2 : z.1 ∈ PParabolic.euclideanBall 2 := hz.1
    have hx : PParabolic.spatialLength z.1 < 2 := by
      change z.1 ∈ {x : PParabolic.Space n | PParabolic.spatialLength x < 2} at hx2
      exact hx2
    change PParabolic.spatialLength z.1 < 8
    linarith only [hx]
  have hmeas : AEStronglyMeasurable u
      ((volume.restrict B2).prod (volume.restrict I)) := by
    have h := htrace.1.1.1.mono_measure (Measure.restrict_mono hU le_rfl)
    simpa only [Measure.prod_restrict,Measure.volume_eq_prod,T,I,B2,B8] using h
  obtain ⟨M,hM⟩ := htrace.2.1
  have hnonneg : ∀ᵐ z ∂(volume.restrict B2).prod (volume.restrict I), 0 ≤ u z := by
    have hbound : ∀ᵐ z ∂volume.restrict (B2 ×ˢ I), 0 ≤ u z := ae_mono (Measure.restrict_mono hU le_rfl)
      (hM.mono fun z hz => hz.1)
    simpa only [Measure.prod_restrict,Measure.volume_eq_prod] using hbound
  have hslice : ∀ᵐ t ∂volume.restrict I,
      AEStronglyMeasurable (fun x => u (x,t)) (volume.restrict B2) ∧
        (∀ᵐ x ∂volume.restrict B2, 0 ≤ u (x,t)) := by
    filter_upwards [hmeas.prodMk_right,
      Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae hnonneg)]
      with t ht horder
    exact ⟨ht,horder⟩
  have hbound := hsmall u hslice hcold
  filter_upwards [hbound,hslice] with t ht hst
  exact ⟨ht.1,(ht.2.2.2.1).trans ht.2.2.2.2,hst.2.mono fun x hx => by linarith⟩


private theorem weighted_slice_of_small_moment {n : ℕ} (p : PParabolic.Exponent)
    {b S : ℝ} (hb : b ≤ 2) (w : PParabolic.Space n → ℝ)
    (hw : Integrable w (volume.restrict (PParabolic.euclideanBall (n := n) 2)))
    (hw0 : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) 2), 0 ≤ w x)
    (hwS : (∫ x in PParabolic.euclideanBall (n := n) 2, w x) ≤ S)
    (eta : PParabolic.Space n → ℝ) (heta : Continuous eta)
    (heta01 : ∀ x, 0 ≤ eta x ∧ eta x ≤ 1) :
    Integrable (fun x => w x*(eta x)^p.val) (volume.restrict (PParabolic.euclideanBall (n := n) b)) ∧
    (∫ x in PParabolic.euclideanBall (n := n) b, w x*(eta x)^p.val) ≤ S ∧
    (∫⁻ x in PParabolic.euclideanBall (n := n) b, ENNReal.ofReal (w x*(eta x)^p.val)) ≤ ENNReal.ofReal S := by
  have hsub : PParabolic.euclideanBall (n := n) b ⊆ PParabolic.euclideanBall 2 := fun _ hx => lt_of_lt_of_le hx hb
  have hm := Measure.restrict_mono hsub (le_refl (volume : Measure (PParabolic.Space n)))
  have hwb := hw.mono_measure hm
  have hw0b := hw0.filter_mono (ae_mono hm)
  have hpow : AEStronglyMeasurable (fun x => (eta x)^p.val)
      (volume.restrict (PParabolic.euclideanBall (n := n) b)) :=
    (heta.aemeasurable.pow_const p.val).aestronglyMeasurable
  have hpbound : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) b), ‖(eta x)^p.val‖ ≤ 1 := by
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (heta01 x).1 _)]
    exact Real.rpow_le_one (heta01 x).1 (heta01 x).2 p.pos.le
  have hint := hwb.mul_bdd hpow hpbound
  have hnn : ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) b), 0 ≤ w x*(eta x)^p.val :=
    hw0b.mono fun x hx => mul_nonneg hx (Real.rpow_nonneg (heta01 x).1 _)
  have hbound : (∫ x in PParabolic.euclideanBall (n := n) b, w x*(eta x)^p.val) ≤ S := by
    calc
      _ ≤ ∫ x in PParabolic.euclideanBall (n := n) b, w x :=
        integral_mono_ae hint hwb (hw0b.mono fun x hx =>
          mul_le_of_le_one_right hx (Real.rpow_le_one (heta01 x).1 (heta01 x).2 p.pos.le))
      _ ≤ ∫ x in PParabolic.euclideanBall (n := n) 2, w x := integral_mono_measure hm hw0 hw
      _ ≤ S := hwS
  exact ⟨hint,hbound,by
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    exact ENNReal.ofReal_le_ofReal hbound⟩



private theorem HasBoundedEnergyTrace.shifted_power_integrable {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} {T : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (htrace : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 T u G) {b : ℝ} (hb : b ≤ 2) (q : ℝ) :
    Integrable (fun z => (u z+1)^q) (volume.restrict (PParabolic.euclideanBall (n := n) b ×ˢ Ioo 0 T)) := by
  let mu : Measure (PParabolic.Space n × ℝ) := volume.restrict (PParabolic.euclideanBall b ×ˢ Ioo 0 T)
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) b)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall b).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have heq : mu = (volume.restrict (PParabolic.euclideanBall b)).prod (volume.restrict (Ioo 0 T)) := by
    simp only [mu,Measure.prod_restrict,← Measure.volume_eq_prod]
  let : IsFiniteMeasure mu := heq ▸ inferInstance
  have hsub : PParabolic.euclideanBall (n := n) b ×ˢ Ioo 0 T ⊆ PParabolic.euclideanBall 8 ×ˢ Ioo 0 T := by
    apply Set.prod_mono _ Subset.rfl
    intro x hx
    change PParabolic.spatialLength x < 8
    change PParabolic.spatialLength x < b at hx
    linarith
  have hm : mu ≤ volume.restrict (PParabolic.euclideanBall (n := n) 8 ×ˢ Ioo 0 T) :=
    Measure.restrict_mono hsub le_rfl
  obtain ⟨L,hL⟩ := HasBoundedEnergyTrace.shifted_range htrace
  have hLb := hL.filter_mono (ae_mono hm)
  have hv : AEStronglyMeasurable (fun z => u z+1) mu :=
    (htrace.1.1.1.add_const 1).mono_measure hm
  apply (integrable_const (max 1 (L^q))).mono'
    (PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hv (hLb.mono fun _ hz => hz.1) q)
  exact hLb.mono fun z hz => PParabolic.Regularity.Internal.LocalEnergy.Power.rpow_bound_of_one_le hz.1 hz.2

private theorem exists_cold_seed_terminal_constants (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma) :
    let delta := sigma/(2+2*sigma)
    ∃ C : ℝ, 0 < C ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2:ℝ)^p.val) u G → coldTail p.val sigma u →
      let v := fun z => u z+1
      ∀ a b : ℝ, 7/4 ≤ a → a < b → b ≤ 2 →
      ∃ eta : PParabolic.Space n → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) eta ∧ HasCompactSupport eta ∧
        tsupport eta ⊆ PParabolic.euclideanBall (n := n) b ∧
        (∀ x, 0 ≤ eta x ∧ eta x ≤ 1) ∧
        (∀ x ∈ PParabolic.euclideanBall (n := n) a, eta x = 1) ∧
        (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient eta x‖ ≤ C/(b-a)) ∧
        Integrable (fun z => (v z)^(p.val-2+delta))
          (volume.restrict (PParabolic.euclideanBall (n := n) b ×ˢ Ioo 0 ((2:ℝ)^p.val))) ∧
        ∀ᵐ tau ∂volume.restrict (Ioo 0 ((2:ℝ)^p.val)),
          Integrable (fun x => (v (x,tau))^delta*(eta x)^p.val)
            (volume.restrict (PParabolic.euclideanBall (n := n) b)) ∧
          (∫ x in PParabolic.euclideanBall (n := n) b, (v (x,tau))^delta*(eta x)^p.val) ≤ C ∧
          Integrable (fun z => (v z)^(delta-2)*‖G z‖^p.val*(eta z.1)^p.val)
            (volume.restrict (PParabolic.euclideanBall (n := n) b ×ˢ Ioo 0 tau)) ∧
          (∫ z in PParabolic.euclideanBall (n := n) b ×ˢ Ioo 0 tau,
            (v z)^(delta-2)*‖G z‖^p.val*(eta z.1)^p.val) ≤
            C+C*(b-a)^(-p.val)*coldMoment v b ((2:ℝ)^p.val) (p.val-2+delta) := by
  dsimp only
  let delta : ℝ := sigma/(2+2*sigma)
  have hd : 0 < delta := by dsimp [delta]; positivity
  have hd1 : delta < 1 := by
    dsimp [delta]
    apply (div_lt_one (by positivity : 0 < 2+2*sigma)).mpr
    linarith
  let E := abs (delta-1)
  have hE : 0 < E := abs_pos.mpr (by dsimp [delta]; exact ne_of_lt (sub_neg.mpr hd1))
  obtain ⟨S,hS,hSmall⟩ := exists_cold_small_moment_from_trace_constant n hn p sigma hsigma
  obtain ⟨K,hK,hCut⟩ := exists_cold_spatial_cutoff (n := n)
  obtain ⟨N,hN,hEnergy⟩ := exists_terminal_weighted_energy_constant n hn p hp delta hd hd1
  let C0 : ℝ := (N/(E*delta))*(S*p.val)/E
  let C1 : ℝ := (N/E^(p.val-1))*K^p.val/E
  let C : ℝ := K+S+C0+C1+1
  have hC00 : 0 ≤ C0 := by dsimp [C0]; positivity
  have hC10 : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hKC : K ≤ C := by dsimp [C]; linarith
  have hSC : S ≤ C := by dsimp [C]; linarith
  have hC0C : C0 ≤ C := by dsimp [C]; linarith
  have hC1C : C1 ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro u G htrace hcold a b ha hab hb
  obtain ⟨eta,heta,hceta,hsupp,heta01,heta1,hgrad⟩ := hCut a b ha hab hb
  have hgap : 0 < b-a := sub_pos.mpr hab
  have hlow := HasBoundedEnergyTrace.shifted_power_integrable htrace hb (p.val-2+delta)
  have hsmall : ∀ᵐ t ∂volume.restrict (Ioo 0 ((2:ℝ)^p.val)),
      Integrable (fun x => (u (x,t)+1)^delta*(eta x)^p.val)
        (volume.restrict (PParabolic.euclideanBall (n := n) b)) ∧
      (∫ x in PParabolic.euclideanBall (n := n) b, (u (x,t)+1)^delta*(eta x)^p.val) ≤ S ∧
      (∫⁻ x in PParabolic.euclideanBall (n := n) b,
        ENNReal.ofReal ((u (x,t)+1)^delta*(eta x)^p.val)) ≤ ENNReal.ofReal S := by
    filter_upwards [hSmall u G htrace hcold] with t ht
    exact weighted_slice_of_small_moment p hb (fun x => (u (x,t)+1)^delta) ht.1
      (ht.2.2.mono fun x hx => Real.rpow_nonneg (zero_le_one.trans hx) _) ht.2.1
      eta heta.continuous heta01
  have hD8 : closure (PParabolic.euclideanBall (n := n) b) ⊆ PParabolic.euclideanBall 8 :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.source_ball_closure_subset (by linarith : b < 8)
  have hfullNonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) b ×ˢ Ioo 0 ((2:ℝ)^p.val)), 0 ≤ (u z+1)^(p.val-2+delta) := by
    obtain ⟨L,hL⟩ := HasBoundedEnergyTrace.shifted_range htrace
    have hsub : PParabolic.euclideanBall (n := n) b ×ˢ Ioo 0 ((2:ℝ)^p.val) ⊆
        PParabolic.euclideanBall 8 ×ˢ Ioo 0 ((2:ℝ)^p.val) :=
      prod_mono (subset_closure.trans hD8) Subset.rfl
    exact (hL.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))).mono
      fun z hz => Real.rpow_nonneg (zero_le_one.trans hz.1) _
  have hJ0 : 0 ≤ coldMoment (fun z => u z+1) b ((2:ℝ)^p.val) (p.val-2+delta) :=
    integral_nonneg_of_ae hfullNonneg
  refine ⟨eta,heta,hceta,hsupp,heta01,heta1,?_,hlow,?_⟩
  · intro x
    exact (hgrad x).trans (div_le_div_of_nonneg_right hKC hgap.le)
  · filter_upwards [hsmall,ae_restrict_mem measurableSet_Ioo] with tau ht htime
    have htimeSub : Ioo 0 tau ⊆ Ioo 0 ((2:ℝ)^p.val) :=
      Ioo_subset_Ioo le_rfl htime.2.le
    have hsTau := (hsmall.filter_mono
      (ae_mono (Measure.restrict_mono htimeSub le_rfl))).mono fun _ hz => hz.2.2
    obtain ⟨hraw,hpaths,hpath,hbound⟩ := shifted_negative_energy_hypotheses hn p hp
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) htime.2 htrace (PParabolic.Analysis.isOpen_euclideanBall b) hD8
    obtain ⟨_hloTau,hgradInt,hbudget⟩ := hEnergy (PParabolic.euclideanBall b) (PParabolic.Analysis.isOpen_euclideanBall b)
      (PParabolic.Analysis.isBounded_euclideanBall b) tau htime.1 (fun z => u z+1) G
      hraw hpaths hpath hbound eta heta hceta hsupp heta01 (K/(b-a))
      (div_nonneg hK.le hgap.le) hgrad S hS.le hsTau
    have hJmono : (∫ z in PParabolic.euclideanBall (n := n) b ×ˢ Ioo 0 tau,
        (u z+1)^(p.val-2+delta)) ≤ coldMoment (fun z => u z+1) b ((2:ℝ)^p.val) (p.val-2+delta) :=
      integral_mono_measure (Measure.restrict_mono (prod_mono Subset.rfl htimeSub) le_rfl)
        hfullNonneg hlow
    have hbudgetFull : E*(∫ z in PParabolic.euclideanBall (n := n) b ×ˢ Ioo 0 tau,
        (u z+1)^(delta-2)*‖G z‖^p.val*(eta z.1)^p.val) ≤
        (N/E^(p.val-1))*(K/(b-a))^p.val*
          coldMoment (fun z => u z+1) b ((2:ℝ)^p.val) (p.val-2+delta)+
        (N/(E*delta))*(S*p.val) := by
      have hcoef : 0 ≤ (N/E^(p.val-1))*(K/(b-a))^p.val := by positivity
      have hh := mul_le_mul_of_nonneg_left hJmono hcoef
      exact hbudget.trans (add_le_add hh le_rfl)
    have hpow : (K/(b-a))^p.val = K^p.val*(b-a)^(-p.val) := by
      rw [Real.div_rpow hK.le hgap.le,Real.rpow_neg hgap.le]
      ring
    have hfinal : (∫ z in PParabolic.euclideanBall (n := n) b ×ˢ Ioo 0 tau,
        (u z+1)^(delta-2)*‖G z‖^p.val*(eta z.1)^p.val) ≤
        C0+C1*(b-a)^(-p.val)*
          coldMoment (fun z => u z+1) b ((2:ℝ)^p.val) (p.val-2+delta) := by
      calc
        _ ≤ ((N/E^(p.val-1))*(K/(b-a))^p.val*
            coldMoment (fun z => u z+1) b ((2:ℝ)^p.val) (p.val-2+delta)+
            (N/(E*delta))*(S*p.val))/E := by
          apply (le_div_iff₀ hE).mpr
          simpa only [mul_comm] using hbudgetFull
        _ = _ := by rw [hpow]; dsimp only [C0,C1]; ring
    refine ⟨ht.1,ht.2.1.trans hSC,hgradInt,?_⟩
    apply hfinal.trans
    exact add_le_add hC0C (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC1C (Real.rpow_nonneg hgap.le _)) hJ0)



/-- Assuming the bounded energy trace (`htrace`) and cold-tail estimate (`hcold`),
there are cutoffs with the stated derivative and terminal moment bounds. -/
private theorem exists_cold_seed_terminal_frozen_clause (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma) :
    let delta := sigma/(2+2*sigma)
    ∃ C : ℝ, 0 < C ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G →
      coldTail p.val sigma u →
      let v := fun z => u z+1
      ∀ a b : ℝ, 7/4 ≤ a → a < b → b ≤ 2 →
        ∃ eta : PParabolic.Space n → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) eta ∧ HasCompactSupport eta ∧
          tsupport eta ⊆ PParabolic.euclideanBall (n := n) b ∧
          (∀ x, 0 ≤ eta x ∧ eta x ≤ 1) ∧
          (∀ x ∈ PParabolic.euclideanBall (n := n) a, eta x = 1) ∧
          (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient eta x‖ ≤ C/(b-a)) ∧
          ∀ᵐ tau ∂volume.restrict (Ioo 0 ((2 : ℝ)^p.val)),
            (∫ x in PParabolic.euclideanBall (n := n) b, (v (x,tau))^delta*(eta x)^p.val) ≤ C ∧
            (∫ z in PParabolic.euclideanBall (n := n) b ×ˢ Ioo 0 tau,
              (v z)^(delta-2)*‖G z‖^p.val*(eta z.1)^p.val) ≤
              C+C*(b-a)^(-p.val)*coldMoment v b ((2 : ℝ)^p.val) (p.val-2+delta) := by
  dsimp only
  obtain ⟨C,hC,hTerminal⟩ := exists_cold_seed_terminal_constants n hn p hp sigma hsigma
  refine ⟨C,hC,?_⟩
  intro u G htrace hcold a b ha hab hb
  obtain ⟨eta,heta,hcompact,hsupp,h01,h1,hgrad,_hlower,hSlices⟩ :=
    hTerminal u G htrace hcold a b ha hab hb
  refine ⟨eta,heta,hcompact,hsupp,h01,h1,hgrad,?_⟩
  filter_upwards [hSlices] with tau ht
  exact ⟨ht.2.1,ht.2.2.2⟩


private theorem cold_nested_integral_ofReal
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (σ : Measure (α × β))
    (hmeasure : μ.prod ν = σ) (f : α × β → ℝ)
    (hint : Integrable f σ) (hnonneg : ∀ᵐ z ∂σ, 0 ≤ f z)
    [SFinite μ] [SFinite ν] :
    (∫⁻ y, ∫⁻ x, ENNReal.ofReal (f (x,y)) ∂μ ∂ν) =
      ENNReal.ofReal (∫ z, f z ∂σ) := by
  have hintProd : Integrable f (μ.prod ν) := by rw [hmeasure]; exact hint
  have hnonnegProd : ∀ᵐ z ∂(μ.prod ν), 0 ≤ f z := by rw [hmeasure]; exact hnonneg
  have hmeas : AEMeasurable (fun z => ENNReal.ofReal (f z)) (μ.prod ν) :=
    hintProd.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  calc
    _ = ∫⁻ z, ENNReal.ofReal (f z) ∂(μ.prod ν) :=
      (MeasureTheory.lintegral_prod_symm
        (fun z => ENNReal.ofReal (f z)) hmeas).symm
    _ = ∫⁻ z, ENNReal.ofReal (f z) ∂σ := by rw [hmeasure]
    _ = ENNReal.ofReal (∫ z, f z ∂σ) :=
      (ofReal_integral_eq_lintegral_ofReal hint hnonneg).symm

private theorem cold_integrated_gradient_budget
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p delta E S B cA cB : ℝ) (W V : α → ℝ)
    (hW : Integrable W μ) (hV : Integrable V μ)
    (henergy : (abs (delta-1))*(∫ z, W z ∂μ) ≤
      (E/(abs (delta-1))^(p-1)*B^p*(∫ z, V z ∂μ))+
        E/(abs (delta-1)*delta)*(S*p))
    (hdelta1 : delta < 1) (hcA : 0 ≤ cA) :
    (∫ z, 2^p*(cA*W z+cB*B^p*V z) ∂μ) ≤
      2^p*(cA*((E/(abs (delta-1))^(p-1)*B^p*(∫ z, V z ∂μ)+
        E/(abs (delta-1)*delta)*(S*p))/abs (delta-1))+
        cB*B^p*(∫ z, V z ∂μ)) := by
  have habs : 0 < abs (delta-1) := by
    rw [abs_of_neg (by linarith [hdelta1])]
    linarith [hdelta1]
  have hWbound : (∫ z, W z ∂μ) ≤
      (E/(abs (delta-1))^(p-1)*B^p*(∫ z, V z ∂μ)+
        E/(abs (delta-1)*delta)*(S*p))/abs (delta-1) := by
    apply (le_div_iff₀ habs).2
    simpa [mul_comm] using henergy
  have h1 := hW.const_mul cA
  have h2 := hV.const_mul (cB*B^p)
  have heq : (∫ z, 2^p*(cA*W z+cB*B^p*V z) ∂μ) =
      2^p*(cA*(∫ z, W z ∂μ)+cB*B^p*(∫ z, V z ∂μ)) := by
    calc
      _ = 2^p*(∫ z, cA*W z+cB*B^p*V z ∂μ) := by rw [integral_const_mul]
      _ = 2^p*((∫ z, cA*W z ∂μ)+(∫ z, cB*B^p*V z ∂μ)) := by
        rw [integral_add h1 h2]
      _ = _ := by rw [integral_const_mul,integral_const_mul]
  rw [heq]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hWbound hcA) le_rfl)
    (Real.rpow_nonneg (by norm_num) p)

private theorem cold_seed_gn_energy_real_stage
    {F E Cgn S c0 c1 gap p n J : ℝ}
    (hF : F ≤ Cgn*E*S^(p/n))
    (hE : E ≤ c0+c1*gap^(-p)*J)
    (hCgn : 0 ≤ Cgn) (hS : 0 ≤ S) :
    F ≤ Cgn*S^(p/n)*c0+Cgn*S^(p/n)*c1*gap^(-p)*J := by
  have hcoeff : 0 ≤ Cgn*S^(p/n) :=
    mul_nonneg hCgn (Real.rpow_nonneg hS _)
  calc
    F ≤ Cgn*E*S^(p/n) := hF
    _ = (Cgn*S^(p/n))*E := by ring
    _ ≤ (Cgn*S^(p/n))*(c0+c1*gap^(-p)*J) :=
      mul_le_mul_of_nonneg_left hE hcoeff
    _ = Cgn*S^(p/n)*c0+Cgn*S^(p/n)*c1*gap^(-p)*J := by ring

private theorem cold_seed_equal_constant_stage
    {F J C0 C1 gap p : ℝ}
    (hF : F ≤ C0+C1*gap^(-p)*J)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hJ : 0 ≤ J) (hgap : 0 < gap) :
    ∃ C : ℝ, 0 < C ∧ F ≤ C+C*gap^(-p)*J := by
  let C : ℝ := C0+C1+1
  have hC : 0 < C := by dsimp [C]; linarith
  have hC0C : C0 ≤ C := by dsimp [C]; linarith
  have hC1C : C1 ≤ C := by dsimp [C]; linarith
  have hcoef : 0 ≤ gap^(-p)*J :=
    mul_nonneg (Real.rpow_nonneg hgap.le _) hJ
  refine ⟨C,hC,?_⟩
  apply hF.trans
  apply add_le_add hC0C
  calc
    C1*gap^(-p)*J = C1*(gap^(-p)*J) := by ring
    _ ≤ C*(gap^(-p)*J) := mul_le_mul_of_nonneg_right hC1C hcoef
    _ = C*gap^(-p)*J := by ring

private theorem cold_seed_preYoung_real_stage
    {F E J Cgn S c0 c1 gap p n : ℝ}
    (hF : F ≤ Cgn*E*S^(p/n))
    (hE : E ≤ c0+c1*gap^(-p)*J)
    (hCgn : 0 ≤ Cgn) (hS : 0 ≤ S) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (hgap : 0 < gap) (hJ : 0 ≤ J) :
    ∃ C : ℝ, 0 < C ∧ F ≤ C+C*gap^(-p)*J := by
  have hraw := cold_seed_gn_energy_real_stage hF hE hCgn hS
  have h0 : 0 ≤ Cgn*S^(p/n)*c0 :=
    mul_nonneg (mul_nonneg hCgn (Real.rpow_nonneg hS _)) hc0
  have h1 : 0 ≤ Cgn*S^(p/n)*c1 :=
    mul_nonneg (mul_nonneg hCgn (Real.rpow_nonneg hS _)) hc1
  exact cold_seed_equal_constant_stage hraw h0 h1 hJ hgap

private theorem cold_seed_transformed_slices_gn_hypothesis_stage
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hDbounded : Bornology.IsBounded D)
    (r : ℝ) (hr1 : 1 < r) (hrP : r < p.val) (hrN : r < (n:ℝ))
    (hrT : r < p.val*(n:ℝ)/(p.val+(n:ℝ)))
    (d : ℝ) (hd : 0 < d) (hd2 : d ≤ 2) (B0 : ℝ) (hB0 : 0 ≤ B0)
    (nu : Measure ℝ) (f : ℝ → PParabolic.Space n → ℝ)
    (g : ℝ → PParabolic.Space n → PParabolic.HilbertVec n)
    (hslices : ∀ᵐ t ∂nu, ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
      f t =ᵐ[volume.restrict D] w.toW1pFunction.toFun ∧
      g t =ᵐ[volume.restrict D]
        (fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)))
    (hbound : ∀ᵐ t ∂nu, ∀ᵐ x ∂volume.restrict D,
      0 ≤ f t x ∧ f t x ≤ B0)
    (hM : essSup (fun t => ∫⁻ x, ‖f t x‖ₑ^d ∂volume.restrict D) nu ≠ ⊤) :
    let C : ℝ :=
      (((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) r : ℝ≥0∞) *
        (n:ℝ≥0∞)*ENNReal.ofReal ((p.val+2*p.val/(n:ℝ))/
          (r*(n:ℝ)/((n:ℝ)-r)))+1)^p.val).toReal
    0 < C ∧
      (∫⁻ t, ∫⁻ x, ‖f t x‖ₑ^(p.val+p.val*d/(n:ℝ))
        ∂volume.restrict D ∂nu) ≤
        ENNReal.ofReal C *
          (∫⁻ t, ∫⁻ x, ‖g t x‖ₑ^p.val ∂volume.restrict D ∂nu) *
          (essSup (fun t => ∫⁻ x, ‖f t x‖ₑ^d ∂volume.restrict D) nu)^
            (p.val/(n:ℝ)) := by
  exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_parabolic_gn_zeroTrace_real hn p hp hD hDbounded r hr1 hrP hrN hrT
    d hd hd2 B0 hB0 nu f g hslices hbound hM

private theorem cold_seed_hole_filling_stage {X : ℝ → ℝ} {A K B : ℝ}
    (hA : 0 < A) (hK : 0 < K)
    (hbound : ∀ r ∈ Ico (7/4:ℝ) 2, X r ≤ B)
    (hstep : ∀ a b : ℝ, 7/4 ≤ a → a < b → b ≤ 2 →
      X a ≤ (1/2:ℝ)*X b+K*(b-a)^(-A)) :
    ∃ C : ℝ, 0 < C ∧ X (7/4) ≤ C := by
  obtain ⟨lam, hlam0, hlam1, hsmall⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.exists_hole_filling_ratio
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1) hA
  have h := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radius_hole_filling
    (M := X) (sigma := (7/4:ℝ)) (rho := 2) (theta := (1/2:ℝ))
    (b := A) (C := K) (B := B) (lambda := lam)
    (by norm_num : (7/4:ℝ) < 2) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1) hlam0 hlam1 hsmall hbound
    (by
      intro r s hr hrs hs
      exact hstep r s hr hrs hs.le)
  refine ⟨K*(2-(7/4:ℝ))^(-A)*(1-lam)^(-A)/
    (1-(1/2:ℝ)*lam^(-A)), ?_, ?_⟩
  · positivity
  · simpa only [sub_pos.mpr (by norm_num : (7/4:ℝ)<2)] using h

private theorem cold_seed_young_absorption_stage
    {F X J K0 K1 D gap p t A : ℝ}
    (hpre : F ≤ K0+K1*gap^(-p)*J)
    (hholder : J ≤ D*X^t)
    (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hD : 0 ≤ D)
    (hX : 0 ≤ X) (hgap : 0 < gap) (hgap1 : gap ≤ 1)
    (hA : 0 < A) (ht : 0 < t) (ht1 : t < 1)
    (hscale : A*(1-t)=p) :
    ∃ C : ℝ, 0 < C ∧ F ≤ (1/2:ℝ)*X+C*gap^(-A) := by
  obtain ⟨CY,hCY,hYoung⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.exists_interpolation_absorption_constant ht ht1
  let K : ℝ := K1*D
  let g : ℝ := (1-t)⁻¹
  let Y : ℝ := K^g*gap^(-A)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hg : 0 < g := by dsimp [g]; exact inv_pos.mpr (sub_pos.mpr ht1)
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg hgap.le _)
  have hgprod : g*(1-t)=1 := by
    dsimp [g]
    field_simp [ne_of_gt (sub_pos.mpr ht1)]
  have hYpow : Y^(1-t)=K*gap^(-p) := by
    dsimp [Y]
    rw [Real.mul_rpow (Real.rpow_nonneg hK _) (Real.rpow_nonneg hgap.le _)]
    rw [← Real.rpow_mul hK, hgprod, Real.rpow_one]
    rw [← Real.rpow_mul hgap.le]
    congr 2
    nlinarith only [hscale]
  have hxy : K1*gap^(-p)*J ≤ X^t*Y^(1-t) := by
    have hcoef : 0 ≤ K1*gap^(-p) := mul_nonneg hK1 (Real.rpow_nonneg hgap.le _)
    calc
      K1*gap^(-p)*J ≤ K1*gap^(-p)*(D*X^t) := mul_le_mul_of_nonneg_left hholder hcoef
      _ = X^t*(K*gap^(-p)) := by dsimp [K]; ring
      _ = X^t*Y^(1-t) := by rw [hYpow]
  have hYoungXY := hYoung X Y hX hY
  have hbase : gap^A ≤ 1 := by
    calc
      gap^A ≤ (1:ℝ)^A := Real.rpow_le_rpow hgap.le hgap1 hA.le
      _ = 1 := by simp
  have hgapPow : 1 ≤ gap^(-A) := by
    rw [Real.rpow_neg hgap.le]
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hgap A)).2
    simpa only [one_mul] using hbase
  have hK0le : K0 ≤ K0*gap^(-A) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hgapPow hK0
  let C : ℝ := K0+CY*K^g+1
  have hC : 0 < C := by dsimp [C]; positivity
  have hcoeff : K0+CY*K^g ≤ C := by dsimp [C]; linarith
  have herr : K0+CY*Y ≤ C*gap^(-A) := by
    calc
      K0+CY*Y = K0+CY*K^g*gap^(-A) := by dsimp [Y]; ring
      _ ≤ K0*gap^(-A)+CY*K^g*gap^(-A) :=
        add_le_add hK0le le_rfl
      _ = (K0+CY*K^g)*gap^(-A) := by ring
      _ ≤ C*gap^(-A) := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hgap.le _)
  refine ⟨C,hC,?_⟩
  calc
    F ≤ K0+K1*gap^(-p)*J := hpre
    _ ≤ K0+((1/2:ℝ)*X+CY*Y) := add_le_add le_rfl (hxy.trans hYoungXY)
    _ = (1/2:ℝ)*X+(K0+CY*Y) := by ring
    _ ≤ (1/2:ℝ)*X+C*gap^(-A) := add_le_add le_rfl herr

private theorem cold_seed_geometric_summable_stage {A theta : ℝ}
    (hA : 0 < A) (htheta : (2:ℝ)^(-1/A) < theta) (htheta1 : theta < 1) :
    Summable (fun j : ℕ => (2:ℝ)^(-(j:ℝ)) *
      ((7/4+(1-theta^(j+1))/4)-(7/4+(1-theta^j)/4))^(-A)) := by
  have htheta0 : 0 < theta := lt_trans (Real.rpow_pos_of_pos (by norm_num) _) htheta
  have hpow : (1/2:ℝ) < theta^A := by
    have hh := Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _)
      htheta hA
    have hid : ((2:ℝ)^(-1/A))^A = (1/2:ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0:ℝ)≤2), show (-1/A)*A = -1 by
        field_simp [ne_of_gt hA], Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
      norm_num
    rw [hid] at hh
    exact hh
  have hinv : (theta^A)⁻¹ < 2 := by
    rw [inv_eq_one_div]
    apply (div_lt_iff₀ (Real.rpow_pos_of_pos htheta0 A)).2
    nlinarith only [hpow]
  have hratio : 0 < (1/2:ℝ)*theta^(-A) ∧
      (1/2:ℝ)*theta^(-A) < 1 := by
    constructor
    · exact mul_pos (by norm_num) (Real.rpow_pos_of_pos htheta0 _)
    · rw [Real.rpow_neg htheta0.le]
      nlinarith only [hinv]
  have hc : 0 < (1-theta)/4 := by positivity
  have htwo (j : ℕ) : (2:ℝ)^(-(j:ℝ)) = (1/2:ℝ)^j := by
    rw [show -(j:ℝ)=(-1)*(j:ℝ) by ring,
      Real.rpow_mul (by norm_num : (0:ℝ)≤2), Real.rpow_natCast,
      Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hgap (j : ℕ) :
      (7/4+(1-theta^(j+1))/4)-(7/4+(1-theta^j)/4) =
        ((1-theta)/4)*theta^j := by
    rw [pow_succ]
    ring
  have hterm (j : ℕ) :
      (2:ℝ)^(-(j:ℝ)) *
        ((7/4+(1-theta^(j+1))/4)-(7/4+(1-theta^j)/4))^(-A) =
      ((1-theta)/4)^(-A) * ((1/2:ℝ)*theta^(-A))^j := by
    rw [htwo, hgap]
    have hsplit : (((1-theta)/4)*theta^j)^(-A) =
        ((1-theta)/4)^(-A)*(theta^j)^(-A) :=
      Real.mul_rpow hc.le (pow_nonneg htheta0.le j)
    rw [hsplit]
    have hpowNat : (theta^j)^(-A) = (theta^(-A))^j := by
      calc
        (theta^j)^(-A) = (theta^(j:ℝ))^(-A) := by rw [← Real.rpow_natCast]
        _ = theta^((j:ℝ)*(-A)) := by rw [← Real.rpow_mul htheta0.le]
        _ = theta^((-A)*(j:ℝ)) := by rw [mul_comm]
        _ = (theta^(-A))^(j:ℝ) := by rw [Real.rpow_mul htheta0.le]
        _ = (theta^(-A))^j := by rw [Real.rpow_natCast]
    rw [hpowNat]
    calc
      _ = ((1-theta)/4)^(-A)*((1/2:ℝ)^j*(theta^(-A))^j) := by ring
      _ = _ := by rw [← mul_pow]
  have hpowS : Summable (fun j : ℕ => ((1/2:ℝ)*theta^(-A))^j) := by
    have hn : ‖(1/2:ℝ)*theta^(-A)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos hratio.1]
      exact hratio.2
    simpa only [pow_zero, one_mul] using
      (summable_pow_mul_geometric_of_norm_lt_one 0 hn)
  have hconst := hpowS.mul_left (((1-theta)/4)^(-A))
  apply hconst.congr
  intro j
  exact (hterm j).symm

private theorem cold_seed_terminal_term_tendsto_stage {X : ℝ → ℝ}
    {theta B : ℝ}
    (hX0 : ∀ j : ℕ, 0 ≤ X (7/4+(1-theta^j)/4))
    (hXB : ∀ j : ℕ, X (7/4+(1-theta^j)/4) ≤ B) :
    Tendsto (fun m : ℕ => (2:ℝ)^(-(m:ℝ))*
      X (7/4+(1-theta^m)/4)) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun m : ℕ => (1/2:ℝ)^m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1)
  have htwo (m : ℕ) : (2:ℝ)^(-(m:ℝ)) = (1/2:ℝ)^m := by
    rw [show -(m:ℝ)=(-1)*(m:ℝ) by ring,
      Real.rpow_mul (by norm_num : (0:ℝ)≤2), Real.rpow_natCast,
      Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
    norm_num
  have hupper : Tendsto (fun m : ℕ => (1/2:ℝ)^m*B) atTop (𝓝 (0*B)) :=
    hhalf.mul_const B
  have hle : ∀ᶠ m : ℕ in atTop,
      (0:ℝ) ≤ (1/2:ℝ)^m*X (7/4+(1-theta^m)/4) ∧
      (1/2:ℝ)^m*X (7/4+(1-theta^m)/4) ≤ (1/2:ℝ)^m*B := by
    filter_upwards with m
    constructor
    · exact mul_nonneg (by positivity) (hX0 m)
    · exact mul_le_mul_of_nonneg_left (hXB m) (by positivity)
  have hz := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto (fun _ : ℕ => (0:ℝ)*B) atTop (𝓝 (0*B)) by simp)
    hupper (hle.mono fun _ h => by simpa only [zero_mul] using h.1)
      (hle.mono fun _ h => h.2)
  simpa only [htwo, zero_mul] using hz


private theorem cold_seed_ennreal_gn_to_real_stage
    {F E S Cgn p n : ℝ} {L G M : ℝ≥0∞}
    (_hF0 : 0 ≤ F) (hE0 : 0 ≤ E) (hS0 : 0 ≤ S) (hC0 : 0 ≤ Cgn)
    (hpN : 0 ≤ p/n) (hL : ENNReal.ofReal F ≤ L)
    (hGN : L ≤ ENNReal.ofReal Cgn * G * M^(p/n))
    (hG : G ≤ ENNReal.ofReal E) (hM : M ≤ ENNReal.ofReal S) :
    F ≤ Cgn*E*S^(p/n) := by
  have hMp : M^(p/n) ≤ (ENNReal.ofReal S)^(p/n) :=
    ENNReal.rpow_le_rpow hM hpN
  have hprod : L ≤ ENNReal.ofReal Cgn * ENNReal.ofReal E *
      (ENNReal.ofReal S)^(p/n) := by
    calc
      L ≤ ENNReal.ofReal Cgn * G * M^(p/n) := hGN
      _ ≤ ENNReal.ofReal Cgn * ENNReal.ofReal E *
          (ENNReal.ofReal S)^(p/n) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hG (by positivity)) hMp
          (by positivity) (by positivity)
  have htarget : ENNReal.ofReal F ≤
      ENNReal.ofReal (Cgn*E*S^(p/n)) := by
    calc
      ENNReal.ofReal F ≤ L := hL
      _ ≤ ENNReal.ofReal Cgn * ENNReal.ofReal E *
          (ENNReal.ofReal S)^(p/n) := hprod
      _ = ENNReal.ofReal (Cgn*E*S^(p/n)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hS0 hpN,
          ENNReal.ofReal_mul (mul_nonneg hC0 hE0),
          ENNReal.ofReal_mul hC0]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC0 hE0)
    (Real.rpow_nonneg hS0 _))).1 htarget


private theorem cold_seed_plateau_to_GN_lintegral_stage
    (n : ℕ) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {a T : ℝ} {eta : PParabolic.Space n → ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} {f : PParabolic.Space n × ℝ → ℝ}
    {alpha beta kappa r q : ℝ}
    (hq : q = kappa*p.val) (hr : r = kappa*alpha) (hq0 : 0 ≤ q)
    (hball : PParabolic.euclideanBall (n := n) a ⊆ D)
    (hplateau : ∀ x ∈ PParabolic.euclideanBall (n := n) a, eta x = 1)
    (hf : ∀ z, f z = v z^(alpha/p.val)*eta z.1^(beta/p.val))
    (hInt : Integrable (fun z => v z^r)
      (volume.restrict (PParabolic.euclideanBall (n := n) a ×ˢ Ioo 0 T)))
    (hV : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) a ×ˢ Ioo 0 T), 1 ≤ v z) :
    ENNReal.ofReal (coldMoment v a T r) ≤
      ∫⁻ z in D ×ˢ Ioo 0 T, ‖f z‖ₑ^q := by
  let Qinner : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall a ×ˢ Ioo 0 T
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo 0 T
  have hInnerMeas : MeasurableSet Qinner :=
    (PParabolic.Analysis.isOpen_euclideanBall a).measurableSet.prod measurableSet_Ioo
  have hVnonneg : ∀ᵐ z ∂volume.restrict Qinner, 0 ≤ v z := by
    filter_upwards [hV] with z hz
    linarith
  have hpoint : ∀ᵐ z ∂volume.restrict Qinner,
      ENNReal.ofReal (v z^r) = ‖f z‖ₑ^q := by
    filter_upwards [hV,ae_restrict_mem hInnerMeas] with z hz hzmem
    have hv0 : 0 ≤ v z := by linarith
    have hphi1 : eta z.1 = 1 := hplateau z.1 hzmem.1
    have hpower := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_inner_power p alpha beta kappa (v z)
      (eta z.1) hv0 hphi1
    rw [hphi1] at hpower
    have hf0 : 0 ≤ f z := by
      rw [hf z]
      positivity
    have hreal : f z^q = v z^r := by
      rw [hf z,hphi1,Real.one_rpow,mul_one,hq,hr]
      simpa only [Real.one_rpow, mul_one] using hpower
    rw [Real.enorm_eq_ofReal_abs,abs_of_nonneg hf0,
      ENNReal.ofReal_rpow_of_nonneg hf0 hq0]
    exact congrArg ENNReal.ofReal hreal.symm
  have hpowNonneg : ∀ᵐ z ∂volume.restrict Qinner, 0 ≤ v z^r := by
    filter_upwards [hV] with z hz
    exact Real.rpow_nonneg (by linarith) _
  have hmomentOfReal : ENNReal.ofReal (coldMoment v a T r) =
      ∫⁻ z in Qinner, ENNReal.ofReal (v z^r) := by
    simpa [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldMoment,Qinner] using
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt hpowNonneg)
  have hsubset : Qinner ⊆ Q := by
    intro z hz
    exact ⟨hball hz.1,hz.2⟩
  rw [hmomentOfReal]
  calc
    (∫⁻ z in Qinner, ENNReal.ofReal (v z^r)) =
        ∫⁻ z in Qinner, ‖f z‖ₑ^q := lintegral_congr_ae hpoint
    _ ≤ ∫⁻ z in Q, ‖f z‖ₑ^q := MeasureTheory.lintegral_mono_set hsubset


private theorem cold_seed_plateau_from_outer_integrability_stage
    (n : ℕ) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {a T : ℝ}
    {eta : PParabolic.Space n → ℝ} {v f : PParabolic.Space n × ℝ → ℝ}
    {alpha beta kappa r q : ℝ}
    (hq : q = kappa*p.val) (hr : r = kappa*alpha) (hq0 : 0 ≤ q)
    (hball : PParabolic.euclideanBall (n := n) a ⊆ D)
    (hplateau : ∀ x ∈ PParabolic.euclideanBall (n := n) a, eta x = 1)
    (hf : ∀ z, f z = v z^(alpha/p.val)*eta z.1^(beta/p.val))
    (hInt : Integrable (fun z => v z^r)
      (volume.restrict (D ×ˢ Ioo 0 T)))
    (hV : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo 0 T), 1 ≤ v z) :
    ENNReal.ofReal (coldMoment v a T r) ≤
      ∫⁻ z in D ×ˢ Ioo 0 T, ‖f z‖ₑ^q := by
  let Qinner : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall a ×ˢ Ioo 0 T
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo 0 T
  have hsubset : Qinner ⊆ Q := by
    intro z hz
    exact ⟨hball hz.1,hz.2⟩
  have hmeasure : volume.restrict Qinner ≤ volume.restrict Q :=
    Measure.restrict_mono hsubset le_rfl
  have hIntInner : Integrable (fun z => v z^r) (volume.restrict Qinner) :=
    hInt.mono_measure hmeasure
  have hVinner : ∀ᵐ z ∂volume.restrict Qinner, 1 ≤ v z :=
    ae_mono hmeasure hV
  exact cold_seed_plateau_to_GN_lintegral_stage n p hq hr hq0 hball
    hplateau hf hIntInner hVinner

private theorem cold_seed_preYoung_concrete_data_stage
    {F E J Cgn S c0 c1 gap p n : ℝ} {L G M : ℝ≥0∞}
    (_hF0 : 0 ≤ F) (hE0 : 0 ≤ E) (hS0 : 0 ≤ S)
    (hCgn : 0 ≤ Cgn) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (hgap : 0 < gap) (hJ : 0 ≤ J) (hpN : 0 ≤ p/n)
    (hF : ENNReal.ofReal F ≤ L)
    (hGN : L ≤ ENNReal.ofReal Cgn * G * M^(p/n))
    (hG : G ≤ ENNReal.ofReal E) (hM : M ≤ ENNReal.ofReal S)
    (hE : E ≤ c0+c1*gap^(-p)*J) :
    ∃ C : ℝ, 0 < C ∧ F ≤ C+C*gap^(-p)*J := by
  have hFE : F ≤ Cgn*E*S^(p/n) :=
    cold_seed_ennreal_gn_to_real_stage _hF0 hE0 hS0 hCgn hpN hF hGN hG hM
  exact cold_seed_preYoung_real_stage hFE hE hCgn (by positivity) hc0 hc1 hgap hJ


private theorem cold_seed_uniform_moment_bound_stage
    {n : ℕ} (T r : ℝ) (hr : 0 < r) (v : PParabolic.Space n × ℝ → ℝ) (L : ℝ)
    (hInt : Integrable (fun z => v z^r)
      (volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 T)))
    (hRange : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 T), 1 ≤ v z ∧ v z ≤ L) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc (7/4:ℝ) 2,
      0 ≤ coldMoment v s T r ∧ coldMoment v s T r ≤ B := by
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall 2 ×ˢ Ioo 0 T
  let Bv : ℝ := max L 1
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) 2)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) 2).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo 0 T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hQprod : volume.restrict Q =
      (volume.restrict (PParabolic.euclideanBall (n := n) 2)).prod (volume.restrict (Ioo 0 T)) := by
    dsimp [Q]
    rw [Measure.volume_eq_prod (PParabolic.Space n) ℝ,← Measure.prod_restrict]
  let : IsFiniteMeasure (volume.restrict Q) := hQprod.symm ▸ inferInstance
  let B : ℝ := ∫ z in Q, Bv^r
  have hBv0 : 0 ≤ Bv := by dsimp [Bv]; positivity
  have hBv1 : 1 ≤ Bv := by dsimp [Bv]; exact le_max_right _ _
  have hVnonneg : ∀ᵐ z ∂volume.restrict Q, 0 ≤ v z^r := by
    filter_upwards [hRange] with z hz
    exact Real.rpow_nonneg (zero_le_one.trans hz.1) _
  have hVbound : ∀ᵐ z ∂volume.restrict Q, v z^r ≤ Bv^r := by
    filter_upwards [hRange] with z hz
    exact Real.rpow_le_rpow (zero_le_one.trans hz.1) (le_trans hz.2 (le_max_left L 1)) hr.le
  have hB0 : 0 ≤ B := by
    dsimp [B]
    exact integral_nonneg_of_ae (ae_of_all _ (fun _ => Real.rpow_nonneg hBv0 _))
  refine ⟨B,hB0,?_⟩
  intro s hs
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) s)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) s).measure_lt_top.ne
  have hSprod : volume.restrict (PParabolic.euclideanBall (n := n) s ×ˢ Ioo 0 T) =
      (volume.restrict (PParabolic.euclideanBall (n := n) s)).prod (volume.restrict (Ioo 0 T)) := by
    rw [Measure.volume_eq_prod (PParabolic.Space n) ℝ,← Measure.prod_restrict]
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) s ×ˢ Ioo 0 T)) :=
    hSprod.symm ▸ inferInstance
  have hsub : PParabolic.euclideanBall (n := n) s ×ˢ Ioo 0 T ⊆ Q := by
    apply Set.prod_mono _ Subset.rfl
    intro x hx
    exact lt_of_lt_of_le hx hs.2
  have hmu : volume.restrict (PParabolic.euclideanBall (n := n) s ×ˢ Ioo 0 T) ≤
      volume.restrict Q := Measure.restrict_mono hsub le_rfl
  have hIntS : Integrable (fun z => v z^r)
      (volume.restrict (PParabolic.euclideanBall (n := n) s ×ˢ Ioo 0 T)) :=
    hInt.mono_measure hmu
  have hnonnegS : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) s ×ˢ Ioo 0 T), 0 ≤ v z^r :=
    ae_mono hmu hVnonneg
  have hboundS : ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) s ×ˢ Ioo 0 T), v z^r ≤ Bv^r :=
    ae_mono hmu hVbound
  have hconstInt : Integrable (fun _ : PParabolic.Space n × ℝ => Bv^r)
      (volume.restrict (PParabolic.euclideanBall (n := n) s ×ˢ Ioo 0 T)) :=
    integrable_const _
  have hupper : coldMoment v s T r ≤ B := by
    dsimp [PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldMoment,B,Q]
    calc
      (∫ z in PParabolic.euclideanBall s ×ˢ Ioo 0 T, v z^r) ≤
          ∫ z in PParabolic.euclideanBall s ×ˢ Ioo 0 T, Bv^r :=
        integral_mono_ae hIntS hconstInt hboundS
      _ ≤ ∫ z in Q, Bv^r := integral_mono_measure hmu
        (ae_of_all _ (fun _ => Real.rpow_nonneg hBv0 _)) (integrable_const _)
  have hlower : 0 ≤ coldMoment v s T r := by
    apply integral_nonneg_of_ae
    exact hnonnegS
  exact ⟨hlower,hupper⟩

private theorem cold_seed_hole_fill_and_limits_stage
    {X : ℝ → ℝ} {A K B : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hBound : ∀ s ∈ Icc (7/4:ℝ) 2, 0 ≤ X s ∧ X s ≤ B)
    (hstep : ∀ a b : ℝ, 7/4 ≤ a → a < b → b ≤ 2 →
      X a ≤ (1/2:ℝ)*X b+K*(b-a)^(-A)) :
    ∃ C : ℝ, 0 < C ∧ X (7/4) ≤ C ∧
      ∀ theta : ℝ, (2:ℝ)^(-1/A) < theta → theta < 1 →
        Summable (fun j : ℕ => (2:ℝ)^(-(j:ℝ)) *
          ((7/4+(1-theta^(j+1))/4)-(7/4+(1-theta^j)/4))^(-A)) ∧
        Tendsto (fun m : ℕ => (2:ℝ)^(-(m:ℝ))*
          X (7/4+(1-theta^m)/4)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hseed⟩ := cold_seed_hole_filling_stage hA hK
    (fun s hs => (hBound s ⟨hs.1,hs.2.le⟩).2) hstep
  refine ⟨C,hC,hseed,?_⟩
  intro theta htheta htheta1
  have htheta0 : 0 < theta := lt_trans
    (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) htheta
  have htheta_le : theta ≤ 1 := le_of_lt htheta1
  have hseq (j : ℕ) : 7/4+(1-theta^j)/4 ∈ Icc (7/4:ℝ) 2 := by
    constructor
    · have hj : theta^j ≤ 1 := pow_le_one₀ htheta0.le htheta_le
      nlinarith only [hj]
    · have hj : 0 ≤ theta^j := pow_nonneg htheta0.le j
      nlinarith only [hj]
  have hX0 (j : ℕ) : 0 ≤ X (7/4+(1-theta^j)/4) := (hBound _ (hseq j)).1
  have hXB (j : ℕ) : X (7/4+(1-theta^j)/4) ≤ B := (hBound _ (hseq j)).2
  exact ⟨cold_seed_geometric_summable_stage hA htheta htheta1,
    cold_seed_terminal_term_tendsto_stage hX0 hXB⟩


private theorem cold_seed_negative_energy_to_transformed_budget_stage
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (p delta N S K gap cA cB : ℝ) (W V : α → ℝ)
    (hW : Integrable W μ) (hV : Integrable V μ)
    (hdelta1 : delta < 1)
    (hK : 0 ≤ K) (hcA : 0 ≤ cA)
    (hgap : 0 < gap)
    (henergy : (abs (delta-1))*(∫ z, W z ∂μ) ≤
      (N/(abs (delta-1))^(p-1)*(K/gap)^p*(∫ z, V z ∂μ))+
        N/(abs (delta-1)*delta)*(S*p)) :
    let c0 := 2^p*cA*(N/(abs (delta-1)*delta)*(S*p))/abs (delta-1)
    let c1 := 2^p*(cA*(N/(abs (delta-1))^(p-1)/abs (delta-1))*K^p+cB*K^p)
    ∫ z, 2^p*(cA*W z+cB*(K/gap)^p*V z) ∂μ ≤
      c0+c1*gap^(-p)*(∫ z, V z ∂μ) := by
  dsimp only
  have hmain := cold_integrated_gradient_budget μ p delta N S (K/gap) cA cB W V
    hW hV henergy hdelta1 hcA
  have hgapPos : 0 < abs (delta-1) := by
    rw [abs_of_neg (by linarith : delta-1<0)]
    linarith
  have hpow : (K/gap)^p = K^p*gap^(-p) := by
    rw [Real.div_rpow hK hgap.le,Real.rpow_neg hgap.le]
    ring
  have hrhs :
      2^p*(cA*((N/(abs (delta-1))^(p-1)*(K/gap)^p*(∫ z, V z ∂μ)+
        N/(abs (delta-1)*delta)*(S*p))/abs (delta-1))+
        cB*(K/gap)^p*(∫ z, V z ∂μ)) =
      2^p*cA*(N/(abs (delta-1)*delta)*(S*p))/abs (delta-1)+
        (2^p*(cA*(N/(abs (delta-1))^(p-1)/abs (delta-1))*K^p+
          cB*K^p))*gap^(-p)*(∫ z, V z ∂μ) := by
    rw [hpow]
    ring
  calc
    (∫ z, 2^p*(cA*W z+cB*(K/gap)^p*V z) ∂μ) ≤
        2^p*(cA*((N/(abs (delta-1))^(p-1)*(K/gap)^p*(∫ z, V z ∂μ)+
          N/(abs (delta-1)*delta)*(S*p))/abs (delta-1))+
          cB*(K/gap)^p*(∫ z, V z ∂μ)) := hmain
    _ = _ := hrhs


/-- Assuming positive constants (`hA`, `hK`), the bounded scale estimates
(`hBound`), and the recurrence (`hstep`), the initial value is bounded and the
associated source series converges. -/
private theorem cold_hole_filling_with_limits
    {X : ℝ → ℝ} {A K B : ℝ}
    (hA : 0 < A) (hK : 0 < K) (hBound : ∀ s ∈ Icc (7/4:ℝ) 2,
      0 ≤ X s ∧ X s ≤ B)
    (hstep : ∀ a b : ℝ, 7/4 ≤ a → a < b → b ≤ 2 →
      X a ≤ (1/2:ℝ)*X b+K*(b-a)^(-A)) :
    ∃ C : ℝ, 0 < C ∧ X (7/4) ≤ C ∧
      ∀ theta : ℝ, (2:ℝ)^(-1/A) < theta → theta < 1 →
        Summable (fun j : ℕ => (2:ℝ)^(-(j:ℝ)) *
          ((7/4+(1-theta^(j+1))/4)-(7/4+(1-theta^j)/4))^(-A)) ∧
        Tendsto (fun m : ℕ => (2:ℝ)^(-(m:ℝ))*
          X (7/4+(1-theta^m)/4)) atTop (𝓝 0) :=
  cold_seed_hole_fill_and_limits_stage hA hK hBound hstep


private theorem cold_seed_shared_constant_stage
    {F J : ℝ → ℝ} {A p X0 Ct Cp Cy Cs : ℝ}
    {Terminal : ℝ → ℝ → ℝ → Prop}
    (hCt : 0 < Ct) (hCp : 0 < Cp) (hCy : 0 < Cy) (hCs : 0 < Cs)
    (hTerminalMono : ∀ c d a b, c ≤ d → Terminal c a b → Terminal d a b)
    (hTerminal : ∀ a b, 7/4 ≤ a → a < b → b ≤ 2 → Terminal Ct a b)
    (hPre : ∀ a b, 7/4 ≤ a → a < b → b ≤ 2 →
      F a ≤ Cp+Cp*(b-a)^(-p)*J b)
    (hJ0 : ∀ b ∈ Icc (7/4:ℝ) 2, 0 ≤ J b)
    (hYoung : ∀ a b, 7/4 ≤ a → a < b → b ≤ 2 →
      F a ≤ (1/2:ℝ)*F b+Cy*(b-a)^(-A))
    (hSeed : X0 ≤ Cs) :
    ∃ C : ℝ, 0 < C ∧
      (∀ a b, 7/4 ≤ a → a < b → b ≤ 2 →
        Terminal C a b ∧
        F a ≤ C+C*(b-a)^(-p)*J b ∧
        F a ≤ (1/2:ℝ)*F b+C*(b-a)^(-A)) ∧ X0 ≤ C := by
  let C : ℝ := Ct+Cp+Cy+Cs+1
  have hC : 0 < C := by dsimp [C]; linarith
  have hCtC : Ct ≤ C := by dsimp [C]; linarith
  have hCpC : Cp ≤ C := by dsimp [C]; linarith
  have hCyC : Cy ≤ C := by dsimp [C]; linarith
  have hCsC : Cs ≤ C := by dsimp [C]; linarith
  refine ⟨C,hC,?_,?_⟩
  · intro a b ha hab hb
    have hgap : 0 < b-a := sub_pos.mpr hab
    have hbLower : 7/4 ≤ b := le_trans ha hab.le
    have hfactor : 0 ≤ (b-a)^(-p)*J b :=
      mul_nonneg (Real.rpow_nonneg hgap.le _) (hJ0 b ⟨hbLower,hb⟩)
    refine ⟨hTerminalMono Ct C a b hCtC (hTerminal a b ha hab hb),?_,?_⟩
    · calc
        F a ≤ Cp+Cp*(b-a)^(-p)*J b := hPre a b ha hab hb
        _ ≤ C+C*(b-a)^(-p)*J b := by
          apply add_le_add hCpC
          calc
            Cp*(b-a)^(-p)*J b = Cp*((b-a)^(-p)*J b) := by ring
            _ ≤ C*((b-a)^(-p)*J b) := mul_le_mul_of_nonneg_right hCpC hfactor
            _ = C*(b-a)^(-p)*J b := by ring
    · calc
        F a ≤ (1/2:ℝ)*F b+Cy*(b-a)^(-A) := hYoung a b ha hab hb
        _ ≤ (1/2:ℝ)*F b+C*(b-a)^(-A) := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hCyC
            (Real.rpow_nonneg hgap.le _))
  · exact hSeed.trans hCsC


private theorem cold_seed_preYoung_real_fixed_stage
    {F E J Cgn S c0 c1 gap p n : ℝ}
    (hF : F ≤ Cgn*E*S^(p/n))
    (hE : E ≤ c0+c1*gap^(-p)*J)
    (hCgn : 0 ≤ Cgn) (hS : 0 ≤ S) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1)
    (hgap : 0 < gap) (hJ : 0 ≤ J) :
    let C := Cgn*S^(p/n)*c0+Cgn*S^(p/n)*c1+1
    0 < C ∧ F ≤ C+C*gap^(-p)*J := by
  have hraw := cold_seed_gn_energy_real_stage hF hE hCgn hS
  have h0 : 0 ≤ Cgn*S^(p/n)*c0 :=
    mul_nonneg (mul_nonneg hCgn (Real.rpow_nonneg hS _)) hc0
  have h1 : 0 ≤ Cgn*S^(p/n)*c1 :=
    mul_nonneg (mul_nonneg hCgn (Real.rpow_nonneg hS _)) hc1
  let C : ℝ := Cgn*S^(p/n)*c0+Cgn*S^(p/n)*c1+1
  have hC : 0 < C := by dsimp [C]; linarith
  have h0C : Cgn*S^(p/n)*c0 ≤ C := by dsimp [C]; linarith
  have h1C : Cgn*S^(p/n)*c1 ≤ C := by dsimp [C]; linarith
  have hfactor : 0 ≤ gap^(-p)*J :=
    mul_nonneg (Real.rpow_nonneg hgap.le _) hJ
  refine ⟨hC,?_⟩
  calc
    F ≤ Cgn*S^(p/n)*c0+Cgn*S^(p/n)*c1*gap^(-p)*J := hraw
    _ ≤ C+C*gap^(-p)*J := by
      apply add_le_add h0C
      calc
        Cgn*S^(p/n)*c1*gap^(-p)*J =
            (Cgn*S^(p/n)*c1)*(gap^(-p)*J) := by ring
        _ ≤ C*(gap^(-p)*J) := mul_le_mul_of_nonneg_right h1C hfactor
        _ = C*gap^(-p)*J := by ring




/-- Finite-measure interpolation between two moments, with all exponents
explicit in the resulting estimate. -/
private theorem cold_seed_moment_holder_stage
    {X : Type*} [MeasurableSpace X] {mu : Measure X} [IsFiniteMeasure mu]
    (f : X → ℝ) (q r : ℝ) (hq : 0 < q) (hqr : q < r)
    (hf0 : ∀ᵐ x ∂mu, 0 ≤ f x)
    (hfr : Integrable (fun x => f x^r) mu) :
    (∫ x, f x^q ∂mu) ≤
      (∫ x, f x^r ∂mu)^(q/r) * (mu univ).toReal^(1-q/r) := by
  have hr : 0 < r := lt_trans hq hqr
  have ht0 : 0 < q/r := div_pos hq hr
  have ht1 : q/r < 1 := (div_lt_one hr).2 hqr
  have hfR0 : ∀ᵐ x ∂mu, 0 ≤ f x^r := hf0.mono fun _ hx => Real.rpow_nonneg hx _
  have hOne0 : ∀ᵐ x ∂mu, 0 ≤ (1:ℝ) := Eventually.of_forall fun _ => zero_le_one
  have hOneInt : Integrable (fun _ : X => (1:ℝ)) mu := integrable_const 1
  have hHolder := PParabolic.Regularity.Internal.LocalEnergy.Entropy.integral_rpow_mul_rpow_le
    (μ := mu) (f := fun x => f x^r) (g := fun _ => (1:ℝ)) ht0 ht1
    hfR0 hOne0 hfr hOneInt
  have hpow : ∀ᵐ x ∂mu,
      (f x^r)^(q/r) * (1:ℝ)^(1-q/r) = f x^q := by
    filter_upwards [hf0] with x hx
    rw [Real.one_rpow, ← Real.rpow_mul hx]
    field_simp [hr.ne']
  have hOneIntegral : (∫ _ : X, (1:ℝ) ∂mu) = (mu univ).toReal := by
    rw [integral_const]
    simp only [smul_eq_mul, mul_one, Measure.real]
  rw [integral_congr_ae hpow, hOneIntegral] at hHolder
  exact hHolder


private theorem cold_norm_add_rpow_structural {E : Type*} [NormedAddCommGroup E]
    (A B : E) (q : ℝ) (hq : 0 ≤ q) :
    ‖A+B‖^q ≤ 2^q*(‖A‖^q+‖B‖^q) := by
  have hsum : ‖A+B‖ ≤ 2*max ‖A‖ ‖B‖ := by
    have hA := le_max_left ‖A‖ ‖B‖
    have hB := le_max_right ‖A‖ ‖B‖
    exact (norm_add_le _ _).trans (by linarith only [hA,hB])
  have hmax : (max ‖A‖ ‖B‖)^q ≤ ‖A‖^q+‖B‖^q := by
    rcases le_total ‖A‖ ‖B‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg _) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _)
  calc
    _ ≤ (2*max ‖A‖ ‖B‖)^q := Real.rpow_le_rpow (norm_nonneg _) hsum hq
    _ = 2^q*(max ‖A‖ ‖B‖)^q := Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)


/-- Young absorption with an explicit coefficient chosen independently of the
moment functions. -/
private theorem cold_seed_young_absorption_fixed_stage
    {F X J K0 K1 D gap p t A CY C : ℝ}
    (hpre : F ≤ K0+K1*gap^(-p)*J)
    (hholder : J ≤ D*X^t)
    (hK0 : 0 ≤ K0) (hK1 : 0 ≤ K1) (hD : 0 ≤ D)
    (hX : 0 ≤ X) (hgap : 0 < gap) (hgap1 : gap ≤ 1)
    (hA : 0 < A) (_ht : 0 < t) (ht1 : t < 1)
    (hscale : A*(1-t)=p)
    (hYoung : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      x^t*y^(1-t) ≤ (1/2:ℝ)*x+CY*y)
    (hC : C=K0+CY*(K1*D)^((1-t)⁻¹)+1) :
    F ≤ (1/2:ℝ)*X+C*gap^(-A) := by
  let K : ℝ := K1*D
  let g : ℝ := (1-t)⁻¹
  let Y : ℝ := K^g*gap^(-A)
  have hK : 0 ≤ K := by dsimp [K]; exact mul_nonneg hK1 hD
  have hg : 0 < g := by dsimp [g]; exact inv_pos.mpr (sub_pos.mpr ht1)
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg hgap.le _)
  have hgprod : g*(1-t)=1 := by
    dsimp [g]
    field_simp [ne_of_gt (sub_pos.mpr ht1)]
  have hExp : (-A)*(1-t) = -p := by rw [← hscale]; ring
  have hYpow : Y^(1-t)=K*gap^(-p) := by
    dsimp [Y]
    rw [Real.mul_rpow (Real.rpow_nonneg hK _) (Real.rpow_nonneg hgap.le _)]
    rw [← Real.rpow_mul hK, ← Real.rpow_mul hgap.le,
      hgprod, Real.rpow_one, hExp]
  have hxy : K1*gap^(-p)*J ≤ X^t*Y^(1-t) := by
    have hcoef : 0 ≤ K1*gap^(-p) :=
      mul_nonneg hK1 (Real.rpow_nonneg hgap.le _)
    calc
      K1*gap^(-p)*J ≤ K1*gap^(-p)*(D*X^t) :=
        mul_le_mul_of_nonneg_left hholder hcoef
      _ = X^t*(K*gap^(-p)) := by dsimp [K]; ring
      _ = X^t*Y^(1-t) := by rw [hYpow]
  have hYoungXY := hYoung X Y hX hY
  have hbase : gap^A ≤ 1 := by
    calc
      gap^A ≤ (1:ℝ)^A := Real.rpow_le_rpow hgap.le hgap1 hA.le
      _ = 1 := by simp
  have hgapPow : 1 ≤ gap^(-A) := by
    rw [Real.rpow_neg hgap.le, inv_eq_one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hgap A)).2
    simpa only [one_mul] using hbase
  have hK0le : K0 ≤ K0*gap^(-A) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hgapPow hK0
  have herr : K0+CY*Y ≤ C*gap^(-A) := by
    calc
      K0+CY*Y = K0+CY*K^g*gap^(-A) := by dsimp [Y]; ring
      _ ≤ K0*gap^(-A)+CY*K^g*gap^(-A) := add_le_add hK0le le_rfl
      _ = (K0+CY*K^g)*gap^(-A) := by ring
      _ ≤ C*gap^(-A) := by
        rw [hC]
        dsimp [K,g]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hgap.le _)
        exact le_add_of_nonneg_right zero_le_one
  calc
    F ≤ K0+K1*gap^(-p)*J := hpre
    _ ≤ K0+((1/2:ℝ)*X+CY*Y) := add_le_add le_rfl (hxy.trans hYoungXY)
    _ = (1/2:ℝ)*X+(K0+CY*Y) := by ring
    _ ≤ (1/2:ℝ)*X+C*gap^(-A) := add_le_add le_rfl herr

/-- Assuming the radius recurrence (`hstep`), the bound (`hbound`), and the
contraction conditions (`hlam0`, `hlam1`, `hsmall`), the initial-radius estimate
holds for the prescribed ratio. -/
private theorem cold_seed_hole_filling_fixed_ratio_stage
    {X : ℝ → ℝ} {A K B lam : ℝ}
    (_hA : 0 < A) (_hK : 0 < K)
    (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (hsmall : (1/2:ℝ)*lam^(-A) < 1)
    (hbound : ∀ r ∈ Ico (7/4:ℝ) 2, X r ≤ B)
    (hstep : ∀ a b : ℝ, 7/4 ≤ a → a < b → b ≤ 2 →
      X a ≤ (1/2:ℝ)*X b+K*(b-a)^(-A)) :
    X (7/4) ≤ K*(2-(7/4:ℝ))^(-A)*(1-lam)^(-A)/
      (1-(1/2:ℝ)*lam^(-A)) := by
  have h := PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.radius_hole_filling
    (M := X) (sigma := (7/4:ℝ)) (rho := 2) (theta := (1/2:ℝ))
    (b := A) (C := K) (B := B) (lambda := lam)
    (by norm_num : (7/4:ℝ)<2) (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (1/2:ℝ)<1) hlam0 hlam1 hsmall hbound
    (by intro r s hr hrs hs; exact hstep r s hr hrs hs.le)
  simpa only [sub_pos.mpr (by norm_num : (7/4:ℝ)<2)] using h


private theorem cold_seed_plateau_nested_stage
    (n : ℕ) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} {a T : ℝ}
    {eta : PParabolic.Space n → ℝ} {v f : PParabolic.Space n × ℝ → ℝ}
    {alpha beta kappa r q : ℝ}
    (hq : q = kappa*p.val) (hr : r = kappa*alpha) (hq0 : 0 ≤ q)
    (hball : PParabolic.euclideanBall (n := n) a ⊆ D)
    (hplateau : ∀ x ∈ PParabolic.euclideanBall (n := n) a, eta x = 1)
    (hf : ∀ z, f z = v z^(alpha/p.val)*eta z.1^(beta/p.val))
    (hInt : Integrable (fun z => v z^r)
      (volume.restrict (D ×ˢ Ioo 0 T)))
    (hV : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo 0 T), 1 ≤ v z)
    (hfm : AEStronglyMeasurable f (volume.restrict (D ×ˢ Ioo 0 T))) :
    ENNReal.ofReal (coldMoment v a T r) ≤
      ∫⁻ t in Ioo 0 T, ∫⁻ x in D, ‖f (x,t)‖ₑ^q := by
  have hp := cold_seed_plateau_from_outer_integrability_stage n p hq hr hq0
    hball hplateau hf hInt hV
  have hmu : volume.restrict (D ×ˢ Ioo 0 T) =
      (volume.restrict D).prod (volume.restrict (Ioo 0 T)) := by
    rw [Measure.volume_eq_prod (PParabolic.Space n) ℝ, ← Measure.prod_restrict]
  have hm : AEMeasurable (fun z => ‖f z‖ₑ^q)
      ((volume.restrict D).prod (volume.restrict (Ioo 0 T))) := by
    rw [← hmu]
    exact hfm.aemeasurable.enorm.pow_const q
  apply hp.trans_eq
  rw [hmu]
  exact lintegral_prod_symm (fun z => ‖f z‖ₑ^q) hm

private theorem cold_seed_energy_coefficients_nonneg
    {p delta N S K cA cB : ℝ} (hp : 0 < p) (hd : 0 < delta)
    (hd1 : delta < 1) (hN : 0 ≤ N) (hS : 0 ≤ S) (hK : 0 ≤ K)
    (hcA : 0 ≤ cA) (hcB : 0 ≤ cB) :
    0 ≤ 2^p*cA*(N/(abs (delta-1)*delta)*(S*p))/abs (delta-1) ∧
    0 ≤ 2^p*(cA*(N/(abs (delta-1))^(p-1)/abs (delta-1))*K^p+cB*K^p) := by
  have he : 0 < abs (delta-1) := abs_pos.mpr (ne_of_lt (sub_neg.mpr hd1))
  constructor <;> positivity

private theorem cold_seed_preYoung_bound_stage (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma)
    (delta r : ℝ) (hdeltaEq : delta = sigma/(2+2*sigma))
    (hr : r = p.val-2+delta*(1+p.val/n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2:ℝ)^p.val) u G →
      coldTail p.val sigma u →
      ∀ a b : ℝ, 7/4 ≤ a → a < b → b ≤ 2 →
        coldMoment (fun z => u z+1) a ((2:ℝ)^p.val) r ≤
          C+C*(b-a)^(-p.val)*coldMoment (fun z => u z+1) b
            ((2:ℝ)^p.val) (p.val-2+delta) := by
  let epsilon : ℝ := delta-1
  let alpha : ℝ := p.val-1+epsilon
  let beta : ℝ := p.val*alpha/(1+epsilon)
  let d : ℝ := p.val*(1+epsilon)/alpha
  have hdelta : 0 < delta := by rw [hdeltaEq]; positivity
  have hdelta1 : delta < 1 := by
    rw [hdeltaEq]
    apply (div_lt_one (by positivity : 0 < 2+2*sigma)).2
    linarith
  obtain ⟨Cterm,hCterm,hterm⟩ :=
    exists_cold_seed_terminal_constants n hn p hp sigma hsigma
  obtain ⟨Cenergy,hCenergy,henergy⟩ :=
    exists_terminal_weighted_energy_constant n hn p hp delta
      hdelta hdelta1
  obtain ⟨Csmall,hCsmall,hsmall⟩ :=
    exists_cold_small_moment_from_trace_constant n hn p sigma hsigma
  obtain ⟨rGN,hrGN1,hrGNP,hrGNN,hrGNT⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_gn_subcritical_exponent n hn p hp
  have he0 : -1 < epsilon := by dsimp [epsilon]; linarith
  have he1 : epsilon < 0 := by dsimp [epsilon]; linarith
  have hparam := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_power_parameters n hn p hp epsilon he0 he1
  rcases hparam with ⟨halpha,hbeta,hd,hd2,hd1,hd2id,hid1,hid2,hid3,hid4⟩
  let kappa : ℝ := 1+p.val*(1+epsilon)/((n:ℝ)*alpha)
  let Acoef : ℝ := alpha/p.val
  let Bcoef : ℝ := beta/p.val
  let cA : ℝ := Acoef^p.val
  let cB : ℝ := Bcoef^p.val
  have hcA : 0 ≤ cA := Real.rpow_nonneg (div_nonneg halpha.le p.pos.le) _
  have hcB : 0 ≤ cB := Real.rpow_nonneg (by
    exact le_trans (by norm_num : (0:ℝ)≤1) hbeta.le) _
  obtain ⟨Cgn,hCgnDef⟩ : ∃ X : ℝ, X =
      (((SNormLESNormFDerivOfEqConst ℝ (volume : Measure (PParabolic.Space n)) rGN : ℝ≥0∞) *
        (n:ℝ≥0∞)*ENNReal.ofReal ((p.val+2*p.val/(n:ℝ))/
          (rGN*(n:ℝ)/((n:ℝ)-rGN)))+1)^p.val).toReal := ⟨_,rfl⟩
  have hCgn0 : 0 ≤ Cgn := by rw [hCgnDef]; exact ENNReal.toReal_nonneg
  obtain ⟨c0,hc0Def⟩ : ∃ X : ℝ, X =
      2^p.val*cA*(Cenergy/(abs (delta-1)*delta)*(Csmall*p.val))/abs (delta-1) := ⟨_,rfl⟩
  obtain ⟨c1,hc1Def⟩ : ∃ X : ℝ, X =
      2^p.val*(cA*(Cenergy/(abs (delta-1))^(p.val-1)/abs (delta-1))*Cterm^p.val+
        cB*Cterm^p.val) := ⟨_,rfl⟩
  have hcoeff := cold_seed_energy_coefficients_nonneg p.pos hdelta hdelta1
    hCenergy.le hCsmall.le hCterm.le hcA hcB
  have hc0 : 0 ≤ c0 := by rw [hc0Def]; exact hcoeff.1
  have hc1 : 0 ≤ c1 := by rw [hc1Def]; exact hcoeff.2
  obtain ⟨Cpre,hCpreDef⟩ : ∃ X : ℝ,
      X = Cgn*Csmall^(p.val/(n:ℝ))*c0+Cgn*Csmall^(p.val/(n:ℝ))*c1+1 := ⟨_,rfl⟩
  have hCgS : 0 ≤ Cgn*Csmall^(p.val/(n:ℝ)) :=
    mul_nonneg hCgn0 (Real.rpow_nonneg hCsmall.le _)
  have hC : 0 < Cpre := by
    rw [hCpreDef]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg (mul_nonneg hCgS hc0) (mul_nonneg hCgS hc1)) zero_lt_one
  refine ⟨Cpre,hC,?_⟩
  intro u G htrace hcold a b ha hab hb
  have hgap : 0 < b-a := sub_pos.mpr hab
  obtain ⟨eta,heta,hcompact,hsupp,h01,hplateau,hgrad,hLow,hSlices⟩ :=
    hterm u G htrace hcold a b ha hab hb
  let T : ℝ := (2:ℝ)^p.val
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall b
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioo 0 T
  let v : PParabolic.Space n × ℝ → ℝ := fun z => u z+1
  have hD8 : closure D ⊆ PParabolic.euclideanBall (n := n) 8 := by
    dsimp [D]
    exact PParabolic.Regularity.Internal.LocalEnergy.Degenerate.source_ball_closure_subset (by linarith : b < 8)
  have hrawGlobal := HasBoundedEnergyTrace.shifted_raw_supersolution htrace
  have hVU : D ×ˢ Ioo 0 T ⊆
      ({x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo 0 T) := by
    intro z hz
    exact ⟨by simpa only [PParabolic.euclideanBall] using hD8 (subset_closure hz.1),hz.2⟩
  have hraw : PParabolic.IsWeakSupersolutionWith p Q v G := by
    have hh := hrawGlobal.restrict_open hVU ((PParabolic.Analysis.isOpen_euclideanBall b).prod isOpen_Ioo)
    simpa only [Q,D,T,v] using hh
  have hpembed : 2*(n:ℝ)/((n:ℝ)+2) < p.val :=
    PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp
  have hsourceGlobal := HasBoundedEnergyTrace.shifted_source_paths htrace hp hpembed
  have hpaths : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hpembed D 0 T v G := by
    intro E hE hEb hEc hED s t h0s hst ht
    have hD8sub : closure E ⊆ PParabolic.euclideanBall 8 := by
      intro x hx
      exact hD8 (subset_closure (hED hx))
    exact hsourceGlobal E hE hEb hEc hD8sub s t h0s hst ht
  have hpath : PParabolic.Regularity.Internal.LocalEnergy.Degenerate.coldLocalL2Path D 0 T v :=
    HasBoundedEnergyTrace.shifted_l2_path htrace hD8
  obtain ⟨Lglobal,hLglobal⟩ := HasBoundedEnergyTrace.shifted_range htrace
  have hmeasure : volume.restrict Q ≤ volume.restrict
      ({x : PParabolic.Space n | PParabolic.spatialLength x < 8} ×ˢ Ioo 0 T) := by
    apply Measure.restrict_mono hVU
    exact le_rfl
  have hbound : ∃ L : ℝ, ∀ᵐ z ∂volume.restrict Q,
      1 ≤ v z ∧ v z ≤ L :=
    ⟨Lglobal,hLglobal.filter_mono (ae_mono hmeasure)⟩
  have hsmallSlices := hsmall u G htrace hcold
  have hsmallEnergy : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫⁻ x in D, ENNReal.ofReal (v (x,t)^delta*eta x^p.val)) ≤
        ENNReal.ofReal Csmall := by
    filter_upwards [hsmallSlices] with t ht
    have htint := ht.1
    have hsmallInt : Integrable (fun x => v (x,t)^delta)
        (volume.restrict (PParabolic.euclideanBall (n := n) 2)) := by
      change Integrable (fun x => (u (x,t)+1)^(sigma/(2+2*sigma)))
        (volume.restrict (PParabolic.euclideanBall (n := n) 2)) at htint
      simpa only [v,hdeltaEq] using htint
    have hsmallBound : (∫ x in PParabolic.euclideanBall (n := n) 2,
        v (x,t)^delta) ≤ Csmall := by
      simpa only [v,hdeltaEq] using ht.2.1
    have hweighted := weighted_slice_of_small_moment p hb
      (fun x => v (x,t)^delta) hsmallInt
      (ht.2.2.mono fun x hx => Real.rpow_nonneg (zero_le_one.trans hx) _)
      hsmallBound eta heta.continuous h01
    simpa only [v,D,T] using hweighted.2.2
  let Bcut : ℝ := Cterm/(b-a)
  have hBcut : 0 ≤ Bcut := by dsimp [Bcut]; positivity
  have hgradCut : ∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient eta x‖ ≤ Bcut := by
    intro x
    simpa only [Bcut] using hgrad x
  obtain ⟨hLowerIntegrable,hWeightedIntegrable,hEnergyBudget⟩ :=
    henergy D (PParabolic.Analysis.isOpen_euclideanBall b) (PParabolic.Analysis.isBounded_euclideanBall b) T
      (by dsimp [T]; positivity) v G hraw hpaths hpath hbound eta heta hcompact
      (by simpa only [D] using hsupp) h01 Bcut hBcut hgradCut Csmall
      hCsmall.le hsmallEnergy
  let phi : PParabolic.Space n × ℝ → ℝ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest eta (fun _ : ℝ => (1:ℝ))
  have htheta : ContDiff ℝ (⊤ : ℕ∞) (fun _ : ℝ => (1:ℝ)) := contDiff_const
  have hphiC : ContDiff ℝ (⊤ : ℕ∞) phi :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.contDiff_productTest heta htheta
  have hphiC1 : ContDiffOn ℝ 1 phi (Set.univ ×ˢ Ioo 0 T) :=
    (hphiC.of_le (by norm_num)).contDiffOn
  have hphi0 : ∀ x t, t ∈ Ioo 0 T → 0 ≤ phi (x,t) := by
    intro x t ht
    dsimp [phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest]
    exact mul_nonneg (h01 x).1 (by norm_num)
  have hphiSupport : ∀ t ∈ Ioo 0 T,
      tsupport (fun x => phi (x,t)) ⊆ tsupport eta := by
    intro t ht
    change tsupport (fun x => eta x*1) ⊆ tsupport eta
    have heq : (fun x => eta x*1) = eta := by funext x; simp
    simpa only [heq] using (Set.Subset.rfl : tsupport eta ⊆ tsupport eta)
  have hlocal : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D 0 T v G :=
    PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_raw_supersolution_local_energy p hraw
  obtain ⟨L,hL⟩ := hbound
  have hCylinderEq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 T = volume.restrict Q := by
    dsimp [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Q]
    rw [Measure.volume_eq_prod (PParabolic.Space n) ℝ,← Measure.prod_restrict]
  have hrange : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D 0 T, 1 ≤ v z ∧ v z ≤ L := by
    rw [hCylinderEq]
    exact hL
  have hbetaOverP : beta/p.val = alpha/(1+epsilon) := by
    dsimp [beta,alpha]
    field_simp [p.pos.ne',show 1+epsilon ≠ 0 by linarith]
  let f : PParabolic.Space n × ℝ → ℝ := fun z =>
    v z^(alpha/p.val)*phi z^(beta/p.val)
  let HA : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    ((alpha/p.val)*v z^(alpha/p.val-1)*(phi z)^(beta/p.val)) • G z
  let HB : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z =>
    ((beta/p.val)*v z^(alpha/p.val)*(phi z)^(beta/p.val-1)) •
      PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z
  let H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => HA z+HB z
  let fTime : ℝ → PParabolic.Space n → ℝ := fun t x => f (x,t)
  let gTime : ℝ → PParabolic.Space n → PParabolic.HilbertVec n := fun t x => H (x,t)
  have hslicesSource := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_transformed_w10_slices_common_support
    hn p hp (D:=D) (U:=D) (K:=tsupport eta) (t0:=0) (T:=T) (epsilon:=epsilon)
    (L:=L) (v:=v) (phi:=phi) (G:=G) hlocal (by positivity)
    (PParabolic.Analysis.isOpen_euclideanBall b) Set.Subset.rfl hcompact hsupp he0 he1 hrange
    hphiC1 (fun x t ht => hphi0 x t ht)
    (fun t ht => hphiSupport t ht)
  have hslices : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∃ w : PParabolic.FunctionSpaces.W10pFunction D p.q,
        fTime t =ᵐ[volume.restrict D] w.toW1pFunction.toFun ∧
        gTime t =ᵐ[volume.restrict D]
          (fun x => PParabolic.HilbertVec.ofVec (w.toW1pFunction.grad x)) := by
    filter_upwards [hslicesSource] with t ht
    obtain ⟨w,hwval,hwgrad⟩ := ht
    refine ⟨w,?_,?_⟩
    · filter_upwards [hwval] with x hx
      simpa [fTime,f,phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,alpha,beta,hbetaOverP] using hx
    · filter_upwards [hwgrad] with x hx
      simpa [gTime,H,HA,HB,phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,alpha,beta,hbetaOverP] using hx
  let Bv : ℝ := max L 1
  have hBv : 1 ≤ Bv := by dsimp [Bv]; exact le_max_right _ _
  have hBv0 : 0 ≤ Bv := by linarith
  let Bf : ℝ := Bv^(alpha/p.val)
  have hBf0 : 0 ≤ Bf := by dsimp [Bf]; positivity
  have halpha : 0 < alpha := by simpa [alpha] using halpha
  have hfBoundProduct : ∀ᵐ z ∂volume.restrict Q, 0 ≤ f z ∧ f z ≤ Bf := by
    filter_upwards [hL] with z hz
    have hv0 : 0 ≤ v z := by dsimp [v]; linarith [hz.1]
    have hvB : v z ≤ Bv := le_trans hz.2 (le_max_left L 1)
    have hphi01 : 0 ≤ phi z ∧ phi z ≤ 1 := by
      simpa only [phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,mul_one] using h01 z.1
    have hvpow : v z^(alpha/p.val) ≤ Bv^(alpha/p.val) :=
      Real.rpow_le_rpow hv0 hvB (div_nonneg halpha.le p.pos.le)
    have hphipow : phi z^(beta/p.val) ≤ 1 :=
      Real.rpow_le_one hphi01.1 hphi01.2 (by positivity)
    have hphipow0 : 0 ≤ phi z^(beta/p.val) := Real.rpow_nonneg hphi01.1 _
    refine ⟨mul_nonneg (Real.rpow_nonneg hv0 _) hphipow0,?_⟩
    dsimp [f,Bf]
    calc
      v z^(alpha/p.val)*phi z^(beta/p.val) ≤
          Bv^(alpha/p.val)*1 :=
        mul_le_mul hvpow hphipow hphipow0 (Real.rpow_nonneg hBv0 _)
      _ = Bv^(alpha/p.val) := by ring
  have hfBoundSections : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict D, 0 ≤ fTime t x ∧ fTime t x ≤ Bf := by
    have hprod : ∀ᵐ z ∂(volume.restrict D).prod
        (volume.restrict (Ioo 0 T)), 0 ≤ f z ∧ f z ≤ Bf := by
      have heq : volume.restrict Q = (volume.restrict D).prod
          (volume.restrict (Ioo 0 T)) := by
        simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hCylinderEq.symm
      exact heq.symm ▸ hfBoundProduct
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hprod
  have hMfinite := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_essSup_moment_finite_of_bounded_slices
    (PParabolic.Analysis.isBounded_euclideanBall b) d Bf (by simpa [d] using hd) hBf0
    (volume.restrict (Ioo 0 T)) fTime hfBoundSections
  have hpar := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_parabolic_gn_zeroTrace_real hn p hp
    (PParabolic.Analysis.isOpen_euclideanBall b) (PParabolic.Analysis.isBounded_euclideanBall b)
    rGN hrGN1 hrGNP hrGNN hrGNT d (by simpa [d] using hd)
    (by simpa [d] using hd2.le) Bf hBf0 (volume.restrict (Ioo 0 T))
    fTime gTime hslices hfBoundSections hMfinite
  have hprodMeasure : volume.restrict Q = (volume.restrict D).prod
      (volume.restrict (Ioo 0 T)) := by
    simpa only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure] using hCylinderEq.symm
  have hLprod : ∀ᵐ z ∂(volume.restrict D).prod
      (volume.restrict (Ioo 0 T)), 1 ≤ v z := by
    exact hprodMeasure.symm ▸ hL.mono fun z hz => hz.1
  have hLsections : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict D, 1 ≤ v (x,t) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hLprod
  have hMomentSections : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂volume.restrict D,
        ‖fTime t x‖ₑ^d = ENNReal.ofReal
          (v (x,t)^delta*eta x^p.val) := by
    filter_upwards [hLsections] with t ht
    filter_upwards [ht] with x hx
    have hv0 : 0 ≤ v (x,t) := by dsimp [v]; linarith
    have hlow := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_lower_enorm p hp epsilon he0
      (v (x,t)) (eta x) hv0 (h01 x).1
    simpa [fTime,f,phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,alpha,beta,d,
      show 1+epsilon=delta by dsimp [epsilon]; ring] using hlow
  have hTimeMomentBound : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫⁻ x in D, ‖fTime t x‖ₑ^d) ≤ ENNReal.ofReal Csmall := by
    filter_upwards [hMomentSections,hsmallEnergy] with t ht hs
    calc
      (∫⁻ x in D, ‖fTime t x‖ₑ^d) =
          ∫⁻ x in D, ENNReal.ofReal (v (x,t)^delta*eta x^p.val) :=
        lintegral_congr_ae ht
      _ ≤ ENNReal.ofReal Csmall := hs
  have hMbound : essSup (fun t => ∫⁻ x in D, ‖fTime t x‖ₑ^d)
      (volume.restrict (Ioo 0 T)) ≤ ENNReal.ofReal Csmall :=
    essSup_le_of_ae_le _ hTimeMomentBound
  let W : PParabolic.Space n × ℝ → ℝ := fun z =>
    v z^(delta-2)*‖G z‖^p.val*eta z.1^p.val
  let V : PParabolic.Space n × ℝ → ℝ := fun z => v z^(p.val-2+delta)
  have hAlphaEq : alpha = p.val-2+delta := by
    dsimp [alpha,epsilon]
    ring
  have hAcoef : 0 ≤ Acoef := by dsimp [Acoef]; positivity
  have hBcoef : 0 ≤ Bcoef := by dsimp [Bcoef]; positivity
  have hbetaGt : p.val < beta := by
    have hbp : 1 < beta/p.val := by simpa [beta,alpha] using hbeta
    simpa using (lt_div_iff₀ p.pos).1 hbp
  have hbeta0 : 0 < beta := lt_trans p.pos hbetaGt
  have hgradPhi : ∀ z, PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z =
      PParabolic.FunctionSpaces.smoothSpatialGradient eta z.1 := by
    intro z
    simpa [phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest] using
      (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest_spatialGradient heta htheta z)
  have hHAeq : ∀ᵐ z ∂volume.restrict Q, ‖HA z‖^p.val =
      cA*v z^(epsilon-1)*eta z.1^beta*‖G z‖^p.val := by
    filter_upwards [hL] with z hz
    have hv0 : 0 ≤ v z := by
      linarith [hz.1]
    have hphi0' : 0 ≤ phi z := by
      dsimp [phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest]
      exact mul_nonneg (h01 z.1).1 (by norm_num)
    have hscalar : (Acoef*v z^(alpha/p.val-1)*phi z^(beta/p.val))^p.val =
        cA*v z^(epsilon-1)*eta z.1^beta := by
      simpa [Acoef,cA,alpha,phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest] using
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_gradient_power p epsilon beta (v z) (eta z.1)
          hp he0 hv0 (h01 z.1).1)
    dsimp [HA]
    rw [norm_smul, Real.norm_of_nonneg (by positivity :
        0 ≤ Acoef*v z^(alpha/p.val-1)*phi z^(beta/p.val)),
      Real.mul_rpow (by positivity) (norm_nonneg (G z)),hscalar]
  have hHBexact : ∀ᵐ z ∂volume.restrict Q, ‖HB z‖^p.val =
      cB*v z^alpha*eta z.1^(beta-p.val)*
        ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val := by
    filter_upwards [hL] with z hz
    have hv0 : 0 ≤ v z := by
      linarith [hz.1]
    have hphi0' : 0 ≤ phi z := by
      dsimp [phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest]
      exact mul_nonneg (h01 z.1).1 (by norm_num)
    have hscalar : (Bcoef*v z^(alpha/p.val)*phi z^(beta/p.val-1))^p.val =
        cB*v z^alpha*eta z.1^(beta-p.val) := by
      simpa [Bcoef,cB,alpha,phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest] using
        (PParabolic.Regularity.Internal.LocalEnergy.Degenerate.cold_transformed_cutoff_gradient_power p alpha beta (v z)
          (eta z.1) hbeta0.le hv0 (h01 z.1).1)
    dsimp [HB]
    rw [norm_smul, Real.norm_of_nonneg (by positivity :
        0 ≤ Bcoef*v z^(alpha/p.val)*phi z^(beta/p.val-1)),
      Real.mul_rpow (by positivity) (norm_nonneg (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z)),hscalar]
  have hAupper : ∀ᵐ z ∂volume.restrict Q,
      ‖HA z‖^p.val ≤ cA*W z := by
    filter_upwards [hL,hHAeq] with z hz hEq
    have hv0 : 0 ≤ v z := le_trans zero_le_one hz.1
    have hη0 : 0 ≤ eta z.1 := (h01 z.1).1
    have hη1 : eta z.1 ≤ 1 := (h01 z.1).2
    have hetaPow := Real.rpow_le_rpow_of_exponent_ge'
      hη0 hη1 p.pos.le hbetaGt.le
    rw [hEq]
    have hrew : cA*v z^(epsilon-1)*eta z.1^beta*‖G z‖^p.val =
        (cA*v z^(delta-2)*‖G z‖^p.val)*eta z.1^beta := by
      rw [show epsilon-1=delta-2 by dsimp [epsilon]; ring]
      ring
    rw [hrew]
    have hmul := mul_le_mul_of_nonneg_left hetaPow
      (mul_nonneg (mul_nonneg hcA (Real.rpow_nonneg hv0 (delta-2)))
        (Real.rpow_nonneg (norm_nonneg (G z)) p.val))
    calc
      cA*v z^(delta-2)*‖G z‖^p.val*eta z.1^beta ≤
          cA*v z^(delta-2)*‖G z‖^p.val*eta z.1^p.val := hmul
      _ = cA*W z := by simp [W]; ring
  have hBupper : ∀ᵐ z ∂volume.restrict Q,
      ‖HB z‖^p.val ≤ cB*Bcut^p.val*V z := by
    filter_upwards [hL,hHBexact] with z hz hEq
    have hv0 : 0 ≤ v z := by linarith [hz.1]
    have hη0 : 0 ≤ eta z.1 := (h01 z.1).1
    have hη1 : eta z.1 ≤ 1 := (h01 z.1).2
    have hβgap : 0 ≤ beta-p.val := by linarith [hbetaGt]
    have hetaPow : eta z.1^(beta-p.val) ≤ 1 :=
      Real.rpow_le_one hη0 hη1 hβgap
    have hgp : ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val ≤ Bcut^p.val := by
      rw [hgradPhi]
      exact Real.rpow_le_rpow (norm_nonneg _) (hgradCut z.1) p.pos.le
    rw [hEq]
    calc
      cB*v z^alpha*eta z.1^(beta-p.val)*
          ‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient phi z‖^p.val ≤
        cB*v z^alpha*1*Bcut^p.val := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hetaPow
            (mul_nonneg hcB (Real.rpow_nonneg hv0 _))) hgp
            (by positivity) (by positivity)
      _ = cB*Bcut^p.val*V z := by
        rw [hAlphaEq]
        simp [V]
        ring
  let HpowBound : PParabolic.Space n × ℝ → ℝ := fun z =>
    2^p.val*(cA*W z+cB*Bcut^p.val*V z)
  have hHbound : ∀ᵐ z ∂volume.restrict Q, ‖H z‖^p.val ≤ HpowBound z := by
    filter_upwards [hAupper,hBupper] with z hA hB
    dsimp [HpowBound]
    calc
      ‖H z‖^p.val = ‖HA z+HB z‖^p.val := by rfl
      _ ≤ 2^p.val*(‖HA z‖^p.val+‖HB z‖^p.val) :=
        cold_norm_add_rpow_structural _ _ p.val p.pos.le
      _ ≤ 2^p.val*(cA*W z+cB*Bcut^p.val*V z) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hB) (by positivity)
  have hWInt : Integrable W (volume.restrict Q) := by
    simpa only [W] using hWeightedIntegrable
  have hVInt : Integrable V (volume.restrict Q) := by
    simpa only [V] using hLowerIntegrable
  have hSumInt : Integrable (fun z => cA*W z+cB*Bcut^p.val*V z)
      (volume.restrict Q) := by
    have h1 := hWInt.const_mul cA
    have h2 := hVInt.const_mul (cB*Bcut^p.val)
    apply (h1.add h2).congr
    filter_upwards with z
    rfl
  have hHpowBoundInt : Integrable HpowBound (volume.restrict Q) := by
    have hh := hSumInt.const_mul (2^p.val)
    apply hh.congr
    filter_upwards with z
    simp only [HpowBound]
  have hHpowBoundNonneg : ∀ᵐ z ∂volume.restrict Q, 0 ≤ HpowBound z := by
    filter_upwards [hL] with z hz
    have hv0 : 0 ≤ v z := le_trans zero_le_one hz.1
    have hW0 : 0 ≤ W z := by
      simpa only [W] using mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hv0 (delta-2))
          (Real.rpow_nonneg (norm_nonneg (G z)) p.val))
        (Real.rpow_nonneg (h01 z.1).1 p.val)
    have hV0 : 0 ≤ V z := by dsimp only [V]; exact Real.rpow_nonneg hv0 _
    have hcBcut : 0 ≤ cB*Bcut^p.val :=
      mul_nonneg hcB (Real.rpow_nonneg hBcut p.val)
    dsimp only [HpowBound]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (add_nonneg (mul_nonneg hcA hW0) (mul_nonneg hcBcut hV0))
  have hHboundEnorm : ∀ᵐ z ∂volume.restrict Q,
      ‖H z‖ₑ^p.val ≤ ENNReal.ofReal (HpowBound z) := by
    filter_upwards [hHbound,hHpowBoundNonneg] with z hz hnonneg
    have hnorm : ‖H z‖ₑ^p.val = ENNReal.ofReal (‖H z‖^p.val) := by
      rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (H z)) p.pos.le]
    rw [hnorm]
    exact ENNReal.ofReal_le_ofReal hz
  have hHprodBound : ∀ᵐ z ∂(volume.restrict D).prod
      (volume.restrict (Ioo 0 T)),
      ‖H z‖ₑ^p.val ≤ ENNReal.ofReal (HpowBound z) :=
    hprodMeasure.symm ▸ hHboundEnorm
  have hHsections := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hHprodBound
  have hHinnerBound : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (∫⁻ x in D, ‖gTime t x‖ₑ^p.val) ≤
        ∫⁻ x in D, ENNReal.ofReal (HpowBound (x,t)) := by
    filter_upwards [hHsections] with t ht
    exact lintegral_mono_ae ht
  have hHnestedBound :
      (∫⁻ t in Ioo 0 T, ∫⁻ x in D, ‖gTime t x‖ₑ^p.val) ≤
        ∫⁻ t in Ioo 0 T, ∫⁻ x in D, ENNReal.ofReal (HpowBound (x,t)) :=
    lintegral_mono_ae hHinnerBound
  have hHboundProdEq := cold_nested_integral_ofReal
    (volume.restrict D) (volume.restrict (Ioo 0 T)) (volume.restrict Q)
    hprodMeasure.symm HpowBound hHpowBoundInt hHpowBoundNonneg
  have hHnestedReal :
      (∫⁻ t in Ioo 0 T, ∫⁻ x in D, ‖gTime t x‖ₑ^p.val) ≤
        ENNReal.ofReal (∫ z in Q, HpowBound z) := by
    calc
      _ ≤ ∫⁻ t in Ioo 0 T, ∫⁻ x in D,
          ENNReal.ofReal (HpowBound (x,t)) := hHnestedBound
      _ = ENNReal.ofReal (∫ z in Q, HpowBound z) := hHboundProdEq
  have hnPos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpN : 0 ≤ p.val/(n:ℝ) := div_nonneg p.pos.le hnPos.le
  have hq0 : 0 ≤ p.val+p.val*d/(n:ℝ) :=
    add_nonneg p.pos.le (div_nonneg (mul_nonneg p.pos.le hd.le) hnPos.le)
  have hqK : p.val+p.val*d/(n:ℝ) = kappa*p.val := hid4.symm
  have hrK : r = kappa*alpha := by
    calc
      r = p.val-2+delta*(1+p.val/n) := hr
      _ = p.val-1+p.val/n+(1+p.val/n)*epsilon := by dsimp only [epsilon]; ring
      _ = kappa*alpha := hid3.symm
  have hball : PParabolic.euclideanBall (n := n) a ⊆ D := by
    intro x hx
    exact lt_trans hx hab
  have hv1 : ∀ᵐ z ∂volume.restrict Q, 1 ≤ v z := hL.mono fun _ hz => hz.1
  have hHighInt : Integrable (fun z => v z^r) (volume.restrict Q) :=
    HasBoundedEnergyTrace.shifted_power_integrable htrace hb r
  have hfmeas : AEStronglyMeasurable f (volume.restrict Q) := by
    exact (PParabolic.Regularity.Internal.LocalEnergy.Power.aestronglyMeasurable_rpow_of_one_le hraw.1.1 hv1 (alpha/p.val)).mul
      (hphiC.continuous.aemeasurable.pow_const (beta/p.val)).aestronglyMeasurable
  have hfLiteral (z : PParabolic.Space n × ℝ) :
      f z = v z^(alpha/p.val)*eta z.1^(beta/p.val) := by
    simp only [f,phi,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.productTest,mul_one]
  have hFplateau := cold_seed_plateau_nested_stage n p
    (D := D) (a := a) (T := T) (eta := eta) (v := v) (f := f)
    (alpha := alpha) (beta := beta) (kappa := kappa) (r := r)
    (q := p.val+p.val*d/(n:ℝ)) hqK hrK hq0 hball hplateau hfLiteral
    hHighInt hv1 hfmeas
  have hInnerMeasure : volume.restrict (PParabolic.euclideanBall (n := n) a ×ˢ Ioo 0 T) ≤
      volume.restrict Q :=
    Measure.restrict_mono (Set.prod_mono hball Subset.rfl) le_rfl
  have hF0 : 0 ≤ coldMoment v a T r := integral_nonneg_of_ae
    (ae_mono hInnerMeasure (hv1.mono fun _ hz => Real.rpow_nonneg (zero_le_one.trans hz) _))
  have hJ0 : 0 ≤ coldMoment v b T (p.val-2+delta) := integral_nonneg_of_ae
    (hv1.mono fun _ hz => Real.rpow_nonneg (zero_le_one.trans hz) _)
  have hE0 : 0 ≤ ∫ z in Q, HpowBound z := integral_nonneg_of_ae hHpowBoundNonneg
  have hGN : (∫⁻ t in Ioo 0 T, ∫⁻ x in D, ‖fTime t x‖ₑ^(p.val+p.val*d/(n:ℝ))) ≤
      ENNReal.ofReal Cgn * (∫⁻ t in Ioo 0 T, ∫⁻ x in D, ‖gTime t x‖ₑ^p.val) *
        (essSup (fun t => ∫⁻ x in D, ‖fTime t x‖ₑ^d)
          (volume.restrict (Ioo 0 T)))^(p.val/(n:ℝ)) := by
    rw [hCgnDef]
    exact hpar.2
  have hFE : coldMoment v a T r ≤ Cgn*(∫ z in Q, HpowBound z)*Csmall^(p.val/(n:ℝ)) :=
    cold_seed_ennreal_gn_to_real_stage
      (F := coldMoment v a T r) (E := ∫ z in Q, HpowBound z)
      (S := Csmall) (Cgn := Cgn) (p := p.val) (n := (n:ℝ))
      (L := ∫⁻ t in Ioo 0 T, ∫⁻ x in D, ‖fTime t x‖ₑ^(p.val+p.val*d/(n:ℝ)))
      (G := ∫⁻ t in Ioo 0 T, ∫⁻ x in D, ‖gTime t x‖ₑ^p.val)
      (M := essSup (fun t => ∫⁻ x in D, ‖fTime t x‖ₑ^d) (volume.restrict (Ioo 0 T)))
      hF0 hE0 hCsmall.le hCgn0 hpN hFplateau hGN hHnestedReal hMbound
  have hEBudget := cold_seed_negative_energy_to_transformed_budget_stage
    (volume.restrict Q) p.val delta Cenergy Csmall Cterm (b-a) cA cB W V
    hWInt hVInt hdelta1 hCterm.le hcA hgap hEnergyBudget
  have hEreal : (∫ z in Q, HpowBound z) ≤
      c0+c1*(b-a)^(-p.val)*coldMoment v b T (p.val-2+delta) := by
    rw [hc0Def,hc1Def]
    exact hEBudget
  have hFinal := cold_seed_preYoung_real_fixed_stage
    (F := coldMoment v a T r) (E := ∫ z in Q, HpowBound z)
    (J := coldMoment v b T (p.val-2+delta)) (Cgn := Cgn) (S := Csmall)
    (c0 := c0) (c1 := c1) (gap := b-a) (p := p.val) (n := (n:ℝ))
    hFE hEreal hCgn0 hCsmall.le hc0 hc1 hgap hJ0
  change coldMoment v a T r ≤ Cpre+Cpre*(b-a)^(-p.val)*coldMoment v b T (p.val-2+delta)
  rw [hCpreDef]
  exact hFinal.2
private theorem cold_seed_moment_interpolation_uniform_stage
    {X : Type*} [MeasurableSpace X] {mu nu : Measure X}
    [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (f : X → ℝ) (q r : ℝ) (hq : 0 < q) (hqr : q < r)
    (hf0 : ∀ᵐ x ∂mu, 0 ≤ f x) (hfr : Integrable (fun x => f x^r) mu)
    (hmu : mu ≤ nu) :
    (∫ x, f x^q ∂mu) ≤
      (nu univ).toReal^(1-q/r)*(∫ x, f x^r ∂mu)^(q/r) := by
  have hholder := cold_seed_moment_holder_stage f q r hq hqr hf0 hfr
  have hr : 0 < r := lt_trans hq hqr
  have ht1 : q/r < 1 := (div_lt_one hr).2 hqr
  have hm : (mu univ).toReal ≤ (nu univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top nu univ) (hmu univ)
  have hmPow := Real.rpow_le_rpow ENNReal.toReal_nonneg hm (sub_nonneg.mpr ht1.le)
  calc
    (∫ x, f x^q ∂mu) ≤
        (∫ x, f x^r ∂mu)^(q/r)*(mu univ).toReal^(1-q/r) := hholder
    _ ≤ (∫ x, f x^r ∂mu)^(q/r)*(nu univ).toReal^(1-q/r) :=
      mul_le_mul_of_nonneg_left hmPow
        (Real.rpow_nonneg (integral_nonneg_of_ae (hf0.mono fun _ hx => Real.rpow_nonneg hx r)) _)
    _ = _ := mul_comm _ _

private theorem cold_seed_finite_cylinder_measure (n : ℕ) (b T : ℝ) :
    IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) b ×ˢ Ioo 0 T)) := by
  let : IsFiniteMeasure (volume.restrict (PParabolic.euclideanBall (n := n) b)) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall b).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) T)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hmu : volume.restrict (PParabolic.euclideanBall (n := n) b ×ˢ Ioo 0 T) =
      (volume.restrict (PParabolic.euclideanBall (n := n) b)).prod (volume.restrict (Ioo 0 T)) := by
    rw [Measure.volume_eq_prod (PParabolic.Space n) ℝ, ← Measure.prod_restrict]
  rw [hmu]
  infer_instance

private theorem cold_seed_scaling_parameters
    {p n delta r A q t : ℝ} (hp : 2 < p) (hn : 0 < n) (hd : 0 < delta)
    (hq : q = p-2+delta) (hr : r = p-2+delta*(1+p/n))
    (hA : A = n*r/delta) (ht : t = q/r) :
    0 < q ∧ q < r ∧ 0 < r ∧ 0 < A ∧ 0 < t ∧ t < 1 ∧ A*(1-t)=p := by
  have hp0 : 0 < p := lt_trans (by norm_num : (0:ℝ)<2) hp
  have hq0 : 0 < q := by rw [hq]; exact add_pos (sub_pos.mpr hp) hd
  have hrgap : r = q+delta*p/n := by rw [hr,hq]; ring
  have hqr : q < r := by
    rw [hrgap]
    exact lt_add_of_pos_right q (div_pos (mul_pos hd hp0) hn)
  have hr0 : 0 < r := lt_trans hq0 hqr
  have hA0 : 0 < A := by rw [hA]; exact div_pos (mul_pos hn hr0) hd
  have ht0 : 0 < t := by rw [ht]; exact div_pos hq0 hr0
  have ht1 : t < 1 := by rw [ht]; exact (div_lt_one hr0).2 hqr
  refine ⟨hq0,hqr,hr0,hA0,ht0,ht1,?_⟩
  rw [hA,ht]
  field_simp [hd.ne',hr0.ne']
  rw [hrgap]
  field_simp [hn.ne']
  ring

private theorem cold_seed_shifted_range_two_stage {n : ℕ} {hn : 2 ≤ n}
    {p : PParabolic.Exponent} {T : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (htrace : PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 T u G) :
    ∃ L : ℝ, ∀ᵐ z ∂volume.restrict
      (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 T), 1 ≤ u z+1 ∧ u z+1 ≤ L := by
  obtain ⟨L,hL⟩ := HasBoundedEnergyTrace.shifted_range htrace
  have hsub : PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 T ⊆ PParabolic.euclideanBall 8 ×ˢ Ioo 0 T := by
    apply Set.prod_mono _ Subset.rfl
    intro x hx
    exact lt_trans hx (by norm_num : (2:ℝ)<8)
  exact ⟨L,ae_mono (Measure.restrict_mono hsub le_rfl) hL⟩

private theorem cold_seed_common_coefficient
    {Ct Cp Cy Cs C : ℝ} (hCt : 0 < Ct) (hCp : 0 < Cp) (hCy : 0 < Cy)
    (hCs : 0 < Cs) (hC : C = Ct+Cp+Cy+Cs+1) :
    0 < C ∧ Ct ≤ C ∧ Cp ≤ C ∧ Cy ≤ C ∧ Cs ≤ C := by
  rw [hC]
  constructor
  · linarith only [hCt,hCp,hCy,hCs]
  constructor
  · linarith only [hCp,hCy,hCs]
  constructor
  · linarith only [hCt,hCy,hCs]
  constructor
  · linarith only [hCt,hCp,hCs]
  · linarith only [hCt,hCp,hCy]

private theorem cold_seed_hole_coefficient_pos {A K lam : ℝ}
    (hK : 0 < K) (hlam : lam < 1) (hsmall : (1/2:ℝ)*lam^(-A) < 1) :
    0 < K*(2-(7/4:ℝ))^(-A)*(1-lam)^(-A)/(1-(1/2:ℝ)*lam^(-A)) := by
  exact div_pos
    (mul_pos (mul_pos hK (Real.rpow_pos_of_pos (by norm_num) _))
      (Real.rpow_pos_of_pos (sub_pos.mpr hlam) _)) (sub_pos.mpr hsmall)

private theorem cold_seed_sequence_radius_mem {theta : ℝ}
    (htheta0 : 0 < theta) (htheta1 : theta < 1) (j : ℕ) :
    7/4+(1-theta^j)/4 ∈ Icc (7/4:ℝ) 2 := by
  have hpow1 : theta^j ≤ 1 := pow_le_one₀ htheta0.le htheta1.le
  have hpow0 : 0 ≤ theta^j := pow_nonneg htheta0.le j
  constructor <;> linarith only [hpow1,hpow0]

private theorem cold_seed_gap_small {a b : ℝ} (ha : 7/4 ≤ a) (hb : b ≤ 2) : b-a ≤ 1 := by
  linarith only [ha,hb]

private theorem cold_seed_add_error_mono {c d gap p J : ℝ}
    (hcd : c ≤ d) (hgap : 0 < gap) (hJ : 0 ≤ J) :
    c+c*gap^(-p)*J ≤ d+d*gap^(-p)*J := by
  have hf : 0 ≤ gap^(-p)*J := mul_nonneg (Real.rpow_nonneg hgap.le _) hJ
  apply add_le_add hcd
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcd hf

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Degenerate.exists_cold_seed_moment_constants (n : ℕ) (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (sigma : ℝ) (hsigma : 0 < sigma) :
    let delta := sigma/(2+2*sigma)
    let r := p.val-2+delta*(1+p.val/n)
    let A := (n : ℝ)*r/delta
    ∃ C : ℝ, 0 < C ∧ ∀ (u : PParabolic.Space n × ℝ → ℝ)
      (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Regularity.LocalEnergy.Hot.HasBoundedEnergyTrace hn p 0 ((2 : ℝ)^p.val) u G →
      coldTail p.val sigma u →
      let v := fun z => u z+1
      (∀ a b : ℝ, 7/4 ≤ a → a < b → b ≤ 2 →
        (∃ eta : PParabolic.Space n → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) eta ∧ HasCompactSupport eta ∧
          tsupport eta ⊆ PParabolic.euclideanBall (n := n) b ∧
          (∀ x, 0 ≤ eta x ∧ eta x ≤ 1) ∧
          (∀ x ∈ PParabolic.euclideanBall (n := n) a, eta x = 1) ∧
          (∀ x, ‖PParabolic.FunctionSpaces.smoothSpatialGradient eta x‖ ≤ C/(b-a)) ∧
          ∀ᵐ tau ∂volume.restrict (Ioo 0 ((2 : ℝ)^p.val)),
            (∫ x in PParabolic.euclideanBall (n := n) b, (v (x,tau))^delta*(eta x)^p.val) ≤ C ∧
            (∫ z in PParabolic.euclideanBall (n := n) b ×ˢ Ioo 0 tau,
              (v z)^(delta-2)*‖G z‖^p.val*(eta z.1)^p.val) ≤
              C+C*(b-a)^(-p.val)*coldMoment v b ((2 : ℝ)^p.val) (p.val-2+delta)) ∧
        coldMoment v a ((2 : ℝ)^p.val) r ≤
          C+C*(b-a)^(-p.val)*coldMoment v b ((2 : ℝ)^p.val) (p.val-2+delta) ∧
        coldMoment v a ((2 : ℝ)^p.val) r ≤
          (1/2)*coldMoment v b ((2 : ℝ)^p.val) r+C*(b-a)^(-A)) ∧
      coldMoment v (7/4) ((2 : ℝ)^p.val) r ≤ C ∧
      (∀ theta : ℝ, (2 : ℝ)^(-1/A) < theta → theta < 1 →
        let a := fun j : ℕ => 7/4+(1-theta^j)/4
        Summable (fun j : ℕ => (2 : ℝ)^(-(j : ℝ))*(a (j+1)-a j)^(-A)) ∧
        Tendsto (fun m : ℕ => (2 : ℝ)^(-(m : ℝ))*
          coldMoment v (a m) ((2 : ℝ)^p.val) r) atTop (𝓝 0)) := by
  intro delta r A
  have hdeltaEq : delta = sigma/(2+2*sigma) := rfl
  have hrEq : r = p.val-2+delta*(1+p.val/n) := rfl
  have hAEq : A = (n:ℝ)*r/delta := rfl
  clear_value delta r A
  have hdelta : 0 < delta := by rw [hdeltaEq]; positivity
  have hdelta1 : delta < 1 := by
    rw [hdeltaEq]
    apply (div_lt_one (by positivity : 0 < 2+2*sigma)).2
    linarith only [hsigma]
  obtain ⟨q,hqEq⟩ : ∃ q : ℝ, q = p.val-2+delta := ⟨_,rfl⟩
  obtain ⟨t,htEq⟩ : ∃ t : ℝ, t = q/r := ⟨_,rfl⟩
  have hnPos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hq0,hqr,hr0,hA0,ht0,ht1,hscale⟩ :=
    Wiener.LocalEnergy.Degenerate.cold_seed_scaling_parameters hp hnPos hdelta hqEq hrEq hAEq htEq
  obtain ⟨Cp,hCp,hPre⟩ := Wiener.LocalEnergy.Degenerate.cold_seed_preYoung_bound_stage
    n hn p hp sigma hsigma delta r hdeltaEq hrEq
  rw [← hqEq] at hPre
  obtain ⟨Ct,hCt,hTerminal⟩ := Wiener.LocalEnergy.Degenerate.exists_cold_seed_terminal_frozen_clause n hn p hp sigma hsigma
  rw [← hdeltaEq] at hTerminal
  let T : ℝ := (2:ℝ)^p.val
  let nu : Measure (PParabolic.Space n × ℝ) := volume.restrict (PParabolic.euclideanBall (n := n) 2 ×ˢ Ioo 0 T)
  let : IsFiniteMeasure nu := Wiener.LocalEnergy.Degenerate.cold_seed_finite_cylinder_measure n 2 T
  obtain ⟨Dmom,hDmomEq⟩ : ∃ D : ℝ, D = (nu univ).toReal^(1-t) := ⟨_,rfl⟩
  have hDmom0 : 0 ≤ Dmom := by rw [hDmomEq]; exact Real.rpow_nonneg ENNReal.toReal_nonneg _
  obtain ⟨CY,hCY,hYoung⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.exists_interpolation_absorption_constant ht0 ht1
  obtain ⟨Cy,hCyEq⟩ : ∃ Cy : ℝ, Cy = Cp+CY*(Cp*Dmom)^((1-t)⁻¹)+1 := ⟨_,rfl⟩
  have hCy : 0 < Cy := by
    rw [hCyEq]
    exact add_pos_of_nonneg_of_pos
      (add_nonneg hCp.le (mul_nonneg hCY.le (Real.rpow_nonneg (mul_nonneg hCp.le hDmom0) _))) zero_lt_one
  obtain ⟨lam,hlam0,hlam1,hsmall⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Moser.Iteration.exists_hole_filling_ratio
      (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1) hA0
  obtain ⟨Cs,hCsEq⟩ : ∃ Cs : ℝ, Cs =
      Cy*(2-(7/4:ℝ))^(-A)*(1-lam)^(-A)/(1-(1/2:ℝ)*lam^(-A)) := ⟨_,rfl⟩
  have hCs : 0 < Cs := by rw [hCsEq]; exact Wiener.LocalEnergy.Degenerate.cold_seed_hole_coefficient_pos hCy hlam1 hsmall
  obtain ⟨C,hCEq⟩ : ∃ C : ℝ, C = Ct+Cp+Cy+Cs+1 := ⟨_,rfl⟩
  obtain ⟨hC,hCtC,hCpC,hCyC,hCsC⟩ := Wiener.LocalEnergy.Degenerate.cold_seed_common_coefficient hCt hCp hCy hCs hCEq
  refine ⟨C,hC,?_⟩
  intro u G htrace hcold v
  have hvEq : v = fun z => u z+1 := rfl
  obtain ⟨L,hRange⟩ := Wiener.LocalEnergy.Degenerate.cold_seed_shifted_range_two_stage htrace
  have hIntR : Integrable (fun z => v z^r) nu :=
    Wiener.LocalEnergy.Degenerate.HasBoundedEnergyTrace.shifted_power_integrable htrace (le_refl 2) r
  obtain ⟨B,_hB0,hBound⟩ := Wiener.LocalEnergy.Degenerate.cold_seed_uniform_moment_bound_stage T r hr0 v L hIntR hRange
  have hJ0 (b : ℝ) (hb : b ≤ 2) : 0 ≤ coldMoment v b T q := by
    have hsub : PParabolic.euclideanBall (n := n) b ×ˢ Ioo 0 T ⊆ PParabolic.euclideanBall 2 ×ˢ Ioo 0 T :=
      Set.prod_mono (fun _ hx => lt_of_lt_of_le hx hb) Subset.rfl
    exact integral_nonneg_of_ae (ae_mono (Measure.restrict_mono hsub le_rfl)
      (hRange.mono fun _ hz => Real.rpow_nonneg (zero_le_one.trans hz.1) q))
  have hHolder (b : ℝ) (hb : b ≤ 2) :
      coldMoment v b T q ≤ Dmom*(coldMoment v b T r)^t := by
    let mu : Measure (PParabolic.Space n × ℝ) := volume.restrict (PParabolic.euclideanBall (n := n) b ×ˢ Ioo 0 T)
    let : IsFiniteMeasure mu := Wiener.LocalEnergy.Degenerate.cold_seed_finite_cylinder_measure n b T
    have hmu : mu ≤ nu := Measure.restrict_mono
      (Set.prod_mono (fun _ hx => lt_of_lt_of_le hx hb) Subset.rfl) le_rfl
    have hv0 : ∀ᵐ z ∂mu, 0 ≤ v z :=
      ae_mono hmu (hRange.mono fun _ hz => zero_le_one.trans hz.1)
    have hInt : Integrable (fun z => v z^r) mu := hIntR.mono_measure hmu
    have h := Wiener.LocalEnergy.Degenerate.cold_seed_moment_interpolation_uniform_stage
      (mu := mu) (nu := nu) v q r hq0 hqr hv0 hInt hmu
    rw [hDmomEq,htEq]
    exact h
  have hstep (a b : ℝ) (ha : 7/4 ≤ a) (hab : a < b) (hb : b ≤ 2) :
      coldMoment v a T r ≤ (1/2:ℝ)*coldMoment v b T r+Cy*(b-a)^(-A) := by
    have hpre : coldMoment v a T r ≤ Cp+Cp*(b-a)^(-p.val)*coldMoment v b T q :=
      hPre u G htrace hcold a b ha hab hb
    have hX0 : 0 ≤ coldMoment v b T r :=
      (hBound b ⟨le_trans ha hab.le,hb⟩).1
    exact Wiener.LocalEnergy.Degenerate.cold_seed_young_absorption_fixed_stage
      (F := coldMoment v a T r) (X := coldMoment v b T r)
      (J := coldMoment v b T q) (K0 := Cp) (K1 := Cp) (D := Dmom)
      (gap := b-a) (p := p.val) (t := t) (A := A) (CY := CY) (C := Cy)
      hpre (hHolder b hb) hCp.le hCp.le hDmom0 hX0 (sub_pos.mpr hab)
      (Wiener.LocalEnergy.Degenerate.cold_seed_gap_small ha hb) hA0 ht0 ht1 hscale hYoung hCyEq
  have hseed : coldMoment v (7/4) T r ≤ Cs := by
    rw [hCsEq]
    exact Wiener.LocalEnergy.Degenerate.cold_seed_hole_filling_fixed_ratio_stage
      (X := fun s => coldMoment v s T r) (A := A) (K := Cy) (B := B) (lam := lam)
      hA0 hCy hlam0 hlam1 hsmall
      (fun s hs => (hBound s ⟨hs.1,hs.2.le⟩).2) hstep
  refine ⟨?_,hseed.trans hCsC,?_⟩
  · intro a b ha hab hb
    have hgap : 0 < b-a := sub_pos.mpr hab
    have hJb0 := hJ0 b hb
    obtain ⟨eta,heta,hcompact,hsupp,h01,hplateau,hgrad,hSlices⟩ :=
      hTerminal u G htrace hcold a b ha hab hb
    refine ⟨⟨eta,heta,hcompact,hsupp,h01,hplateau,?_,?_⟩,?_,?_⟩
    · intro x
      exact (hgrad x).trans (div_le_div_of_nonneg_right hCtC hgap.le)
    · filter_upwards [hSlices] with tau htau
      refine ⟨htau.1.trans hCtC,htau.2.trans ?_⟩
      rw [← hqEq]
      exact Wiener.LocalEnergy.Degenerate.cold_seed_add_error_mono (p := p.val) hCtC hgap hJb0
    · have h := hPre u G htrace hcold a b ha hab hb
      rw [← hqEq]
      exact h.trans (Wiener.LocalEnergy.Degenerate.cold_seed_add_error_mono (p := p.val) hCpC hgap hJb0)
    · exact (hstep a b ha hab hb).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCyC (Real.rpow_nonneg hgap.le _)))
  · intro theta htheta htheta1 a
    have haEq : a = fun j : ℕ => 7/4+(1-theta^j)/4 := rfl
    have htheta0 : 0 < theta := lt_trans
      (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _) htheta
    have hX0 (j : ℕ) : 0 ≤ coldMoment v (7/4+(1-theta^j)/4) T r :=
      (hBound _ (Wiener.LocalEnergy.Degenerate.cold_seed_sequence_radius_mem htheta0 htheta1 j)).1
    have hXB (j : ℕ) : coldMoment v (7/4+(1-theta^j)/4) T r ≤ B :=
      (hBound _ (Wiener.LocalEnergy.Degenerate.cold_seed_sequence_radius_mem htheta0 htheta1 j)).2
    rw [haEq]
    exact ⟨Wiener.LocalEnergy.Degenerate.cold_seed_geometric_summable_stage hA0 htheta htheta1,
      Wiener.LocalEnergy.Degenerate.cold_seed_terminal_term_tendsto_stage (X := fun s => coldMoment v s T r) hX0 hXB⟩


end Wiener.LocalEnergy.Degenerate
end noncomputable section
