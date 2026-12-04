/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.Reaction.DiscreteCompactnessSource
public import PParabolic.FunctionSpaces.TimeDependent.TimeAverageApproximation
public import PParabolic.Existence.Rothe.Variational.AffineStepDualSource
public import PParabolic.Equation.Evolution.PositiveDifferenceTestDensity
public import PParabolic.Existence.Rothe.Variational.LimitPassages.SourceExhaustion
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedEulerSource
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.ShiftedDualComposition
public import PParabolic.Existence.Rothe.Variational.StepProvider
public import PParabolic.Analysis.Brouwer.AcuteAngle
import PParabolic.Existence.HomogeneousReplacement.Degenerate.AveragedEuler
import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
namespace Wiener
end Wiener
namespace Wiener.Replacement
end Wiener.Replacement

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal BigOperators ContDiff
namespace Wiener.Replacement
open Wiener.Evolution

/-- Exactly the manuscript smooth lifting, with its original extension and neighborhood.
No global smooth extension, PDE output or integrability result is supplied as data. -/
structure _root_.PParabolic.Existence.Replacement.SmoothLifting {n : ℕ} (D : Set (PParabolic.Space n)) (a b : ℝ) where
  toFun : PParabolic.Space n × ℝ → ℝ
  neighborhood : Set (PParabolic.Space n × ℝ)
  isOpen : IsOpen neighborhood
  contains : closure D ×ˢ Icc a b ⊆ neighborhood
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) toFun neighborhood

/-- The original spatial measure pulled back to the actual domain, without extension. -/
def _root_.PParabolic.Existence.Internal.Replacement.liftingDomainMeasure {n : ℕ} (D : Set (PParabolic.Space n)) (_ho : IsOpen D) : Measure D :=
  volume.comap (Subtype.val : D → PParabolic.Space n)

/-- Product of the actual domain measure and the original open time measure. -/
def _root_.PParabolic.Existence.Internal.Replacement.liftingSpaceTimeMeasure {n : ℕ} (D : Set (PParabolic.Space n)) (ho : IsOpen D) (a b : ℝ) :
    Measure (D × PParabolic.FunctionSpaces.Evolution.Time a b) := (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure a b)

/-- Spatial gradient evaluated only at source points in the smooth neighborhood. -/
def _root_.PParabolic.Existence.Internal.Replacement.liftingGradient {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (x : D) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : PParabolic.HilbertVec n :=
  PParabolic.HilbertVec.ofVec (fun i =>
    fderiv ℝ (fun y : PParabolic.Space n => F.toFun (y,t.val)) x.val (Pi.single i 1))

/-- Time derivative at a source point; smoothness holds on a neighborhood of it. -/
def _root_.PParabolic.Existence.Internal.Replacement.liftingTimeDerivative {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (x : D) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b) : ℝ :=
  deriv (fun s => F.toFun (x.val,s)) t.val

/-- Literal cell means, evaluated only at spatial points where F is smooth on [a,b]. -/
def _root_.PParabolic.Existence.Internal.Replacement.liftingAverage {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hab : a < b) {N : ℕ} (hN : 0 < N)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) : Fin (N+1) → D → ℝ :=
  Fin.cases (fun x => F.toFun (x.val,a))
    (fun k x => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => F.toFun (x.val,t.val)) k)

/-- The spatial gradient of the literal cell mean, evaluated at a point of D. -/
def _root_.PParabolic.Existence.Internal.Replacement.liftingAverageGradient {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hab : a < b) {N : ℕ} (hN : 0 < N)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) : Fin (N+1) → D → PParabolic.HilbertVec n :=
  Fin.cases (fun x => PParabolic.Existence.Internal.Replacement.liftingGradient F x (PParabolic.FunctionSpaces.Evolution.initialTime hab))
    (fun k x => PParabolic.HilbertVec.ofVec (fun i => fderiv ℝ
      (fun y : PParabolic.Space n => PParabolic.FunctionSpaces.Internal.Evolution.uniformTimeAverage hab hN
        (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => F.toFun (y,t.val)) k) x.val (Pi.single i 1)))

/-- Exact lifted Euler equation with genuine integrable flux and forcing pairings. -/
def _root_.PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {a b : ℝ} (hab : a < b)
    {N : ℕ} (hN : 0 < N) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D)
    (u : Fin (N+1) → PParabolic.FunctionSpaces.ValueLp D) (w : Fin N → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) : Prop :=
  u 0 = q ∧ ∀ k : Fin N,
    u k.succ = (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) he) ∧
    ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Integrable (fun x : D => inner ℝ (PParabolic.Equation.pFlux p ((w k).gradientLp x.val +
        PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F k.succ x)) (v.gradientLp x.val))
          (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
      Integrable (fun x : D => ((PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.succ x -
        PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.castSucc x) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val)) (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
      (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹ * inner ℝ (u k.succ-u k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he)) +
        (∫ x : D, inner ℝ (PParabolic.Equation.pFlux p ((w k).gradientLp x.val +
          PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F k.succ x)) (v.gradientLp x.val)
            ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) =
      -(∫ x : D, ((PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.succ x -
        PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.castSucc x) / PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N) *
          (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho)

/-- Exact total measure of the original spatial subtype. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ {n : ℕ} {D : Set (PParabolic.Space n)} (ho : IsOpen D) :
    PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho univ=volume D := by
  rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure,Measure.comap_apply _ Subtype.coe_injective
    (fun _ h => (MeasurableEmbedding.subtype_coe ho.measurableSet).measurableSet_image' h)
    volume MeasurableSet.univ]
  simp only [image_univ,Subtype.range_coe_subtype,Set.ofPred_mem_eq]

/-- Original lifting values on the actual closed-cylinder subtype are continuous. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.continuous_lifting_closed {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    Continuous (fun y : D × PParabolic.FunctionSpaces.Evolution.ClosedTime a b => F.toFun (y.1.val,y.2.val)) := by
  apply F.smooth.continuousOn.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  intro y
  exact F.contains ⟨subset_closure y.1.property,y.2.property⟩

/-- Smoothness on the given neighborhood produces an actual uniform value bound. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_lifting_value_bound {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hb : Bornology.IsBounded D) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : D) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime a b), ‖F.toFun (x.val,t.val)‖ ≤ C := by
  have hc := hb.isCompact_closure.prod (isCompact_Icc (a := a) (b := b))
  obtain ⟨C,hC⟩ := hc.bddAbove_image (F.smooth.continuousOn.mono F.contains).norm
  refine ⟨max C 0,le_max_right _ _,fun x t => ?_⟩
  exact (hC (mem_image_of_mem _ ⟨subset_closure x.property,t.property⟩)).trans
    (le_max_left _ _)

/-- Literal means of the original smooth lifting are continuous in the spatial subtype. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.continuous_liftingAverage {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (hb : Bornology.IsBounded D) (hab : a<b) {N : ℕ} (hN : 0<N)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : Fin (N+1)) :
    Continuous (PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k) := by
  obtain ⟨C,_,hC⟩ := PParabolic.Existence.Internal.Replacement.exists_lifting_value_bound hb F
  have hclosed := PParabolic.Existence.Internal.Replacement.continuous_lifting_closed F
  refine Fin.cases ?_ (fun j => ?_) k
  · change Continuous (fun x : D => F.toFun (x.val,a))
    exact hclosed.comp (continuous_id.prodMk (continuous_const (y := PParabolic.FunctionSpaces.Evolution.initialTime hab)))
  · let ν := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN j.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN j.succ)
    let : IsFiniteMeasure ν := by dsimp only [ν,PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
    have htime (x : D) : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => F.toFun (x.val,t.val)) :=
      hclosed.comp (continuous_const.prodMk (PParabolic.FunctionSpaces.Internal.Evolution.continuous_timeToClosed a b))
    have hspace (t : PParabolic.FunctionSpaces.Evolution.Time a b) : Continuous (fun x : D => F.toFun (x.val,t.val)) :=
      hclosed.comp (continuous_id.prodMk (continuous_const (y := PParabolic.FunctionSpaces.Evolution.Time.toClosed t)))
    change Continuous (fun x : D => (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹ •
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, F.toFun (x.val,t.val) ∂ν)
    have hint : Continuous (fun x : D => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, F.toFun (x.val,t.val) ∂ν) := by
      rw [continuous_iff_continuousAt]
      intro x
      exact continuousAt_of_dominated
        (Eventually.of_forall (fun y => (htime y).aestronglyMeasurable))
        (Eventually.of_forall (fun y => Eventually.of_forall (fun t => hC y (PParabolic.FunctionSpaces.Evolution.Time.toClosed t))))
        (integrable_const C) (Eventually.of_forall (fun t => (hspace t).continuousAt))
    exact continuous_const.mul hint

/-- Actual scalar Lr membership of every literal mean, including the initial value. -/
private theorem memLp_liftingAverage {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hab : a<b) {N : ℕ} (hN : 0<N)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : Fin (N+1)) (r : ℝ≥0∞) :
    MemLp (PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k) r (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := by
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) :=
    ⟨by rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]; exact hb.measure_lt_top⟩
  obtain ⟨C,_,hC⟩ := PParabolic.Existence.Internal.Replacement.exists_lifting_value_bound hb F
  have hbound : ∀ x : D, ‖PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k x‖ ≤ C := by
    refine Fin.cases (fun x => hC x (PParabolic.FunctionSpaces.Evolution.initialTime hab)) (fun j x => ?_) k
    exact PParabolic.FunctionSpaces.Internal.Evolution.norm_uniformTimeAverage_le hab hN (fun t => hC x (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)) j
  exact MemLp.of_bound (PParabolic.Existence.Internal.Replacement.continuous_liftingAverage hb hab hN F k).aestronglyMeasurable C
    (Eventually.of_forall hbound)

/-- The original cell forcing is genuinely in H; no integrability premise is added. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.memLp_lifting_cell_forcing {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hab : a<b) {N : ℕ} (hN : 0<N)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : Fin N) :
    MemLp (fun x : D => (PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.succ x-
      PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.castSucc x)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N) 2 (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := by
  simpa only [Pi.sub_apply,div_eq_mul_inv,mul_comm] using
    ((Wiener.Replacement.memLp_liftingAverage ho hb hab hN F k.succ 2).sub
      (Wiener.Replacement.memLp_liftingAverage ho hb hab hN F k.castSucc 2)).const_mul (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹

/-- Differentiate the original time integral at a source spatial point. A compact
slice and the given open neighborhood supply the needed uniform local dominator. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.hasFDerivAt_lifting_integral {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (ν : Measure (PParabolic.FunctionSpaces.Evolution.Time a b)) [IsFiniteMeasure ν] (x : D) :
    HasFDerivAt (fun y : PParabolic.Space n => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, F.toFun (y,t.val) ∂ν)
      (∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, (fderiv ℝ F.toFun (x.val,t.val)).comp
        (ContinuousLinearMap.inl ℝ (PParabolic.Space n) ℝ) ∂ν) x.val := by
  let B := fun z : PParabolic.Space n × ℝ => (fderiv ℝ F.toFun z).comp
    (ContinuousLinearMap.inl ℝ (PParabolic.Space n) ℝ)
  have hBc : ContinuousOn B F.neighborhood :=
    (F.smooth.continuousOn_fderiv_of_isOpen F.isOpen (by norm_num)).clm_comp continuousOn_const
  obtain ⟨U,J,hU,_,hxU,hJ,hUJ⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x.val)) (isCompact_Icc (a := a) (b := b)) F.isOpen
    (by rintro ⟨y,t⟩ ⟨hy,ht⟩; have hyx : y=x.val := mem_singleton_iff.mp hy; subst y; exact F.contains ⟨subset_closure x.property,ht⟩)
  have hx : x.val ∈ U := hxU (mem_singleton x.val)
  obtain ⟨r,hr,hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hK := (isCompact_closedBall x.val r).prod (isCompact_Icc (a := a) (b := b))
  have hsub : Metric.closedBall x.val r ×ˢ Icc a b ⊆ F.neighborhood := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    exact hUJ ⟨hrU hy,hJ ht⟩
  obtain ⟨C,hC⟩ := hK.bddAbove_image (hBc.mono hsub).norm
  have htime (y : PParabolic.Space n) (hy : y ∈ U) : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => F.toFun (y,t.val)) := by
    apply F.smooth.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_subtype_val)
    intro t
    exact hUJ ⟨hy,hJ ⟨t.property.1.le,t.property.2.le⟩⟩
  have hBtime : Continuous (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => B (x.val,t.val)) := by
    apply hBc.comp_continuous (continuous_const.prodMk continuous_subtype_val)
    intro t
    exact hUJ ⟨hx,hJ ⟨t.property.1.le,t.property.2.le⟩⟩
  have hFbound : ∃ C₀ : ℝ, ∀ t : PParabolic.FunctionSpaces.Evolution.Time a b, ‖F.toFun (x.val,t.val)‖ ≤ C₀ := by
    have hslice : ContinuousOn (fun t : ℝ => F.toFun (x.val,t)) (Icc a b) := by
      apply F.smooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      intro t ht
      exact hUJ ⟨hx,hJ ht⟩
    obtain ⟨C₀,hC₀⟩ := isCompact_Icc.bddAbove_image hslice.norm
    exact ⟨C₀,fun t => hC₀ (mem_image_of_mem _ ⟨t.property.1.le,t.property.2.le⟩)⟩
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := ν) (F := fun (y : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time a b) => F.toFun (y,t.val))
    (F' := fun (y : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time a b) => B (y,t.val)) (s := Metric.closedBall x.val r)
    (bound := fun _ => C) (Metric.closedBall_mem_nhds _ hr)
  · filter_upwards [hU.mem_nhds hx] with y hy using (htime y hy).aestronglyMeasurable
  · obtain ⟨C₀,hC₀⟩ := hFbound
    exact Integrable.mono' (integrable_const C₀) (htime x.val hx).aestronglyMeasurable
      (Eventually.of_forall hC₀)
  · exact hBtime.aestronglyMeasurable
  · exact Eventually.of_forall (fun t y hy =>
      hC (mem_image_of_mem _ ⟨hy,⟨t.property.1.le,t.property.2.le⟩⟩))
  · exact integrable_const C
  · refine Eventually.of_forall (fun t y hy => ?_)
    have hpt : (y,t.val) ∈ F.neighborhood := hsub ⟨hy,⟨t.property.1.le,t.property.2.le⟩⟩
    have hd := (F.smooth.differentiableOn (by norm_num)).differentiableAt
      (F.isOpen.mem_nhds hpt)
    exact hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_left y t.val)

/-- Genuine Lr membership of the differential of the time integral, on the full domain. -/
private theorem memLp_fderiv_lifting_integral {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (F : PParabolic.Existence.Replacement.SmoothLifting D a b)
    (ν : Measure (PParabolic.FunctionSpaces.Evolution.Time a b)) [IsFiniteMeasure ν] (r : ℝ≥0∞) :
    MemLp (fun x : D => fderiv ℝ (fun y : PParabolic.Space n =>
      ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, F.toFun (y,t.val) ∂ν) x.val) r (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := by
  let B := fun z : PParabolic.Space n × ℝ => (fderiv ℝ F.toFun z).comp
    (ContinuousLinearMap.inl ℝ (PParabolic.Space n) ℝ)
  have hBc : ContinuousOn B F.neighborhood :=
    (F.smooth.continuousOn_fderiv_of_isOpen F.isOpen (by norm_num)).clm_comp continuousOn_const
  obtain ⟨C,hC⟩ := (hb.isCompact_closure.prod (isCompact_Icc (a := a) (b := b))).bddAbove_image
    (hBc.mono F.contains).norm
  have hc : Continuous (fun y : D × PParabolic.FunctionSpaces.Evolution.Time a b => B (y.1.val,y.2.val)) := by
    apply hBc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
    intro y
    exact F.contains ⟨subset_closure y.1.property,⟨y.2.property.1.le,y.2.property.2.le⟩⟩
  have hbnd (x : D) (t : PParabolic.FunctionSpaces.Evolution.Time a b) : ‖B (x.val,t.val)‖ ≤ C :=
    hC (mem_image_of_mem _ ⟨subset_closure x.property,⟨t.property.1.le,t.property.2.le⟩⟩)
  have hi : Continuous (fun x : D => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, B (x.val,t.val) ∂ν) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact continuousAt_of_dominated
      (Eventually.of_forall (fun y => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable))
      (Eventually.of_forall (fun y => Eventually.of_forall (hbnd y))) (integrable_const C)
      (Eventually.of_forall (fun t => (hc.comp (continuous_id.prodMk continuous_const)).continuousAt))
  let : IsFiniteMeasure (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) :=
    ⟨by rw [PParabolic.Existence.Internal.Replacement.liftingDomainMeasure_univ]; exact hb.measure_lt_top⟩
  have hm : MemLp (fun x : D => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, B (x.val,t.val) ∂ν) r
      (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) :=
    MemLp.of_bound hi.aestronglyMeasurable (C*ν.real univ)
      (Eventually.of_forall (fun x => norm_integral_le_of_norm_le_const
        (Eventually.of_forall (hbnd x))))
  apply hm.ae_eq
  exact Eventually.of_forall (fun x => (PParabolic.Existence.Internal.Replacement.hasFDerivAt_lifting_integral F ν x).fderiv.symm)

/-- Every literal positive-cell average gradient belongs to the source spatial Lp class. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.memLp_liftingAverageGradient_succ {n : ℕ} {D : Set (PParabolic.Space n)} {a b : ℝ}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hab : a<b) {N : ℕ} (hN : 0<N)
    (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (k : Fin N) (r : ℝ≥0∞) :
    MemLp (PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F k.succ) r (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := by
  let ν := PParabolic.FunctionSpaces.Evolution.timeSliceMeasure (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.castSucc) (PParabolic.FunctionSpaces.Internal.Evolution.uniformTime hab hN k.succ)
  let : IsFiniteMeasure ν := by dsimp only [ν,PParabolic.FunctionSpaces.Evolution.timeSliceMeasure]; infer_instance
  let T : (PParabolic.Space n →L[ℝ] ℝ) →L[ℝ] PParabolic.HilbertVec n :=
    (PParabolic.HilbertVec.ofVecL n).comp (ContinuousLinearMap.pi
      (fun i : Fin n => ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)))
  have hd := (Wiener.Replacement.memLp_fderiv_lifting_integral ho hb F ν r).const_smul (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹
  have ht := T.lipschitz.comp_memLp (map_zero T) hd
  apply ht.ae_eq
  refine Eventually.of_forall (fun x => ?_)
  have he := (PParabolic.Existence.Internal.Replacement.hasFDerivAt_lifting_integral F ν x).const_smul (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹
  have hdint := (PParabolic.Existence.Internal.Replacement.hasFDerivAt_lifting_integral F ν x).fderiv
  change T ((PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)⁻¹ • fderiv ℝ
    (fun y : PParabolic.Space n => ∫ t : PParabolic.FunctionSpaces.Evolution.Time a b, F.toFun (y,t.val) ∂ν) x.val) = _
  rw [hdint,← he.fderiv]
  rfl

/-- Pullback of genuine spatial integrability to the full original domain. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.integrable_liftingDomain_iff {n : ℕ} {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    {E : Type*} [NormedAddCommGroup E] (g : PParabolic.Space n → E) :
    Integrable g (PParabolic.FunctionSpaces.spatialMeasure D) ↔ Integrable (fun x : D => g x.val) (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := by
  change Integrable g (volume.restrict D) ↔ _
  rw [← map_comap_subtype_coe ho.measurableSet volume]
  exact (MeasurableEmbedding.subtype_coe ho.measurableSet).integrable_map_iff

/-- Equality of integrals on the two exact source carriers. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.integral_liftingDomain {n : ℕ} {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : PParabolic.Space n → E) :
    (∫ x : D, g x.val ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) = ∫ x, g x ∂PParabolic.FunctionSpaces.spatialMeasure D :=
  integral_subtype_comap ho.measurableSet g

/-- Represent any original-domain Lr field on the existing spatial Lr carrier.
The extension is unique almost everywhere on D; values outside D have zero measure. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_spatial_class_of_lifting_memLp {n : ℕ} {D : Set (PParabolic.Space n)} (ho : IsOpen D)
    {E : Type*} [NormedAddCommGroup E] {r : ℝ≥0∞} {g : D → E}
    (hg : MemLp g r (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho)) :
    ∃ z : Lp E r (PParabolic.FunctionSpaces.spatialMeasure D), (fun x : D => z x.val) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho] g := by
  classical
  let ext : PParabolic.Space n → E := Function.extend (Subtype.val : D → PParabolic.Space n) g (fun _ => 0)
  have hext (x : D) : ext x.val=g x := Subtype.val_injective.extend_apply g (fun _ => 0) x
  have hm : MemLp ext r (PParabolic.FunctionSpaces.spatialMeasure D) := by
    change MemLp ext r (volume.restrict D)
    rw [← map_comap_subtype_coe ho.measurableSet volume]
    apply (MeasurableEmbedding.subtype_coe ho.measurableSet).memLp_map_measure_iff.mpr
    simpa only [Function.comp_def,hext,PParabolic.Existence.Internal.Replacement.liftingDomainMeasure] using! hg
  refine ⟨hm.toLp ext,?_⟩
  have hz : (fun x : D => (hm.toLp ext) x.val) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho]
      (fun x => ext x.val) := (ae_restrict_iff_subtype ho.measurableSet).mp hm.coeFn_toLp
  exact hz.trans (Eventually.of_forall hext)
end Wiener.Replacement

namespace Wiener.Replacement
section FullStep
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {n : ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Full shifted power energy, retaining the original H datum and H load. -/
private def fullStepFunctional (p : PParabolic.Exponent)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    (h : ℝ) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (z : V) : ℝ :=
  ‖Q z-q‖^2/(2*h) + ‖a+G z‖^p.val/p.val + inner ℝ f (Q z)

private theorem quadratic_load_bound {h : ℝ} (hh : 0 < h) (q f u : H) :
    -(h*‖f‖^2/2+‖f‖*‖q‖) ≤ ‖u-q‖^2/(2*h)+inner ℝ f u := by
  have hn : ‖u‖ ≤ ‖u-q‖+‖q‖ := by
    simpa only [sub_add_cancel] using norm_add_le (u-q) q
  have hi := neg_le_of_abs_le (abs_real_inner_le_norm f u)
  have hb := (neg_le_neg (mul_le_mul_of_nonneg_left hn (norm_nonneg f))).trans hi
  have hm := mul_le_mul_of_nonneg_left hb hh.le
  have hs := sq_nonneg (‖u-q‖-h*‖f‖)
  apply (mul_le_mul_iff_right₀ hh).mp
  field_simp
  nlinarith only [hs,hm]

private theorem fullStep_energy_bound (p : PParabolic.Exponent)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    {h : ℝ} (hh : 0 < h) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (z : V) :
    ‖a+G z‖^p.val/p.val ≤ fullStepFunctional p G Q h q f a z+
      (h*‖f‖^2/2+‖f‖*‖q‖) := by
  have hb := quadratic_load_bound hh q f (Q z)
  dsimp only [fullStepFunctional]
  linarith only [hb]

private theorem fullStep_midpoint_identity (p : PParabolic.Exponent)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    (h : ℝ) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (u v : V) :
    (fullStepFunctional p G Q h q f a u+fullStepFunctional p G Q h q f a v)/2-
      fullStepFunctional p G Q h q f a ((1/2:ℝ) • (u+v)) =
      ‖Q u-Q v‖^2/(8*h)+
      ∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p ((a+G u) x) ((a+G v) x) ∂μ := by
  have hquad : (‖Q u-q‖^2/(2*h)+‖Q v-q‖^2/(2*h))/2-
      ‖Q ((1/2:ℝ) • (u+v))-q‖^2/(2*h) = ‖Q u-Q v‖^2/(8*h) := by
    have hp := parallelogram_law_with_norm ℝ (Q u-q) (Q v-q)
    have hm : Q ((1/2:ℝ) • (u+v))-q = (1/2:ℝ) • ((Q u-q)+(Q v-q)) := by
      rw [map_smul,map_add]; module
    have hd : (Q u-q)-(Q v-q) = Q u-Q v := by abel
    rw [hd] at hp
    rw [hm,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),mul_pow]
    linear_combination -hp/(8*h)
  have hmid : a+G ((1/2:ℝ) • (u+v)) = (1/2:ℝ) • ((a+G u)+(a+G v)) := by
    rw [map_smul,map_add]; module
  have henergy : (‖a+G u‖^p.val/p.val+‖a+G v‖^p.val/p.val)/2-
      ‖a+G ((1/2:ℝ) • (u+v))‖^p.val/p.val =
      ∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p ((a+G u) x) ((a+G v) x) ∂μ := by
    rw [hmid, ← PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp, ← PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp, ← PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp]
    rw [← integral_div, ← integral_div, ← integral_div]
    rw [← integral_add ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp (a+G u))).div_const p.val)
      ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp (a+G v))).div_const p.val), ← integral_div]
    have hsum := (((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp (a+G u))).div_const p.val).add
      ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp (a+G v))).div_const p.val)).div_const 2
    simp only [Pi.add_apply] at hsum
    rw [← integral_sub hsum
      ((PParabolic.Analysis.Internal.integrable_euclidean_norm_rpow p (Lp.memLp ((1/2:ℝ) • ((a+G u)+(a+G v))))).div_const p.val)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul (1/2:ℝ) ((a+G u)+(a+G v)),
      Lp.coeFn_add (a+G u) (a+G v)] with x hx hy
    rw [hx,Pi.smul_apply,hy,Pi.add_apply]
    rfl
  simp only [fullStepFunctional,map_smul,map_add,inner_smul_right,inner_add_right]
  simp only [map_smul,map_add] at hquad henergy
  linarith only [hquad,henergy]

/-- Full shifted-step minimization for every finite p>1. The minimizing sequence,
its energy bound and its admissible strong limit are all constructed internally. -/
private theorem exists_fullStep_minimizer [CompleteSpace V] (p : PParabolic.Exponent)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    {h : ℝ} (hh : 0 < h) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) :
    ∃ z : V, ∀ v : V,
      fullStepFunctional p G Q h q f a z ≤ fullStepFunctional p G Q h q f a v := by
  let J := fullStepFunctional p G Q h q f a
  let K := h*‖f‖^2/2+‖f‖*‖q‖
  have hb : BddBelow (range J) := by
    refine ⟨-K, ?_⟩
    rintro _ ⟨z,rfl⟩
    have he := fullStep_energy_bound p G Q hh q f a z
    have hn := div_nonneg (Real.rpow_nonneg (norm_nonneg (a+G z)) p.val) p.pos.le
    change _ ≤ J z+K at he
    linarith only [he,hn]
  obtain ⟨zs,hzs,hJ⟩ := PParabolic.Analysis.Internal.exists_minimizing_sequence J hb
  have hE : ∃ B : ℝ, ∀ j, ∫ x, ‖(a+G (zs j)) x‖^p.val ∂μ ≤ B := by
    refine ⟨p.val*(sInf (range J)+1+K),?_⟩
    intro j
    rw [PParabolic.Existence.Internal.Replacement.integral_norm_rpow_lp]
    rw [mul_comm p.val]
    apply (div_le_iff₀ p.pos).mp
    have he := fullStep_energy_bound p G Q hh q f a (zs j)
    have hj := (hzs j).2
    have herr := PParabolic.Analysis.Internal.minimizingError_le_one j
    dsimp only [K,J] at *
    linarith only [he,hj,herr]
  have hlim : Tendsto (fun ij : ℕ × ℕ =>
      (PParabolic.Analysis.Internal.minimizingError ij.1+PParabolic.Analysis.Internal.minimizingError ij.2)/2) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa only [Function.comp_def,zero_add,zero_div] using
      ((PParabolic.Analysis.Internal.minimizingError_tendsto_zero.comp tendsto_fst).add
        (PParabolic.Analysis.Internal.minimizingError_tendsto_zero.comp tendsto_snd)).div_const (2:ℝ)
  have hdef : Tendsto (fun ij : ℕ × ℕ =>
      ∫ x, PParabolic.Analysis.Internal.euclideanMidpointDefect p ((a+G (zs ij.1)) x) ((a+G (zs ij.2)) x) ∂μ)
      (atTop ×ˢ atTop) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    · intro ij
      exact integral_nonneg (fun x => PParabolic.Analysis.Internal.euclidean_midpoint_defect_nonneg p _ _)
    · intro ij
      have hm := fullStep_midpoint_identity p G Q h q f a (zs ij.1) (zs ij.2)
      have hl := csInf_le hb (mem_range_self ((1/2:ℝ) • (zs ij.1+zs ij.2)))
      have hi := (hzs ij.1).2
      have hj := (hzs ij.2).2
      have hn : 0 ≤ ‖Q (zs ij.1)-Q (zs ij.2)‖^2/(8*h) :=
        div_nonneg (sq_nonneg _) (by positivity)
      change sInf (range J) ≤ J _ at hl
      change (J _+J _)/2-J _ = _ at hm
      linarith only [hm,hl,hi,hj,hn]
  have hc := PParabolic.Analysis.Internal.cauchySeq_lp_of_euclidean_midpoint_defect_tendsto_zero p
    (fun j => a+G (zs j)) hE hdef
  have hzsC : CauchySeq zs := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
    refine ⟨N,fun i hi j hj => ?_⟩
    have h := hN i hi j hj
    rwa [dist_add_left,G.isometry.dist_eq] at h
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hzsC
  have hcont : Continuous J := by
    exact (((Q.continuous.sub continuous_const).norm.pow 2).div_const (2*h) |>.add
      (((Real.continuous_rpow_const p.pos.le).comp
        (continuous_const.add G.continuous).norm).div_const p.val)).add
          (continuous_const.inner Q.continuous)
  have hzJ : J z = sInf (range J) := tendsto_nhds_unique (hcont.tendsto z |>.comp hz) hJ
  exact ⟨z, fun v => hzJ.le.trans (csInf_le hb (mem_range_self v))⟩

private theorem fullStep_eq_averaged (p : PParabolic.Exponent)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    (h : ℝ) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (z : V) :
    fullStepFunctional p G Q h q f a z =
      PParabolic.Existence.Internal.Replacement.averagedStepFunctional p G Q h q f a z+PParabolic.Existence.Internal.Replacement.fluxPairing p a (G z)+‖a‖^p.val/p.val := by
  rw [fullStepFunctional,PParabolic.Existence.Internal.Replacement.averagedStepFunctional,PParabolic.Existence.Internal.Replacement.lpShiftedEnergy_eq]
  ring

/-- First variation of the full shifted energy, without an exponent split. -/
private theorem hasDerivAt_fullStepFunctional (p : PParabolic.Exponent)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    (h : ℝ) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (z v : V) :
    HasDerivAt (fun s : ℝ => fullStepFunctional p G Q h q f a (z+s • v))
      (h⁻¹*inner ℝ (Q z-q) (Q v)+PParabolic.Existence.Internal.Replacement.fluxPairing p (a+G z) (G v)+inner ℝ f (Q v)) 0 := by
  have hl : HasDerivAt (fun s : ℝ => PParabolic.Existence.Internal.Replacement.fluxPairing p a (G z)+s*PParabolic.Existence.Internal.Replacement.fluxPairing p a (G v))
      (PParabolic.Existence.Internal.Replacement.fluxPairing p a (G v)) 0 := by
    simpa only [id_eq,one_mul] using
      ((hasDerivAt_id (0:ℝ)).mul_const (PParabolic.Existence.Internal.Replacement.fluxPairing p a (G v))).const_add (PParabolic.Existence.Internal.Replacement.fluxPairing p a (G z))
  have hd := ((PParabolic.Existence.Internal.Replacement.hasDerivAt_averagedStepFunctional p G Q h q f a z v).add hl).add_const
    (‖a‖^p.val/p.val)
  convert! hd using 1
  · funext s
    rw [fullStep_eq_averaged,map_add,map_smul,map_add,map_smul,smul_eq_mul]
    rfl
  · simp only [PParabolic.Existence.Internal.Replacement.lpShiftedFlux,sub_apply]
    ring

/-- Full shifted Euler step with arbitrary H initial state and H load, for all p>1. -/
private theorem exists_fullEuler_step [CompleteSpace V] (p : PParabolic.Exponent)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    {h : ℝ} (hh : 0 < h) (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) :
    ∃ z : V, ∀ v : V,
      h⁻¹*inner ℝ (Q z-q) (Q v)+PParabolic.Existence.Internal.Replacement.fluxPairing p (a+G z) (G v) = -inner ℝ f (Q v) := by
  obtain ⟨z,hz⟩ := exists_fullStep_minimizer p G Q hh q f a
  refine ⟨z,fun v => ?_⟩
  have hm : IsLocalMin (fun s : ℝ => fullStepFunctional p G Q h q f a (z+s • v)) 0 := by
    apply Eventually.of_forall
    intro s
    simpa only [zero_smul,add_zero] using hz (z+s • v)
  have he := hm.hasDerivAt_eq_zero (hasDerivAt_fullStepFunctional p G Q h q f a z v)
  linarith only [he]

private theorem fullFluxPairing_monotone (p : PParabolic.Exponent)
    (a b c : Lp (PParabolic.HilbertVec n) p.q μ) :
    0 ≤ PParabolic.Existence.Internal.Replacement.fluxPairing p (a+b) (b-c)-PParabolic.Existence.Internal.Replacement.fluxPairing p (a+c) (b-c) := by
  rw [PParabolic.Existence.Internal.Replacement.fluxPairing_apply,PParabolic.Existence.Internal.Replacement.fluxPairing_apply,← integral_sub
    (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (a+b)) (Lp.memLp (b-c)))
    (PParabolic.Equation.Internal.integrable_pFlux_inner p (Lp.memLp (a+c)) (Lp.memLp (b-c)))]
  apply integral_nonneg_of_ae
  filter_upwards [Lp.coeFn_add a b,Lp.coeFn_add a c,Lp.coeFn_sub b c] with x hb hc hd
  simp only [Pi.add_apply,Pi.sub_apply] at hb hc hd
  rw [hb,hc,hd,← inner_sub_left]
  simpa only [add_sub_add_left_eq_sub,Pi.zero_apply] using! PParabolic.Equation.Internal.pFlux_monotone p (a x+b x) (a x+c x)

/-- Uniqueness follows by monotonicity and the injective H inclusion, for all p>1. -/
private theorem fullEuler_step_unique (p : PParabolic.Exponent)
    (G : V →ₗᵢ[ℝ] Lp (PParabolic.HilbertVec n) p.q μ) (Q : V →L[ℝ] H)
    (hQ : Function.Injective Q) {h : ℝ} (hh : 0 < h)
    (q f : H) (a : Lp (PParabolic.HilbertVec n) p.q μ) (z w : V)
    (hz : ∀ v : V, h⁻¹*inner ℝ (Q z-q) (Q v)+PParabolic.Existence.Internal.Replacement.fluxPairing p (a+G z) (G v) =
      -inner ℝ f (Q v))
    (hw : ∀ v : V, h⁻¹*inner ℝ (Q w-q) (Q v)+PParabolic.Existence.Internal.Replacement.fluxPairing p (a+G w) (G v) =
      -inner ℝ f (Q v)) : z=w := by
  have hez := hz (z-w)
  have hew := hw (z-w)
  have hm := fullFluxPairing_monotone p a (G z) (G w)
  rw [← G.map_sub] at hm
  have hi : inner ℝ (Q z-q) (Q (z-w))-inner ℝ (Q w-q) (Q (z-w)) = ‖Q (z-w)‖^2 := by
    rw [← inner_sub_left,sub_sub_sub_cancel_right,← Q.map_sub,real_inner_self_eq_norm_sq]
  have he : h⁻¹*‖Q (z-w)‖^2 ≤ 0 := by
    rw [← hi]
    linarith only [hez,hew,hm]
  have hnorm : ‖Q (z-w)‖^2=0 := by
    have hpos := inv_pos.mpr hh
    have hn := sq_nonneg ‖Q (z-w)‖
    nlinarith only [he,hpos,hn]
  have hzero : Q (z-w)=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  apply hQ
  exact sub_eq_zero.mp (by simpa only [map_sub] using hzero)
end FullStep

/-- Concrete full-flux step on the original V and H, in both source exponent ranges. -/
private theorem exists_unique_full_dirichlet_step
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    {h : ℝ} (hh : 0 < h) (q f : PParabolic.FunctionSpaces.ValueLp D)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) :
    ∃! z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb, ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (a x+z.gradientLp x)) (v.gradientLp x))
        (PParabolic.FunctionSpaces.spatialMeasure D) ∧
      h⁻¹*inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) he)-q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he))+
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x+z.gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        -inner ℝ f ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he)) := by
  let G := PParabolic.FunctionSpaces.DirichletSpace.gradientLinearIsometry (hn := hn) (p := p) (ho := ho) (hb := hb)
  let Q := PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueContinuousLinearMap (hn := hn) (ho := ho) (hb := hb) he
  have hpair (z v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      PParabolic.Existence.Internal.Replacement.fluxPairing p (a+G z) (G v) =
        ∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x+z.gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    rw [PParabolic.Existence.Internal.Replacement.fluxPairing_apply]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add a (G z)] with x hx
    rw [hx,Pi.add_apply]
    rfl
  obtain ⟨z,hz⟩ := exists_fullEuler_step p G Q hh q f a
  refine ⟨z,fun v => ⟨PParabolic.Equation.Internal.integrable_pFlux_inner p ((Lp.memLp a).add (Lp.memLp z.gradientLp))
    (Lp.memLp v.gradientLp), ?_⟩, ?_⟩
  · rw [← hpair]
    exact hz v
  · intro w hw
    apply fullEuler_step_unique p G Q (PParabolic.FunctionSpaces.DirichletSpace.toValueLp_injective he) hh q f a w z
    · intro v
      rw [hpair]
      exact (hw v).2
    · exact hz

/-- Full-flux finite chains from actual Lp shifts and H loads, with arbitrary initial H data.
All positive-time V witnesses are constructed by the full-range step theorem. -/
private theorem exists_unique_full_dirichlet_chain
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    {h : ℝ} (hh : 0 < h) (q : PParabolic.FunctionSpaces.ValueLp D) (N : ℕ)
    (a : Fin N → Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) (f : Fin N → PParabolic.FunctionSpaces.ValueLp D) :
    ∃! u : Fin (N+1) → PParabolic.FunctionSpaces.ValueLp D,
      ∃ w : Fin N → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        u 0=q ∧ ∀ k : Fin N, u k.succ=(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) he) ∧
          ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
            Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (a k x+(w k).gradientLp x)) (v.gradientLp x))
              (PParabolic.FunctionSpaces.spatialMeasure D) ∧
            h⁻¹*inner ℝ (u k.succ-u k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he))+
              (∫ x, inner ℝ (PParabolic.Equation.pFlux p (a k x+(w k).gradientLp x)) (v.gradientLp x)
                ∂PParabolic.FunctionSpaces.spatialMeasure D) = -inner ℝ (f k) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he)) := by
  classical
  have hs (k : Fin N) (q₀ : PParabolic.FunctionSpaces.ValueLp D) :=
    exists_unique_full_dirichlet_step hn p ho hb he hh q₀ (f k) (a k)
  let step (k : Fin N) (q₀ : PParabolic.FunctionSpaces.ValueLp D) := (hs k q₀).exists.choose
  have hstep (k : Fin N) (q₀ : PParabolic.FunctionSpaces.ValueLp D) := (hs k q₀).exists.choose_spec
  let u : Fin (N+1) → PParabolic.FunctionSpaces.ValueLp D := Fin.induction q
    (fun k q₀ => (PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (step k q₀)) he))
  let w : Fin N → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun k => step k (u k.castSucc)
  have hu : u 0=q ∧ ∀ k : Fin N, u k.succ=(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := (w k)) he) ∧
      ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
        Integrable (fun x => inner ℝ (PParabolic.Equation.pFlux p (a k x+(w k).gradientLp x)) (v.gradientLp x))
          (PParabolic.FunctionSpaces.spatialMeasure D) ∧
        h⁻¹*inner ℝ (u k.succ-u k.castSucc) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he))+
          (∫ x, inner ℝ (PParabolic.Equation.pFlux p (a k x+(w k).gradientLp x)) (v.gradientLp x)
            ∂PParabolic.FunctionSpaces.spatialMeasure D) = -inner ℝ (f k) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he)) :=
    ⟨rfl, fun k => ⟨rfl,hstep k (u k.castSucc)⟩⟩
  refine ⟨u,⟨w,hu⟩,?_⟩
  rintro v ⟨z,hz⟩
  apply funext
  apply Fin.induction
  · exact hz.1.trans hu.1.symm
  · intro k hk
    have hev := (hz.2 k).2
    rw [(hz.2 k).1,hk] at hev
    have heq : z k=w k := (hs k (u k.castSucc)).unique hev (hstep k (u k.castSucc))
    rw [(hz.2 k).1,heq,← (hu.2 k).1]

/-- Exact tested identity for any full-flux step. -/
private theorem full_dirichlet_step_energy_identity
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    {h : ℝ} (hh : 0 < h) (q f : PParabolic.FunctionSpaces.ValueLp D)
    (a : Lp (PParabolic.HilbertVec n) p.q (PParabolic.FunctionSpaces.spatialMeasure D)) (z : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb)
    (hz : ∀ v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
      h⁻¹*inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) he)-q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he))+
        (∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x+z.gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
        -inner ℝ f ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he))) :
    (‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) he)‖^2-‖q‖^2+‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) he)-q‖^2)/2+
      h*(∫ x, inner ℝ (PParabolic.Equation.pFlux p (a x+z.gradientLp x)) (z.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      -h*inner ℝ f ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) he)) := by
  have hi : inner ℝ ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) he)-q) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) he)) =
      (‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) he)‖^2-‖q‖^2+‖(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) he)-q‖^2)/2 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq]
    have hs := norm_sub_sq_real ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) he)) q
    have hc := real_inner_comm q ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := z) he))
    linarith only [hs,hc]
  have ht := congrArg (fun r : ℝ => h*r) (hz z)
  rw [hi,mul_add,← mul_assoc,mul_inv_cancel₀ hh.ne',one_mul] at ht
  linarith only [ht]
end Wiener.Replacement

namespace Wiener.Replacement
/-- Supporting-plane estimate for the full flux, in both source exponent ranges. -/
private theorem fullFlux_supporting_bound {n : ℕ} (p : PParabolic.Exponent) (X Y : PParabolic.HilbertVec n) :
    ‖X+Y‖^p.val - ‖Y‖^p.val ≤ p.val * inner ℝ (PParabolic.Equation.pFlux p (X+Y)) X := by
  let g : ℝ → ℝ := fun t => ‖Y+t • X‖^p.val
  have hc : ConvexOn ℝ univ g := by
    have h := (PParabolic.Equation.Internal.convexOn_norm_p_rpow (n := n) p).comp_affineMap
      (AffineMap.lineMap Y (Y+X))
    simpa only [preimage_univ, Function.comp_def, AffineMap.lineMap_apply_module',
      add_sub_cancel_right, add_comm, g] using h
  have hd := PParabolic.Equation.Internal.hasDerivAt_norm_p_rpow_line p Y X 1
  have h := hc.slope_le_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one hd
  simpa [slope, g, add_comm] using h

private theorem norm_add_power_bound {n : ℕ} (p : PParabolic.Exponent) (U V : PParabolic.HilbertVec n) :
    ‖U+V‖^p.val ≤ (2:ℝ)^p.val * (‖U‖^p.val+‖V‖^p.val) := by
  have hm : ‖U+V‖ ≤ 2 * max ‖U‖ ‖V‖ := by
    have h := norm_add_le U V
    have hU := le_max_left ‖U‖ ‖V‖
    have hV := le_max_right ‖U‖ ‖V‖
    linarith only [h,hU,hV]
  calc
    _ ≤ (2 * max ‖U‖ ‖V‖)^p.val := Real.rpow_le_rpow (norm_nonneg _) hm p.pos.le
    _ = (2:ℝ)^p.val * max (‖U‖^p.val) (‖V‖^p.val) := by
      rw [Real.mul_rpow (by norm_num) ((norm_nonneg U).trans (le_max_left _ _)),
        Real.rpow_max (norm_nonneg U) (norm_nonneg V) p.pos.le]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (max_le_add_of_nonneg (Real.rpow_nonneg (norm_nonneg U) _)
        (Real.rpow_nonneg (norm_nonneg V) _)) (Real.rpow_nonneg (by norm_num) _)

/-- The source's p-only coercivity constants, with no restriction to p>2. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_fullFlux_coercivity_constants (p : PParabolic.Exponent) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (X Y : PParabolic.HilbertVec n),
      c * ‖X‖^p.val - C * ‖Y‖^p.val ≤ inner ℝ (PParabolic.Equation.pFlux p (X+Y)) X := by
  let K : ℝ := (2:ℝ)^p.val
  have hK : 0 < K := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨1/(K*p.val), 2/p.val, one_div_pos.mpr (mul_pos hK p.pos),
    div_pos (by norm_num) p.pos, ?_⟩
  intro n X Y
  have h := Wiener.Replacement.norm_add_power_bound p (X+Y) (-Y)
  simp only [add_neg_cancel_right, norm_neg] at h
  have hs := Wiener.Replacement.fullFlux_supporting_bound p X Y
  apply (mul_le_mul_iff_right₀ p.pos).mp
  have hi : p.val * (1 / (K * p.val) * ‖X‖ ^ p.val - 2 / p.val * ‖Y‖ ^ p.val) =
      ‖X‖^p.val/K - 2*‖Y‖^p.val := by field_simp [p.pos.ne', hK.ne']
  rw [hi]
  have hn : ‖X‖^p.val/K ≤ ‖X+Y‖^p.val+‖Y‖^p.val :=
    (div_le_iff₀ hK).mpr (by simpa only [K, mul_comm] using h)
  linarith only [hs,hn]
end Wiener.Replacement

namespace Wiener.Replacement
open Wiener.Evolution
/-- Whole shifted-step existence, including the p-only coercivity used by Brouwer. -/
theorem _root_.PParabolic.Existence.Internal.Replacement.exists_lifted_euler_chain (p : PParabolic.Exponent) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (X Y : PParabolic.HilbertVec n),
      c * ‖X‖^p.val - C * ‖Y‖^p.val ≤ inner ℝ (PParabolic.Equation.pFlux p (X+Y)) X) ∧
    (∀ (n : ℕ) (hn : 2 ≤ n)
      (_hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
      (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
      (_hl : PParabolic.Analysis.HasLipschitzBoundary D)
      (he : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
      (a b : ℝ) (hab : a < b) (F : PParabolic.Existence.Replacement.SmoothLifting D a b) (q : PParabolic.FunctionSpaces.ValueLp D)
      (N : ℕ) (hN : 0 < N),
      ∃! u : Fin (N+1) → PParabolic.FunctionSpaces.ValueLp D,
        ∃ w : Fin N → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb,
          PParabolic.Existence.Internal.Replacement.IsLiftedEulerChain hn p ho hb he hab hN F q u w) := by
  classical
  refine ⟨PParabolic.Existence.Internal.Replacement.exists_fullFlux_coercivity_constants p,?_⟩
  intro n hn _hp D ho hb _hl he a b hab F q N hN
  choose A hA using (fun k : Fin N => PParabolic.Existence.Internal.Replacement.exists_spatial_class_of_lifting_memLp ho
    (PParabolic.Existence.Internal.Replacement.memLp_liftingAverageGradient_succ ho hb hab hN F k p.q))
  choose f hf using (fun k : Fin N => PParabolic.Existence.Internal.Replacement.exists_spatial_class_of_lifting_memLp ho
    (PParabolic.Existence.Internal.Replacement.memLp_lifting_cell_forcing ho hb hab hN F k))
  have hflux (k : Fin N) (z v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      Integrable (fun x : D => inner ℝ (PParabolic.Equation.pFlux p (z.gradientLp x.val+
        PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F k.succ x)) (v.gradientLp x.val))
        (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
      (∫ x, inner ℝ (PParabolic.Equation.pFlux p (A k x+z.gradientLp x)) (v.gradientLp x) ∂PParabolic.FunctionSpaces.spatialMeasure D) =
      (∫ x : D, inner ℝ (PParabolic.Equation.pFlux p (z.gradientLp x.val+
        PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F k.succ x)) (v.gradientLp x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := by
    have hi := (PParabolic.Existence.Internal.Replacement.integrable_liftingDomain_iff ho _).mp
      (PParabolic.Equation.Internal.integrable_pFlux_inner p ((Lp.memLp (A k)).add (Lp.memLp z.gradientLp)) (Lp.memLp v.gradientLp))
    have heq : (fun x : D => inner ℝ (PParabolic.Equation.pFlux p (A k x.val+z.gradientLp x.val)) (v.gradientLp x.val))
        =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho] (fun x => inner ℝ (PParabolic.Equation.pFlux p (z.gradientLp x.val+
          PParabolic.Existence.Internal.Replacement.liftingAverageGradient hab hN F k.succ x)) (v.gradientLp x.val)) := by
      filter_upwards [hA k] with x hx
      rw [hx,add_comm]
    refine ⟨hi.congr heq,?_⟩
    rw [← PParabolic.Existence.Internal.Replacement.integral_liftingDomain ho]
    exact integral_congr_ae heq
  have hforce (k : Fin N) (v : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb) :
      Integrable (fun x : D => ((PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.succ x-
        PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.castSucc x)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val))
        (PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) ∧
      inner ℝ (f k) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he)) =
      (∫ x : D, ((PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.succ x-
        PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.castSucc x)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val)
        ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho) := by
    have hi := (PParabolic.Existence.Internal.Replacement.integrable_liftingDomain_iff ho _).mp
      ((Lp.memLp (f k)).integrable_mul (Lp.memLp ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he))))
    have heq : (fun x : D => f k x.val*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val)) =ᵐ[PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho]
        (fun x => ((PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.succ x-
          PParabolic.Existence.Internal.Replacement.liftingAverage hab hN F k.castSucc x)/PParabolic.FunctionSpaces.Internal.Evolution.uniformStep a b N)*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val)) := by
      filter_upwards [hf k] with x hx
      rw [hx]
    refine ⟨hi.congr heq,?_⟩
    calc
      inner ℝ (f k) ((PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he)) = ∫ x, f k x*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
        rw [L2.inner_def]
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => by
          simp only [RCLike.inner_apply,conj_trivial]; exact mul_comm _ _)
      _ = ∫ x : D, f k x.val*(PParabolic.FunctionSpaces.Internal.Legacy.DirichletSpace.toValueLp (u := v) he x.val) ∂PParabolic.Existence.Internal.Replacement.liftingDomainMeasure D ho :=
        (PParabolic.Existence.Internal.Replacement.integral_liftingDomain ho _).symm
      _ = _ := integral_congr_ae heq
  obtain ⟨u,⟨w,hu⟩,huniq⟩ := Wiener.Replacement.exists_unique_full_dirichlet_chain hn p ho hb he
    (PParabolic.FunctionSpaces.Internal.Evolution.uniformStep_pos hab hN) q N A f
  refine ⟨u,⟨w,hu.1,fun k => ⟨(hu.2 k).1,fun v => ?_⟩⟩,?_⟩
  · refine ⟨(hflux k (w k) v).1,(hforce k v).1,?_⟩
    rw [← (hflux k (w k) v).2,← (hforce k v).2]
    exact ((hu.2 k).2 v).2
  · rintro u' ⟨w',hw'⟩
    apply huniq u'
    refine ⟨w',hw'.1,fun k => ⟨(hw'.2 k).1,fun v => ?_⟩⟩
    refine ⟨PParabolic.Equation.Internal.integrable_pFlux_inner p ((Lp.memLp (A k)).add (Lp.memLp (w' k).gradientLp))
      (Lp.memLp v.gradientLp),?_⟩
    rw [(hflux k (w' k) v).2,(hforce k v).2]
    exact ((hw'.2 k).2 v).2.2

end Wiener.Replacement
