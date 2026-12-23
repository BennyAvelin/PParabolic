/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Boundary.Necessity.SingularTailStructuralWindow
public import PParabolic.Boundary.Necessity.SingularTailIndexShift
public import PParabolic.Obstacle.Penalty.Necessity.PenaltyActualForcingEnergy
public import PParabolic.Boundary.Necessity.SingularTailSourceMassTransport
public import PParabolic.Boundary.Necessity.SingularTailZeroTrace
public import PParabolic.Boundary.Necessity.IterationSourceLocal
public import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction
public import PParabolic.Boundary.Necessity.SingularTailPotentialConvergence
public import PParabolic.Obstacle.Penalty.Necessity.SmoothPenaltyHorizonIdentification
public import PParabolic.Boundary.Necessity.SingularTailNormalizedExcess
public import PParabolic.Boundary.Necessity.SingularAmbientPenalties
public import PParabolic.Capacity.Necessity.SmoothPenaltyEnergyMassIdentified
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set MeasureTheory Wiener Wiener.Capacity Wiener.Evolution Wiener.LocalEnergy.Weak
open Wiener.Sufficiency Wiener.Evolution.Penalty Wiener.Replacement Wiener.LocalEnergy.Weak.Trace Wiener.LocalEnergy.Singular.Comparison
open Filter
open scoped Topology ENNReal BigOperators

/-- A source window contains its ball, both endpoints and the whole closed
cylinder needed to restrict the actual energy path. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_window_geometry {n : ℕ} (N : ℕ) (p : PParabolic.Exponent)
    (R b c : ℝ) (bseq : ℕ → ℝ) (hbseq : ∀ k, 0 < bseq k)
    (hwin : ∀ k, closure (PParabolic.euclideanBall (n := n)
      (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))) ×ˢ
      Icc (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k-1)) (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k)) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) :
    ∀ (j : ℤ) (_hj : (N:ℤ)-1 ≤ j),
      let k := (j-((N:ℤ)-1)).toNat
      let r := PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) j
      let s := PParabolic.Boundary.Necessity.iterationTime (j-1)
      let t := PParabolic.Boundary.Necessity.iterationTime (j-1)+2*PParabolic.Capacity.Necessity.dyadicTime j
      0 < r ∧ s < t ∧ b < s ∧ t < c ∧
      closure (PParabolic.euclideanBall (n := n) r) ×ˢ Icc s t ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∧
      PParabolic.euclideanBall (n := n) r ⊆ PParabolic.euclideanBall R := by
  intro j hj
  let k := (j-((N:ℤ)-1)).toNat
  have hk : (N:ℤ)-1+(k:ℤ) = j := by dsimp [k]; omega
  have hr : 0 < PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) j := PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val (bseq k) j (hbseq k)
  have hst : PParabolic.Boundary.Necessity.iterationTime (j-1) < PParabolic.Boundary.Necessity.iterationTime (j-1)+2*PParabolic.Capacity.Necessity.dyadicTime j :=
    lt_add_of_pos_right _ (mul_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos j))
  have htime : PParabolic.Boundary.Necessity.iterationTime (j-1)+2*PParabolic.Capacity.Necessity.dyadicTime j = PParabolic.Boundary.Necessity.iterationTime j := by
    have hh := PParabolic.Boundary.Internal.Necessity.iteration_time_identities j
    rw [hh.1,hh.2.1]
    ring
  have hw := hwin k
  rw [hk] at hw
  have hwin' : closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) j)) ×ˢ
      Icc (PParabolic.Boundary.Necessity.iterationTime (j-1)) (PParabolic.Boundary.Necessity.iterationTime (j-1)+2*PParabolic.Capacity.Necessity.dyadicTime j) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by simpa only [htime] using hw
  have hz : (0 : PParabolic.Space n) ∈ PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) j) := by
    change PParabolic.spatialLength (0 : PParabolic.Space n) < _
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec, WithLp.toLp_zero, norm_zero] using hr
  have hs := hwin' (show ((0 : PParabolic.Space n), PParabolic.Boundary.Necessity.iterationTime (j-1)) ∈ _ from ⟨subset_closure hz, left_mem_Icc.mpr hst.le⟩)
  have ht := hwin' (show ((0 : PParabolic.Space n), PParabolic.Boundary.Necessity.iterationTime (j-1)+2*PParabolic.Capacity.Necessity.dyadicTime j) ∈ _ from ⟨subset_closure hz, right_mem_Icc.mpr hst.le⟩)
  refine ⟨hr,hst,hs.2.1,ht.2.2,hwin',?_⟩
  intro x hx
  exact (hwin' (show (x,PParabolic.Boundary.Necessity.iterationTime (j-1)) ∈ _ from ⟨subset_closure hx,left_mem_Icc.mpr hst.le⟩)).1
/-- The density selected from the actual penalty equation has the source
budget on every iteration cylinder. -/
private theorem singular_tail_actual_forcing_mass {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (N : ℕ) (R b c a C0 : ℝ) (hbc : b < c)
    (bseq : ℕ → ℝ) (hbseq : ∀ k, 0 < bseq k)
    (hwin : ∀ k, closure (PParabolic.euclideanBall (n := n)
      (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))) ×ˢ
      Icc (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k-1)) (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k)) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψbound : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (j : ℕ) (u g : PParabolic.Space n × ℝ → ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbc 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) P)
    (hu : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hubound : ∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u y ∧ u y ≤ a)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] P.interior t)
    (hsource : ∀ k, ∀ z ∈ PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)),
      g z = ((j+1:ℕ):ℝ)*max (ψ z-u z) 0)
    (hbudget : ∀ k, (∫ z in PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)),
      g z ∂(volume.prod volume)) ≤ C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))^n) :
    ∃ (f : PParabolic.Space n × ℝ → ℝ)
      (z : PParabolic.FunctionSpaces.Evolution.Time b c → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R))
      (d : PParabolic.FunctionSpaces.Evolution.Time b c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)),
      Measurable f ∧
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp P z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
        (fun y => f (y.1,y.2.val)) z d ∧
      (∀ᵐ y ∂(volume.prod volume), y ∈ PParabolic.euclideanBall R ×ˢ Ioo b c →
        0 ≤ f y ∧ f y ≤ ((j+1:ℕ):ℝ)*a) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ P.interior t x ∧ P.interior t x ≤ a) ∧
      ∀ k, (∫ y, f (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)))
        (PParabolic.Boundary.Necessity.iterationTime (((N:ℤ)-1+k)-1))
        (PParabolic.Boundary.Necessity.iterationTime (((N:ℤ)-1+k)-1)+2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k))) ≤
        C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))^n := by
  obtain ⟨f,z,d,hfm,hfb,hW,he,hpb,hfeq⟩ :=
    PParabolic.Obstacle.Internal.Necessity.penalty_actual_forcing_energy_witness hn p hp R b c a hbc ψ hψ hψbound j u P hsol hu hubound hrep
  refine ⟨f,z,d,hfm,hW,he,hfb,hpb,?_⟩
  intro k
  let i : ℤ := (N:ℤ)-1+k
  let r : ℝ := PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) i
  have hi : (N:ℤ)-1 ≤ i := by dsimp [i]; omega
  have hk : (i-((N:ℤ)-1)).toNat = k := by dsimp [i]; omega
  have hw := PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_window_geometry N p R b c bseq hbseq hwin i hi
  simp only [hk] at hw
  have hfg : ∀ y ∈ PParabolic.euclideanBall (n := n) r ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime i) (-2*PParabolic.Capacity.Necessity.dyadicTime i), f y = g y := by
    intro y hy
    have hid := PParabolic.Boundary.Internal.Necessity.iteration_time_identities i
    have ht : PParabolic.Boundary.Necessity.iterationTime (i-1)+2*PParabolic.Capacity.Necessity.dyadicTime i = PParabolic.Boundary.Necessity.iterationTime i := by rw [hid.1,hid.2.1]; ring
    have hy' : y ∈ closure (PParabolic.euclideanBall (n := n) r) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (i-1)) (PParabolic.Boundary.Necessity.iterationTime (i-1)+2*PParabolic.Capacity.Necessity.dyadicTime i) := by
      refine ⟨subset_closure hy.1,?_,?_⟩
      · rw [hid.1]; exact hy.2.1.le
      · rw [ht,hid.2.1]; exact hy.2.2.le
    have hQ := hw.2.2.2.2.1 hy'
    rw [hfeq y hQ, hsource k y hy]
  exact PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_mass_transport (PParabolic.euclideanBall (n := n) r)
    (PParabolic.Analysis.isOpen_euclideanBall r).measurableSet i f g _ hfg (hbudget k)

/-- Restrict one actual forced path and retain both source endpoint slices and
its almost-everywhere physical bounds on a closed interior window. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_actual_forced_window {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (R b T ρ s t H : ℝ) (hball : PParabolic.euclideanBall ρ ⊆ PParabolic.euclideanBall R)
    (hbs : b ≤ s) (hst : s < t) (htT : t ≤ T)
    (u f : PParabolic.Space n × ℝ → ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R))
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R))
    (hW : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp P z d)
    (he : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
      (fun y => f (y.1,y.2.val)) z d)
    (hrep : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (P.interior τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => u (x,τ.val))
    (hcont : ContinuousOn u (closure (PParabolic.euclideanBall (n := n) ρ) ×ˢ Icc s t))
    (hbound : ∀ y ∈ PParabolic.euclideanBall (n := n) ρ ×ˢ Ioo s t, 0 ≤ u y ∧ u y ≤ H) :
    ∃ (z' : PParabolic.FunctionSpaces.Evolution.Time s t → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall ρ))
      (d' : PParabolic.FunctionSpaces.Evolution.Time s t → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall ρ) (PParabolic.Analysis.isBounded_euclideanBall ρ)),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall ρ) (PParabolic.Analysis.isBounded_euclideanBall ρ) hp
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hball (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hbs htT)) z' d' ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall ρ) (PParabolic.Analysis.isBounded_euclideanBall ρ) hp
        (fun y => f (y.1,y.2.val)) z' d' ∧
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hball (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hbs htT)) (PParabolic.FunctionSpaces.Evolution.initialTime hst) : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall ρ)] (fun x => u (x,s)) ∧
      ((PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hball (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hbs htT)) (PParabolic.FunctionSpaces.Evolution.terminalTime hst) : PParabolic.Space n → ℝ) =ᵐ[
        PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall ρ)] (fun x => u (x,t)) ∧
      ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s t, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall ρ),
        0 ≤ (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hball (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hbs htT)).interior τ x ∧
          (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hball (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hbs htT)).interior τ x ≤ H := by
  let zw : PParabolic.FunctionSpaces.Evolution.Time s t → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R) := fun τ => z (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbs htT τ)
  let dw : PParabolic.FunctionSpaces.Evolution.Time s t → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) :=
    fun τ => d (PParabolic.Equation.LocalEnergy.Weak.Trace.timeWindowInclusion hbs htT τ)
  have hW' : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
      (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hbs htT) zw dw := hW.restrictWindow hbs htT
  have he' : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
      (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s t => f (y.1,y.2.val)) zw dw :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hbs htT).ae he
  obtain ⟨hinner, heinner⟩ := PParabolic.Capacity.Internal.LocalEnergy.Singular.Comparison.restrict_forced_witness hp hball hW' he'
  have hslice := PParabolic.Boundary.Internal.Necessity.continuous_source_restricted_path_slices (PParabolic.Analysis.isOpen_euclideanBall ρ).measurableSet
    (PParabolic.Analysis.isBounded_euclideanBall (n := n) ρ).isCompact_closure hball hbs hst htT u hcont P hrep
  refine ⟨_,_,hinner,heinner,hslice (PParabolic.FunctionSpaces.Evolution.initialTime hst),hslice (PParabolic.FunctionSpaces.Evolution.terminalTime hst),?_⟩
  have ht : ∀ᵐ τ ∂PParabolic.FunctionSpaces.Evolution.timeMeasure s t,
      ((PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P hbs htT).interior τ : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        fun x => u (x,τ.val) := (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.quasiMeasurePreserving_timeWindowInclusion hbs htT).ae hrep
  have hsmall := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath_raw hball _ ht
  filter_upwards [hsmall] with τ hτ
  filter_upwards [hτ, ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall ρ).measurableSet] with x hx hmem
  rw [hx]
  exact hbound (x,τ.val) ⟨hmem,τ.property⟩

/-- A literal nonnegative bounded source remains measurable and bounded on a
smaller iteration window. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_window_forcing_facts {n : ℕ} (D A : Set (PParabolic.Space n))
    (hA : MeasurableSet A) (b T s t F : ℝ)
    (hinc : A ×ˢ Ioo s t ⊆ D ×ˢ Ioo b T)
    (f : PParabolic.Space n × ℝ → ℝ) (hfm : Measurable f)
    (hf : ∀ᵐ y ∂(volume.prod volume), y ∈ D ×ˢ Ioo b T → 0 ≤ f y ∧ f y ≤ F) :
    AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s t => f (y.1,y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure A s t) ∧
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure A s t, 0 ≤ f (y.1,y.2.val)) ∧
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure A s t, |f (y.1,y.2.val)| ≤ F) := by
  have hmeas : Measurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time s t => f (y.1,y.2.val)) :=
    hfm.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd))
  have hAE : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A s t, 0 ≤ f y ∧ f y ≤ F := by
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A s t = (volume.prod volume).restrict (A ×ˢ Ioo s t) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
    rw [hμ]
    filter_upwards [ae_restrict_of_ae hf, ae_restrict_mem (hA.prod measurableSet_Ioo)] with y hy hyA
    exact hy (hinc hyA)
  have hAE' := (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (D := A) (b := s) (T := t)).mpr hAE
  refine ⟨hmeas.aestronglyMeasurable,?_,?_⟩
  · filter_upwards [hAE'] with y hy
    exact hy.1
  · filter_upwards [hAE'] with y hy
    simpa only [abs_of_nonneg hy.1] using hy.2

/-- Apply the source iteration to one actual penalty path with the fixed tail
source budget. The recurrence does not depend on the truncation or penalty. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_actual_penalty_iteration {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (N : ℕ) (R b c a C0 : ℝ) (hbc : b < c)
    (hb0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) (h0c : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ c)
    (bseq : ℕ → ℝ)
    (hbseq : ∀ k, 0 < bseq k ∧ PParabolic.Capacity.Necessity.regularizationAlpha p.val*bseq k ≤ bseq (k+1) ∧
      bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*bseq k)
    (hsum : Summable bseq)
    (hwin : ∀ k, closure (PParabolic.euclideanBall (n := n)
      (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))) ×ˢ
      Icc (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k-1)) (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k)) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψbound : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (q : ℕ) (u g : PParabolic.Space n × ℝ → ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbc 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (q+1) ψ) P)
    (hu : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hubound : ∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u y ∧ u y ≤ a)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] P.interior t)
    (hzero : P ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨hb0,h0c⟩⟩ = 0)
    (hsource : ∀ k, ∀ y ∈ PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)),
      g y = ((q+1:ℕ):ℝ)*max (ψ y-u y) 0)
    (hbudget : ∀ k, (∫ y in PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)),
      g y ∂(volume.prod volume)) ≤ C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))^n) :
    let base : ℤ := (N:ℤ)-1
    let β : ℤ → ℝ := fun j => bseq (j-base).toNat
    let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
    let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
    let hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
    let hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
    let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
    let Cθ := Classical.choose hstep
    let levels := PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Cθ β r
    ∀ (j : ℤ) (hj : base ≤ j),
      (∫ x in PParabolic.euclideanBall (n := n) (r (j+1)), max (u (x,PParabolic.Boundary.Necessity.iterationTime j)-levels ⟨j,by omega⟩) 0) ≤
        C0*β j*(r j)^(n:ℝ) := by
  classical
  let base : ℤ := (N:ℤ)-1
  let β : ℤ → ℝ := fun j => bseq (j-base).toNat
  let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
  have hβ := PParabolic.Boundary.Internal.Necessity.singular_tail_integer_reindex N bseq (PParabolic.Capacity.Necessity.regularizationAlpha p.val) hbseq hsum
  have hb : ∀ j, base ≤ j → 0 < β j := hβ.1
  have hratio : ∀ j, base ≤ j → PParabolic.Capacity.Necessity.regularizationAlpha p.val*β j ≤ β (j+1) ∧
      β (j+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*β j := hβ.2.1
  have hs : Summable (fun j : {j : ℤ // base ≤ j} => β j.val) := hβ.2.2.1
  have hbp : ∀ k, 0 < bseq k := fun k => (hbseq k).1
  obtain ⟨f,z,d,hfm,hW,he,hfglobal,hPglobal,hMassNat⟩ :=
    Wiener.Necessity.singular_tail_actual_forcing_mass hn p hp N R b c a C0 hbc bseq hbp hwin ψ hψ hψbound q u g P hsol hu hubound hrep hsource hbudget
  have hGeo (j : ℤ) (hj : base ≤ j) :=
    PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_window_geometry N p R b c bseq hbp hwin j hj
  let w (j : ℤ) : ℝ := PParabolic.Boundary.Necessity.iterationTime (j-1)+2*PParabolic.Capacity.Necessity.dyadicTime j
  let Pj (j : ℤ) (hj : base ≤ j) : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (hGeo j hj).2.2.2.2.2 (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P (hGeo j hj).2.2.1.le (hGeo j hj).2.2.2.1.le)
  have hlocal : ∀ (j : ℤ) (hj : base ≤ j),
      ∃ (z' : PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (r j)))
        (d' : PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
          (PParabolic.Analysis.isOpen_euclideanBall (r j)) (PParabolic.Analysis.isBounded_euclideanBall (r j))),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (r j)) (PParabolic.Analysis.isBounded_euclideanBall (r j)) hp (Pj j hj) z' d' ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall (r j)) (PParabolic.Analysis.isBounded_euclideanBall (r j)) hp
        (fun y => f (y.1,y.2.val)) z' d' ∧
      ((Pj j hj) (PParabolic.FunctionSpaces.Evolution.initialTime (hGeo j hj).2.1) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (r j))]
        (fun x => u (x,PParabolic.Boundary.Necessity.iterationTime (j-1))) ∧
      ((Pj j hj) (PParabolic.FunctionSpaces.Evolution.terminalTime (hGeo j hj).2.1) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (r j))]
        (fun x => u (x,PParabolic.Boundary.Necessity.iterationTime j)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (r j)),
        0 ≤ (Pj j hj).interior t x ∧ (Pj j hj).interior t x ≤ a := by
    intro j hj
    have hgeo := hGeo j hj
    have hcont : ContinuousOn u (closure (PParabolic.euclideanBall (n := n) (r j)) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j)) := by
      apply hu.mono
      intro y hy
      have hy' := hgeo.2.2.2.2.1 hy
      exact ⟨hy'.1,hy'.2.1⟩
    have hbound : ∀ y ∈ PParabolic.euclideanBall (n := n) (r j) ×ˢ Ioo (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j),
        0 ≤ u y ∧ u y ≤ a := by
      intro y hy
      have hy' := hgeo.2.2.2.2.1 ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
      exact hubound y ⟨hy'.1,hy'.2.1⟩
    have hrep' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => u (x,t.val) :=
      hrep.mono (fun _ h => h.symm)
    have hw := PParabolic.Boundary.Internal.Necessity.singular_tail_actual_forced_window hn p hp R b c (r j) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) a
      hgeo.2.2.2.2.2 hgeo.2.2.1.le hgeo.2.1 hgeo.2.2.2.1.le u f P z d hW he hrep' hcont hbound
    have hid := PParabolic.Boundary.Internal.Necessity.iteration_time_identities j
    have ht : w j = PParabolic.Boundary.Necessity.iterationTime j := by dsimp [w]; rw [hid.1,hid.2.1]; ring
    simpa only [Pj,ht] using hw
  choose z' d' hW' he' hinit hterm hPbound using hlocal
  have hfacts : ∀ (j : ℤ) (hj : base ≤ j),
      AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) => f (y.1,y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j)) ∧
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j), 0 ≤ f (y.1,y.2.val)) ∧
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j), |f (y.1,y.2.val)| ≤ ((q+1:ℕ):ℝ)*a) := by
    intro j hj
    have hgeo := hGeo j hj
    apply PParabolic.Boundary.Internal.Necessity.singular_tail_window_forcing_facts (PParabolic.euclideanBall R) (PParabolic.euclideanBall (r j))
      (PParabolic.Analysis.isOpen_euclideanBall (r j)).measurableSet b c _ _ _ ?_ f hfm hfglobal
    intro y hy
    have h := hgeo.2.2.2.2.1 ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    exact h
  have hMass : ∀ (j : ℤ) (_hj : base ≤ j),
      (∫ y, f (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j)) ≤
        C0*β j*(r j)^(n:ℝ) := by
    intro j hj
    let k := (j-base).toNat
    have hk : base+(k:ℤ) = j := by dsimp [k]; omega
    have hh := hMassNat k
    rw [hk] at hh
    simpa only [r,β,k,Real.rpow_natCast] using hh
  have hzeroU : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (r base)),
      u (x,PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) = 0 := by
    have hj : base ≤ base := le_rfl
    have hg := hGeo base hj
    have hindex : base-1 = (N:ℤ)-2 := by dsimp [base]; omega
    have hcont : ContinuousOn u (closure (PParabolic.euclideanBall (n := n) (r base)) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (base-1)) (w base)) := by
      apply hu.mono
      intro y hy
      have hh := hg.2.2.2.2.1 hy
      exact ⟨hh.1,hh.2.1⟩
    have hrep' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => u (x,t.val) :=
      hrep.mono (fun _ h => h.symm)
    have hz : P ⟨PParabolic.Boundary.Necessity.iterationTime (base-1),⟨hg.2.2.1.le,hg.2.1.le.trans hg.2.2.2.1.le⟩⟩ = 0 := by
      simpa only [hindex] using hzero
    have hh := PParabolic.Boundary.Internal.Necessity.continuous_source_zero_initial_restricted
      (PParabolic.Analysis.isOpen_euclideanBall (r base)).measurableSet
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) (r base)).isCompact_closure hg.2.2.2.2.2
      hg.2.2.1.le hg.2.1 hg.2.2.2.1.le u hcont P hrep' hz
    simpa only [hindex] using hh
  have hres := PParabolic.Boundary.Internal.Necessity.iteration_nested_balls_source n N p C0 hn hpc hp2 β hb hratio u f a (((q+1:ℕ):ℝ)*a)
    Pj z' d' hW' he' hinit hterm hzeroU hPbound
    (fun j hj => (hfacts j hj).1) (fun j hj => (hfacts j hj).2.2)
    (fun j hj => (hfacts j hj).2.1) hMass hs
  obtain ⟨Cθ,hCθ,hzero',hmono,hnonneg,hexcess,hlevel,htime,hlimit,hrest⟩ := hres
  rw [hCθ] at hexcess
  dsimp only
  intro j hj
  exact (hexcess j hj).trans (hMass j hj)

/-- For one penalty index, the penalized solution on the reference cylinder has a forcing term `f` with an energy
witness, the forced equation, `0 ≤ f ≤ (j + 1) * a`, the identity of `f` with the penalty source, and the source
budget on every window of the iteration. This is the source bound of `s:local-budget` in the form used by the
pointwise iteration bound `s:iteration-point`. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_finite_forcing_mass_with_identity {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (N : ℕ) (R b c a C0 : ℝ) (hbc : b < c)
    (bseq : ℕ → ℝ) (hbseq : ∀ k, 0 < bseq k)
    (hwin : ∀ k, closure (PParabolic.euclideanBall (n := n)
      (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))) ×ˢ
      Icc (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k-1)) (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k)) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hψbound : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (j : ℕ) (u g : PParabolic.Space n × ℝ → ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbc 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) P)
    (hu : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hubound : ∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u y ∧ u y ≤ a)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] P.interior t)
    (hsource : ∀ k, ∀ z ∈ PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)),
      g z = ((j+1:ℕ):ℝ)*max (ψ z-u z) 0)
    (hbudget : ∀ k, (∫ z in PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)),
      g z ∂(volume.prod volume)) ≤ C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))^n) :
    ∃ (f : PParabolic.Space n × ℝ → ℝ)
      (z : PParabolic.FunctionSpaces.Evolution.Time b c → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R))
      (d : PParabolic.FunctionSpaces.Evolution.Time b c → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)),
      Measurable f ∧
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp P z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
        (fun y => f (y.1,y.2.val)) z d ∧
      (∀ᵐ y ∂(volume.prod volume), y ∈ PParabolic.euclideanBall R ×ˢ Ioo b c →
        0 ≤ f y ∧ f y ≤ ((j+1:ℕ):ℝ)*a) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ P.interior t x ∧ P.interior t x ≤ a) ∧
      (∀ y ∈ PParabolic.euclideanBall R ×ˢ Ioo b c,
        f y = ((j+1:ℕ):ℝ) * max (ψ y-u y) 0) ∧
      ∀ k, (∫ y, f (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure
        (PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)))
        (PParabolic.Boundary.Necessity.iterationTime (((N:ℤ)-1+k)-1))
        (PParabolic.Boundary.Necessity.iterationTime (((N:ℤ)-1+k)-1)+2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k))) ≤
        C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))^n := by
  obtain ⟨f,z,d,hfm,hfb,hW,he,hpb,hfeq⟩ :=
    PParabolic.Obstacle.Internal.Necessity.penalty_actual_forcing_energy_witness hn p hp R b c a hbc ψ hψ hψbound j u P hsol hu hubound hrep
  refine ⟨f,z,d,hfm,hW,he,hfb,hpb,hfeq,?_⟩
  intro k
  let i : ℤ := (N:ℤ)-1+k
  let r : ℝ := PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) i
  have hi : (N:ℤ)-1 ≤ i := by dsimp [i]; omega
  have hk : (i-((N:ℤ)-1)).toNat = k := by dsimp [i]; omega
  have hw := PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_window_geometry N p R b c bseq hbseq hwin i hi
  simp only [hk] at hw
  have hfg : ∀ y ∈ PParabolic.euclideanBall (n := n) r ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime i) (-2*PParabolic.Capacity.Necessity.dyadicTime i), f y = g y := by
    intro y hy
    have hid := PParabolic.Boundary.Internal.Necessity.iteration_time_identities i
    have ht : PParabolic.Boundary.Necessity.iterationTime (i-1)+2*PParabolic.Capacity.Necessity.dyadicTime i = PParabolic.Boundary.Necessity.iterationTime i := by rw [hid.1,hid.2.1]; ring
    have hy' : y ∈ closure (PParabolic.euclideanBall (n := n) r) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (i-1)) (PParabolic.Boundary.Necessity.iterationTime (i-1)+2*PParabolic.Capacity.Necessity.dyadicTime i) := by
      refine ⟨subset_closure hy.1,?_,?_⟩
      · rw [hid.1]; exact hy.2.1.le
      · rw [ht,hid.2.1]; exact hy.2.2.le
    have hQ := hw.2.2.2.2.1 hy'
    rw [hfeq y hQ, hsource k y hy]
  exact PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_mass_transport (PParabolic.euclideanBall (n := n) r)
    (PParabolic.Analysis.isOpen_euclideanBall r).measurableSet i f g _ hfg (hbudget k)

/-- For `p_c < p < 2`, a penalized solution whose sources vanish near `t = 0` and satisfy the window budgets has
`u (0, 0) ≤ C * ∑' k, b k`, with `C = Cθ * (C0 ^ (p / (p + n (p - 2))) + 2 ^ (1 / (2 - p)))`. This is the
pointwise iteration bound `s:iteration-point` of `s:iteration`, with the source bound of `s:local-budget`. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_finite_penalty_origin_estimate_from_budget {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (N : ℕ) (R b c a C0 : ℝ) (hbc : b < c) (hR : 0 < R) (hbneg : b < 0)
    (hb0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) (h0c : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ c)
    (bseq : ℕ → ℝ)
    (hbseq : ∀ k, 0 < bseq k ∧ PParabolic.Capacity.Necessity.regularizationAlpha p.val*bseq k ≤ bseq (k+1) ∧
      bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*bseq k)
    (hsum : Summable bseq)
    (hwin : ∀ k, closure (PParabolic.euclideanBall (n := n)
      (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))) ×ˢ
      Icc (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k-1)) (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k)) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hterminal : ∃ δ : ℝ, 0 < δ ∧ ∀ x t, -δ < t → ψ (x,t) = 0)
    (hψbound : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (q : ℕ) (u g : PParabolic.Space n × ℝ → ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c)
    (hsol : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hbc 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (q+1) ψ) P)
    (hu : ContinuousOn u (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hubound : ∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u y ∧ u y ≤ a)
    (hrep : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] P.interior t)
    (hzero : P ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨hb0,h0c⟩⟩ = 0)
    (hsource : ∀ k, ∀ y ∈ PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)),
      g y = ((q+1:ℕ):ℝ)*max (ψ y-u y) 0)
    (hbudget : ∀ k, (∫ y in PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)),
      g y ∂(volume.prod volume)) ≤ C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))^n) :
    let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
    let hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
    let hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
    let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
    let Cθ := Classical.choose hstep
    u (0,0) ≤ (Cθ * (C0 ^ (p.val / (p.val + (n : ℝ) * (p.val - 2))) +
      (2 : ℝ) ^ (1 / (2 - p.val)))) * (∑' k, bseq k) := by
  classical
  let base : ℤ := (N:ℤ)-1
  let β : ℤ → ℝ := fun j => bseq (j-base).toNat
  let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
  have hβ := PParabolic.Boundary.Internal.Necessity.singular_tail_integer_reindex N bseq (PParabolic.Capacity.Necessity.regularizationAlpha p.val) hbseq hsum
  have hb : ∀ j, base ≤ j → 0 < β j := hβ.1
  have hratio : ∀ j, base ≤ j → PParabolic.Capacity.Necessity.regularizationAlpha p.val*β j ≤ β (j+1) ∧
      β (j+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*β j := hβ.2.1
  have hs : Summable (fun j : {j : ℤ // base ≤ j} => β j.val) := hβ.2.2.1
  have hbp : ∀ k, 0 < bseq k := fun k => (hbseq k).1
  obtain ⟨f,z,d,hfm,hW,he,hfglobal,hPglobal,hfeq,hMassNat⟩ :=
    PParabolic.Boundary.Internal.Necessity.singular_finite_forcing_mass_with_identity hn p hp N R b c a C0 hbc bseq hbp hwin ψ hψ hψbound q u g P hsol hu hubound hrep hsource hbudget
  have hGeo (j : ℤ) (hj : base ≤ j) :=
    PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_window_geometry N p R b c bseq hbp hwin j hj
  let w (j : ℤ) : ℝ := PParabolic.Boundary.Necessity.iterationTime (j-1)+2*PParabolic.Capacity.Necessity.dyadicTime j
  let Pj (j : ℤ) (hj : base ≤ j) : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath (hGeo j hj).2.2.2.2.2 (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath P (hGeo j hj).2.2.1.le (hGeo j hj).2.2.2.1.le)
  have hlocal : ∀ (j : ℤ) (hj : base ≤ j),
      ∃ (z' : PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall (r j)))
        (d' : PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p
          (PParabolic.Analysis.isOpen_euclideanBall (r j)) (PParabolic.Analysis.isBounded_euclideanBall (r j))),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall (r j)) (PParabolic.Analysis.isBounded_euclideanBall (r j)) hp (Pj j hj) z' d' ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall (r j)) (PParabolic.Analysis.isBounded_euclideanBall (r j)) hp
        (fun y => f (y.1,y.2.val)) z' d' ∧
      ((Pj j hj) (PParabolic.FunctionSpaces.Evolution.initialTime (hGeo j hj).2.1) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (r j))]
        (fun x => u (x,PParabolic.Boundary.Necessity.iterationTime (j-1))) ∧
      ((Pj j hj) (PParabolic.FunctionSpaces.Evolution.terminalTime (hGeo j hj).2.1) : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (r j))]
        (fun x => u (x,PParabolic.Boundary.Necessity.iterationTime j)) ∧
      ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j), ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (r j)),
        0 ≤ (Pj j hj).interior t x ∧ (Pj j hj).interior t x ≤ a := by
    intro j hj
    have hgeo := hGeo j hj
    have hcont : ContinuousOn u (closure (PParabolic.euclideanBall (n := n) (r j)) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j)) := by
      apply hu.mono
      intro y hy
      have hy' := hgeo.2.2.2.2.1 hy
      exact ⟨hy'.1,hy'.2.1⟩
    have hbound : ∀ y ∈ PParabolic.euclideanBall (n := n) (r j) ×ˢ Ioo (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j),
        0 ≤ u y ∧ u y ≤ a := by
      intro y hy
      have hy' := hgeo.2.2.2.2.1 ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
      exact hubound y ⟨hy'.1,hy'.2.1⟩
    have hrep' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => u (x,t.val) :=
      hrep.mono (fun _ h => h.symm)
    have hw := PParabolic.Boundary.Internal.Necessity.singular_tail_actual_forced_window hn p hp R b c (r j) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) a
      hgeo.2.2.2.2.2 hgeo.2.2.1.le hgeo.2.1 hgeo.2.2.2.1.le u f P z d hW he hrep' hcont hbound
    have hid := PParabolic.Boundary.Internal.Necessity.iteration_time_identities j
    have ht : w j = PParabolic.Boundary.Necessity.iterationTime j := by dsimp [w]; rw [hid.1,hid.2.1]; ring
    simpa only [Pj,ht] using hw
  choose z' d' hW' he' hinit hterm hPbound using hlocal
  have hfacts : ∀ (j : ℤ) (hj : base ≤ j),
      AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) => f (y.1,y.2.val))
        (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j)) ∧
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j), 0 ≤ f (y.1,y.2.val)) ∧
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j), |f (y.1,y.2.val)| ≤ ((q+1:ℕ):ℝ)*a) := by
    intro j hj
    have hgeo := hGeo j hj
    apply PParabolic.Boundary.Internal.Necessity.singular_tail_window_forcing_facts (PParabolic.euclideanBall R) (PParabolic.euclideanBall (r j))
      (PParabolic.Analysis.isOpen_euclideanBall (r j)).measurableSet b c _ _ _ ?_ f hfm hfglobal
    intro y hy
    have h := hgeo.2.2.2.2.1 ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
    exact h
  have hMass : ∀ (j : ℤ) (_hj : base ≤ j),
      (∫ y, f (y.1,y.2.val) ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j)) ≤
        C0*β j*(r j)^(n:ℝ) := by
    intro j hj
    let k := (j-base).toNat
    have hk : base+(k:ℤ) = j := by dsimp [k]; omega
    have hh := hMassNat k
    rw [hk] at hh
    simpa only [r,β,k,Real.rpow_natCast] using hh
  have hzeroU : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (r base)),
      u (x,PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) = 0 := by
    have hj : base ≤ base := le_rfl
    have hg := hGeo base hj
    have hindex : base-1 = (N:ℤ)-2 := by dsimp [base]; omega
    have hcont : ContinuousOn u (closure (PParabolic.euclideanBall (n := n) (r base)) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (base-1)) (w base)) := by
      apply hu.mono
      intro y hy
      have hh := hg.2.2.2.2.1 hy
      exact ⟨hh.1,hh.2.1⟩
    have hrep' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
        (P.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] fun x => u (x,t.val) :=
      hrep.mono (fun _ h => h.symm)
    have hz : P ⟨PParabolic.Boundary.Necessity.iterationTime (base-1),⟨hg.2.2.1.le,hg.2.1.le.trans hg.2.2.2.1.le⟩⟩ = 0 := by
      simpa only [hindex] using hzero
    have hh := PParabolic.Boundary.Internal.Necessity.continuous_source_zero_initial_restricted
      (PParabolic.Analysis.isOpen_euclideanBall (r base)).measurableSet
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) (r base)).isCompact_closure hg.2.2.2.2.2
      hg.2.2.1.le hg.2.1 hg.2.2.2.1.le u hcont P hrep' hz
    simpa only [hindex] using hh
  have hres := PParabolic.Boundary.Internal.Necessity.iteration_nested_balls_source n N p C0 hn hpc hp2 β hb hratio u f a (((q+1:ℕ):ℝ)*a)
    Pj z' d' hW' he' hinit hterm hzeroU hPbound
    (fun j hj => (hfacts j hj).1) (fun j hj => (hfacts j hj).2.2)
    (fun j hj => (hfacts j hj).2.1) hMass hs
  obtain ⟨Cθ,hCθ,_hzero',_hmono,_hnonneg,_hexcess,_hlevel,_htime,_hlimit,hrest⟩ := hres
  obtain ⟨δ,hδ,hterminal'⟩ := hterminal
  have hvanish : ∃ δ : ℝ, 0 < δ ∧ ∀ (j : ℤ), base ≤ j →
      ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (n := n) (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j),
        -δ < y.2.val → f (y.1,y.2.val) = 0 := by
    refine ⟨δ,hδ,?_⟩
    intro j hj
    have hg := hGeo j hj
    have hAE : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j),
        -δ < y.2 → f y = 0 := by
      have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall (n := n) (r j)) (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j) =
          (volume.prod volume).restrict (PParabolic.euclideanBall (r j) ×ˢ Ioo (PParabolic.Boundary.Necessity.iterationTime (j-1)) (w j)) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
      rw [hμ]
      filter_upwards [ae_restrict_mem ((PParabolic.Analysis.isOpen_euclideanBall (n := n) (r j)).measurableSet.prod measurableSet_Ioo)] with y hy
      intro ht
      have hy' := hg.2.2.2.2.1 ⟨subset_closure hy.1,hy.2.1.le,hy.2.2.le⟩
      have hu0 := (hubound y ⟨hy'.1,hy'.2.1⟩).1
      rw [hfeq y hy', hterminal' y.1 y.2 ht]
      simp only [zero_sub, max_eq_right (neg_nonpos.mpr hu0), mul_zero]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (D := PParabolic.euclideanBall (r j)) (b := PParabolic.Boundary.Necessity.iterationTime (j-1)) (T := w j)).mpr hAE
  have hcont : ∃ D : Set (PParabolic.Space n × ℝ), IsOpen D ∧ (0,0) ∈ D ∧ ContinuousOn u D := by
    refine ⟨PParabolic.Analysis.Comparison.continuationCylinder R b, ?_, ?_, hu⟩
    · exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
    · refine ⟨?_, hbneg⟩
      change PParabolic.spatialLength (0 : PParabolic.Space n) < R
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec, WithLp.toLp_zero, norm_zero] using hR
  have hbound := ((hrest hvanish).2 hcont).2
  rw [hCθ] at hbound
  rw [hβ.2.2.2] at hbound
  exact hbound

private theorem singular_tail_ae_cylinder_le_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, v (x,t.val) ≤ w (x,t.val)) :
    ∀ᵐ z ∂volume.restrict (PParabolic.spaceTimeCylinder D b T), v z ≤ w z := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hvm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => v (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hv
  have hwm : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => w (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure,hμ]
    exact hw
  have hprod := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => v (y.1,y.2.val)) (fun y => w (y.1,y.2.val)) hvm hwm hs
  rw [← hμ]
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp hprod

/-- Continuous representatives of the same energy path coincide pointwise
on the open finite reference cylinder. -/
private theorem singular_tail_same_path_same_representative {n : ℕ} (R b T : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hu : ContinuousOn u (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T))
    (hv : ContinuousOn v (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T))
    (huP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => u (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] P.interior t)
    (hvP : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] P.interior t) :
    EqOn u v (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) := by
  let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b T
  have ho : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hum : AEStronglyMeasurable u (volume.restrict Q) := hu.aestronglyMeasurable ho.measurableSet
  have hvm : AEStronglyMeasurable v (volume.restrict Q) := hv.aestronglyMeasurable ho.measurableSet
  have hsections : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      u (x,t.val) = v (x,t.val) := by
    filter_upwards [huP,hvP] with t ht ht'
    exact ht.trans ht'.symm
  have hle := singular_tail_ae_cylinder_le_of_sections (PParabolic.euclideanBall R) b T u v hum hvm
    (hsections.mono fun _ h => h.mono fun _ h' => h'.le)
  have hge := singular_tail_ae_cylinder_le_of_sections (PParabolic.euclideanBall R) b T v u hvm hum
    (hsections.mono fun _ h => h.mono fun _ h' => h'.ge)
  have heq : u =ᵐ[volume.restrict Q] v := by
    filter_upwards [hle,hge] with z hz hz'
    exact le_antisymm hz hz'
  exact Measure.eqOn_open_of_ae_eq heq ho hu hv

private theorem singular_tail_uniform_integral_limit {α : Type*}
    [MeasurableSpace α] (μ : Measure α) (K : Set α) (hK : MeasurableSet K)
    (hμ : μ K < ∞) (f : ℕ → α → ℝ) (g : α → ℝ)
    (hfi : ∀ j, Integrable (f j) (μ.restrict K))
    (hgi : Integrable g (μ.restrict K))
    (hconv : TendstoUniformlyOn f g atTop K) :
    Tendsto (fun j => ∫ x, f j x ∂μ.restrict K) atTop
      (𝓝 (∫ x, g x ∂μ.restrict K)) := by
  let ν := μ.restrict K
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hμ.ne
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := ε / (ν.real univ + 1)
  have hν : 0 ≤ ν.real univ := measureReal_nonneg
  have hδ : 0 < δ := div_pos hε (by linarith)
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv) δ hδ] with j hj
  have hpoint : ∀ᵐ x ∂ν, ‖f j x-g x‖ ≤ δ := by
    filter_upwards [ae_restrict_mem hK] with x hx
    have h := hj x hx
    rw [Real.dist_eq] at h
    rw [Real.norm_eq_abs,abs_sub_comm]
    exact le_of_lt h
  have hi := norm_integral_le_of_norm_le_const (μ := ν) hpoint
  rw [integral_sub (hfi j) hgi] at hi
  rw [Real.dist_eq]
  calc
    |(∫ x, f j x ∂ν) - (∫ x, g x ∂ν)| =
        ‖(∫ x, f j x ∂ν) - (∫ x, g x ∂ν)‖ := by rw [Real.norm_eq_abs]
    _ ≤ δ * ν.real univ := hi
    _ < ε := by
      dsimp [δ]
      have hden : 0 < ν.real univ + 1 := by linarith
      have hrat : ν.real univ / (ν.real univ + 1) < 1 :=
        (div_lt_one hden).2 (by linarith)
      have he : (ε / (ν.real univ + 1)) * ν.real univ =
          ε * (ν.real univ / (ν.real univ + 1)) := by ring
      rw [he]
      nlinarith

/-- Uniform convergence passes a uniform integral excess bound to the limit. -/
private theorem singular_tail_uniform_excess_limit {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (K : Set α) (hK : MeasurableSet K) (hμ : μ K < ∞)
    (u : ℕ → α → ℝ) (U : α → ℝ) (c M : ℝ)
    (hconv : TendstoUniformlyOn u U atTop K)
    (hfi : ∀ j, Integrable (fun x => max (u j x-c) 0) (μ.restrict K))
    (hgi : Integrable (fun x => max (U x-c) 0) (μ.restrict K))
    (hbound : ∀ j, (∫ x in K, max (u j x-c) 0 ∂μ) ≤ M) :
    (∫ x in K, max (U x-c) 0 ∂μ) ≤ M := by
  have hcut : TendstoUniformlyOn (fun j x => max (u j x-c) 0)
      (fun x => max (U x-c) 0) atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hconv) ε hε] with j hj
    intro x hx
    have h := hj x hx
    rw [Real.dist_eq] at h ⊢
    have hmax := abs_max_sub_max_le_abs (U x-c) (u j x-c) 0
    rw [sub_sub_sub_cancel_right] at hmax
    exact hmax.trans_lt h
  have hlim := singular_tail_uniform_integral_limit μ K hK hμ
    (fun j x => max (u j x-c) 0) (fun x => max (U x-c) 0) hfi hgi hcut
  exact le_of_tendsto hlim (Eventually.of_forall hbound)
/-- The local uniform limit of the actual finite-maximum penalty paths passes
an excess bound to the source bounded-balayage potential. -/
private theorem singular_tail_actual_potential_excess_limit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (N m : ℕ) (hm : N ≤ m) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψfamily : ∀ i, N ≤ i → ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧
      HasCompactSupport (ψi i) ∧ tsupport (ψi i) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ a) :
    let I := Finset.Icc N m
    let hI : I.Nonempty := ⟨N, Finset.mem_Icc.mpr ⟨le_rfl,hm⟩⟩
    let ψ := I.sup' hI ψi
    let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b c
    ∃ hpE : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
    ∃ u : ℕ → PParabolic.Space n × ℝ → ℝ,
      (∀ j T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths j T hT)) ∧
      (∀ j T (hT : b < T) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T),
        PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
          hpE hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) w → w = paths j T hT) ∧
      (∀ j, ContinuousOn (u j) Q) ∧
      (∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
        (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (paths j c hbc).interior t) ∧
      ∀ ρ τ : ℝ, closure (PParabolic.euclideanBall (n := n) ρ) ×ˢ {τ} ⊆ Q →
        ∀ level M : ℝ, (∀ j, (∫ x in PParabolic.euclideanBall ρ, max (u j (x,τ)-level) 0) ≤ M) →
          (∫ x in PParabolic.euclideanBall ρ,
            max ((PParabolic.boundedBalayage p Q ψ a (x,τ)).toReal-level) 0) ≤ M := by
  classical
  obtain ⟨hpE, paths, u, hsol, huniq, hsections, _hubounds, _hforcing, hconv,
    U, hUcont, _hUbound, _hbottom, _hlateral, _hweak, _hsuper, _hmajorants,
    _hidentity, hUreal⟩ := PParabolic.Boundary.Internal.Necessity.singular_tail_potentials_convergence_use_source hn p hpc hp2
      R b c a hR hbc ha N m hm ψi hψfamily
  refine ⟨hpE,paths,u,hsol,huniq,?_,fun j => (hsections j c hbc).2,?_⟩
  · intro j
    apply (hsections j c hbc).1.mono
    intro z hz
    exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  intro ρ τ hKQ level M hbound
  let A : Set (PParabolic.Space n) := PParabolic.euclideanBall ρ
  let K : Set (PParabolic.Space n × ℝ) := closure A ×ˢ {τ}
  let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b c
  have hK : IsCompact K := (PParabolic.Analysis.isBounded_euclideanBall (n := n) ρ).isCompact_closure.prod isCompact_singleton
  have hKQ' : K ⊆ Q := hKQ
  have hAmeas : MeasurableSet A := (PParabolic.Analysis.isOpen_euclideanBall ρ).measurableSet
  have hAfin : volume A < ⊤ := (PParabolic.Analysis.isBounded_euclideanBall (n := n) ρ).measure_lt_top
  have hcontU : ContinuousOn (fun x : PParabolic.Space n => U (x,τ)) (closure A) := by
    apply hUcont.comp (continuous_id.prodMk continuous_const).continuousOn
    intro x hx
    have hxq := hKQ' (show (x,τ) ∈ K from ⟨hx, by simp⟩)
    exact ⟨subset_closure hxq.1, hxq.2.1.le, hxq.2.2.le⟩
  have hcont (j : ℕ) : ContinuousOn (fun x : PParabolic.Space n => u j (x,τ)) (closure A) := by
    apply (hsections j c hbc).1.comp (continuous_id.prodMk continuous_const).continuousOn
    intro x hx
    have hxq := hKQ' (show (x,τ) ∈ K from ⟨hx, by simp⟩)
    exact ⟨subset_closure hxq.1, hxq.2.1.le, hxq.2.2.le⟩
  have hcut : Continuous (fun y : ℝ => max (y-level) 0) :=
    (continuous_id.sub continuous_const).max continuous_const
  have hfi (j : ℕ) : Integrable (fun x => max (u j (x,τ)-level) 0) (volume.restrict A) :=
    (hcut.comp_continuousOn (hcont j)).integrableOn_compact
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) ρ).isCompact_closure |>.mono_set subset_closure
  have hgi : Integrable (fun x => max (U (x,τ)-level) 0) (volume.restrict A) :=
    (hcut.comp_continuousOn hcontU).integrableOn_compact
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) ρ).isCompact_closure |>.mono_set subset_closure
  have hconvu : TendstoUniformlyOn (fun j x => u j (x,τ)) (fun x => U (x,τ)) atTop A := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hconv K hK hKQ')) ε hε] with j hj
    intro x hx
    have hxK : (x,τ) ∈ K := ⟨subset_closure hx, by simp⟩
    have hxQ : (x,τ) ∈ Q := hKQ' hxK
    have he := hUreal (x,τ) hxQ
    simpa only [he] using hj (x,τ) hxK
  have hlimit := singular_tail_uniform_excess_limit volume A hAmeas hAfin
    (fun j x => u j (x,τ)) (fun x => U (x,τ)) level M hconvu hfi hgi hbound
  have heq : (∫ x in A, max (U (x,τ)-level) 0) =
      ∫ x in A, max ((PParabolic.boundedBalayage p Q ((Finset.Icc N m).sup' ⟨N, Finset.mem_Icc.mpr ⟨le_rfl,hm⟩⟩ ψi) a (x,τ)).toReal-level) 0 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hAmeas] with x hx
    have hxQ : (x,τ) ∈ Q := hKQ' ⟨subset_closure hx, by simp⟩
    rw [hUreal (x,τ) hxQ]
  rw [← heq]
  exact hlimit
/-- The limit passage applies to any continuous representatives of the actual
finite-maximum penalized paths, including those supplied by the budget. -/
private theorem singular_tail_actual_potential_excess_limit_of_paths {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (N m : ℕ) (hm : N ≤ m) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψfamily : ∀ i, N ≤ i → ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧
      HasCompactSupport (ψi i) ∧ tsupport (ψi i) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ a)
    (hpE : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c) (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hsol : ∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hpE hbc 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1)
        ((Finset.Icc N m).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,hm⟩⟩ ψi)) (P j))
    (hv : ∀ j, ContinuousOn (v j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c))
    (hrep : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P j).interior t)
    (ρ τ : ℝ) (hKQ : closure (PParabolic.euclideanBall (n := n) ρ) ×ˢ {τ} ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) (level M : ℝ) :
    (∀ j, (∫ x in PParabolic.euclideanBall ρ, max (v j (x,τ)-level) 0) ≤ M) →
    (∫ x in PParabolic.euclideanBall ρ,
      max ((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
        ((Finset.Icc N m).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,hm⟩⟩ ψi) a (x,τ)).toReal-level) 0) ≤ M := by
  obtain ⟨_hp, paths, u, _hsol, huniq, hu, huP, hlimit⟩ :=
    singular_tail_actual_potential_excess_limit hn p hpc hp2 R b c a hR hbc ha N m hm ψi hψfamily
  intro hbound
  apply hlimit ρ τ hKQ level M
  intro j
  have hpath : P j = paths j c hbc := huniq j c hbc (P j) (hsol j)
  have hrep' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (paths j c hbc).interior t := by
    simpa only [hpath] using hrep j
  have hEq := singular_tail_same_path_same_representative R b c (v j) (u j)
    (paths j c hbc) (hv j) (hu j) hrep' (huP j)
  have heq : (∫ x in PParabolic.euclideanBall ρ, max (u j (x,τ)-level) 0) =
      ∫ x in PParabolic.euclideanBall ρ, max (v j (x,τ)-level) 0 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall (n := n) ρ).measurableSet] with x hx
    have hxQ := hKQ (show (x,τ) ∈ closure (PParabolic.euclideanBall (n := n) ρ) ×ˢ {τ} from
      ⟨subset_closure hx, by simp⟩)
    rw [hEq hxQ]
  exact heq ▸ hbound j


/-- Pass the common actual-penalty iteration estimate to the source's exact
finite-maximum bounded potential. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_actual_potential_iteration {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (N : ℕ) (R b c a C0 : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (hb0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) (h0c : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ c)
    (bseq : ℕ → ℝ)
    (hbseq : ∀ k, 0 < bseq k ∧ PParabolic.Capacity.Necessity.regularizationAlpha p.val*bseq k ≤ bseq (k+1) ∧
      bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*bseq k)
    (hsum : Summable bseq)
    (hwin : ∀ k, closure (PParabolic.euclideanBall (n := n)
      (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))) ×ˢ
      Icc (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k-1)) (PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k)) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hslice : ∀ k, closure (PParabolic.euclideanBall (n := n)
      (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) ((N:ℤ)-1+(k+1)))) ×ˢ
      {PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-1+k)} ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (m : ℕ) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ HasCompactSupport (ψi i) ∧
      tsupport (ψi i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧
      ∀ y, 0 ≤ ψi i y ∧ ψi i y ≤ a)
    (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c) (u g : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hsol : ∀ q, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hbc 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (q+1)
        ((Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ ψi)) (P q))
    (hu : ∀ q, ContinuousOn (u q) (PParabolic.Analysis.Comparison.continuationCylinder R b))
    (hubound : ∀ q y, y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u q y ∧ u q y ≤ a)
    (hrep : ∀ q, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      (fun x => u q (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P q).interior t)
    (hzero : ∀ q, P q ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨hb0,h0c⟩⟩ = 0)
    (hsource : ∀ q k, ∀ y ∈ PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)),
      g q y = ((q+1:ℕ):ℝ)*max (((Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ ψi) y-u q y) 0)
    (hbudget : ∀ q k, (∫ y in PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N:ℤ)-1+k)),
      g q y ∂(volume.prod volume)) ≤ C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) ((N:ℤ)-1+k))^n) :
    let base : ℤ := (N:ℤ)-1
    let β : ℤ → ℝ := fun j => bseq (j-base).toNat
    let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
    let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
    let hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
    let hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
    let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
    let levels := PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 (Classical.choose hstep) β r
    ∀ k : ℕ, let j : ℤ := base+k
      (∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
        max ((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
          ((Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ ψi) a
          (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal-levels ⟨j,by omega⟩) 0) ≤ C0*bseq k*(r j)^n := by
  classical
  let I := Finset.Icc 0 m
  have hI : I.Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
  let ψmax : PParabolic.Space n × ℝ → ℝ := I.sup' hI ψi
  have hcont : Continuous ψmax := by
    refine Finset.sup'_induction hI ψi (p := fun f : PParabolic.Space n × ℝ → ℝ => Continuous f) ?_ ?_
    · intro f hf g hg; exact hf.max hg
    · intro i _; exact (hψ i).1.continuous
  have hbound : ∀ y, 0 ≤ ψmax y ∧ ψmax y ≤ a := by
    refine Finset.sup'_induction hI ψi (p := fun f : PParabolic.Space n × ℝ → ℝ => ∀ y, 0 ≤ f y ∧ f y ≤ a) ?_ ?_
    · intro f hf g hg y
      exact ⟨le_max_of_le_left (hf y).1, max_le (hf y).2 (hg y).2⟩
    · intro i _; exact (hψ i).2.2.2
  let base : ℤ := (N:ℤ)-1
  let β : ℤ → ℝ := fun j => bseq (j-base).toNat
  let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
  let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
  let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
  let levels := PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 (Classical.choose hstep) β r
  dsimp only
  intro k
  let j : ℤ := base+k
  have hj : base ≤ j := by dsimp [j]; omega
  have hβj : β j = bseq k := by dsimp [β,j]; congr 1; omega
  have hβnext : β (j+1) = bseq (k+1) := by dsimp [β,j]; congr 1; omega
  have hslice' : closure (PParabolic.euclideanBall (n := n) (r (j+1))) ×ˢ {PParabolic.Boundary.Necessity.iterationTime j} ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    change closure (PParabolic.euclideanBall (n := n) (PParabolic.Capacity.Necessity.intrinsicRadius p.val (β (j+1)) (j+1))) ×ˢ
      {PParabolic.Boundary.Necessity.iterationTime j} ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
    rw [hβnext]
    have hjnext : j+1 = base+((k+1:ℕ):ℤ) := by dsimp [j]; ring
    rw [hjnext]
    simpa only [j,base,Nat.cast_add,Nat.cast_one] using hslice k
  have hfamily : ∀ i, 0 ≤ i → ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧ HasCompactSupport (ψi i) ∧
      tsupport (ψi i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧
      ∀ y, 0 ≤ ψi i y ∧ ψi i y ≤ a := fun i _ => hψ i
  apply Wiener.Necessity.singular_tail_actual_potential_excess_limit_of_paths hn p hpc hp2 R b c a hR hbc ha
    0 m (Nat.zero_le m) ψi hfamily hp P u hsol
    (fun q => (hu q).mono (fun _ hy => ⟨hy.1,hy.2.1⟩)) hrep
    (r (j+1)) (PParabolic.Boundary.Necessity.iterationTime j) hslice' (levels ⟨j,by omega⟩) (C0*bseq k*(r j)^n)
  intro q
  have hiter := PParabolic.Boundary.Internal.Necessity.singular_tail_actual_penalty_iteration hn p hpc hp2 hp N R b c a C0 hbc hb0 h0c
    bseq hbseq hsum hwin ψmax hcont hbound q (u q) (g q) (P q) (hsol q) (hu q)
    (hubound q) (hrep q) (hzero q) (hsource q) (hbudget q)
  have hh := hiter j hj
  change (∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
    max (u q (x,PParabolic.Boundary.Necessity.iterationTime j)-levels ⟨j,by omega⟩) 0) ≤ C0*β j*(r j)^(n:ℝ) at hh
  rw [hβj,Real.rpow_natCast] at hh
  exact hh

/-- The source recurrence fixes one common nondecreasing level sequence,
independently of the finite maximum and penalty index. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_common_levels (n N : ℕ) (p : PParabolic.Exponent) (C0 : ℝ)
    (hn : 2 ≤ n) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2)
    (hC0 : 0 < C0) (b : ℤ → ℝ)
    (hb : ∀ j, (N:ℤ)-1 ≤ j → 0 < b j)
    (hsum : Summable (fun j : {j : ℤ // (N:ℤ)-1 ≤ j} => b j.val)) :
    let theta : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
    let htheta0 : 0 < theta := Real.rpow_pos_of_pos (by norm_num) _
    let htheta1 : theta < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
    let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
      n hn p hpc hp2 theta htheta0 htheta1
    ∃ Ctheta : ℝ, Ctheta = Classical.choose hstep ∧ 0 < Ctheta ∧
      let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j
      let c : {j : ℤ // (N:ℤ)-2 ≤ j} → ℝ := PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
      let C : ℝ := Ctheta * (C0 ^ (p.val / (p.val+(n:ℝ)*(p.val-2))) + (2:ℝ)^(1/(2-p.val)))
      c ⟨(N:ℤ)-2, by omega⟩ = 0 ∧ Monotone c ∧ (∀ j, 0 ≤ c j) ∧
      (∀ (j : ℤ) (hj : (N:ℤ)-1 ≤ j),
        c ⟨j,by omega⟩ ≤ C * ∑' k : {k : ℤ // (N:ℤ)-1 ≤ k}, b k.val) ∧
      ∀ ε a : ℝ, C * (∑' k : {k : ℤ // (N:ℤ)-1 ≤ k}, b k.val) < ε*a/2 →
        ∀ (j : ℤ) (hj : (N:ℤ)-1 ≤ j), c ⟨j,by omega⟩ < ε*a/2 := by
  classical
  obtain ⟨Ctheta,hCeq,hCpos,_hM0,_hMj,hzero,hmono,_hdiff,_hrec⟩ :=
    PParabolic.Boundary.Internal.Necessity.iteration_recurrence_from_excess_constant n N p C0 hn hpc hp2 hC0 b hb
  let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (b j) j
  have hr : ∀ j, (N:ℤ)-1 ≤ j → 0 < r j := fun j hj => PParabolic.Capacity.Necessity.intrinsicRadius_pos p.val (b j) j (hb j hj)
  have hintr : ∀ j, (N:ℤ)-1 ≤ j → r j ^ p.val = b j ^ (p.val-2)*PParabolic.Capacity.Necessity.dyadicTime j :=
    fun j hj => PParabolic.Capacity.Internal.Necessity.intrinsicRadius_power p.val (b j) j p.pos (hb j hj)
  obtain ⟨_hc0,_hmon,_hnonneg,_hstep,hfinite⟩ :=
    PParabolic.Boundary.Internal.Necessity.infinite_intrinsic_recurrence_original n N p.val C0 Ctheta b r hn hpc hp2 hC0 hCpos hb hr hintr
  let c : {j : ℤ // (N:ℤ)-2 ≤ j} → ℝ := PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Ctheta b r
  let C : ℝ := Ctheta * (C0 ^ (p.val / (p.val+(n:ℝ)*(p.val-2))) + (2:ℝ)^(1/(2-p.val)))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htail (j : ℤ) : (∑ k ∈ Finset.Icc ((N:ℤ)-1) j, b k) ≤
      ∑' k : {k : ℤ // (N:ℤ)-1 ≤ k}, b k.val := by
    let S := (Finset.Icc ((N:ℤ)-1) j).subtype (fun k => (N:ℤ)-1 ≤ k)
    have heq : (∑ k ∈ S, b k.val) = ∑ k ∈ Finset.Icc ((N:ℤ)-1) j, b k :=
      Finset.sum_subtype_of_mem b (fun k hk => (Finset.mem_Icc.mp hk).1)
    rw [← heq]
    exact hsum.sum_le_tsum S (fun k _ => (hb k.val k.property).le)
  have hlevel (j : ℤ) (hj : (N:ℤ)-1 ≤ j) :
      c ⟨j,by omega⟩ ≤ C * ∑' k : {k : ℤ // (N:ℤ)-1 ≤ k}, b k.val :=
    (hfinite j hj j hj le_rfl).trans (mul_le_mul_of_nonneg_left (htail j) hC)
  refine ⟨Ctheta,hCeq,hCpos,hzero,hmono,?_,hlevel,?_⟩
  · intro j
    have hh := hmono (show (⟨(N:ℤ)-2,by omega⟩ : {j : ℤ // (N:ℤ)-2 ≤ j}) ≤ j from j.property)
    rw [hzero] at hh
    exact hh
  · intro ε a hsmall j hj
    exact (hlevel j hj).trans_lt hsmall

/-- Uniform spatial and lower-time margins for the whole closed past domain. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_closed_past_bounds {n : ℕ} {p : PParabolic.Exponent}
    (T : PParabolic.IntrinsicData n p) :
    ∃ (R0 b0 : ℝ), 0 < R0 ∧ b0 < 0 ∧
      ∀ z ∈ closure T.theta, z.2 ≤ 0 → PParabolic.spatialLength z.1 < R0 ∧ b0 < z.2 := by
  obtain ⟨B,hB⟩ := T.isBounded.closure.exists_norm_le
  let R0 : ℝ := (‖PParabolic.HilbertVec.ofVecL n‖+1)*|B| + 1
  let b0 : ℝ := -|B|-1
  have hR : 0 < R0 := by dsimp [R0]; positivity
  have hb : b0 < 0 := by dsimp [b0]; have := abs_nonneg B; linarith
  refine ⟨R0,b0,hR,hb,?_⟩
  intro z hz _ht
  have hzB := hB z hz
  have hx : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have ht : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hl : PParabolic.spatialLength z.1 ≤ (‖PParabolic.HilbertVec.ofVecL n‖+1) * ‖z.1‖ := by
    rw [PParabolic.Analysis.spatialLength_eq_norm, ← PParabolic.HilbertVec.ofVecL_apply]
    exact ((PParabolic.HilbertVec.ofVecL n).le_opNorm z.1).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [Real.norm_eq_abs] at ht
  have hnorm : ‖z.1‖ ≤ |B| := hx.trans (hzB.trans (le_abs_self B))
  have hmul := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ ‖PParabolic.HilbertVec.ofVecL n‖+1)
  have hza := neg_abs_le z.2
  constructor
  · dsimp [R0]; linarith
  · dsimp [b0]; have := le_abs_self B; linarith
private theorem singular_tail_actual_local_budget_full_reference {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (Cstar : ℝ) (hCstar : 0 < Cstar)
    (T : PParabolic.IntrinsicData n p) (hthreshold : T.threshold = Cstar) (a : ℝ) (ha : 0 < a) :
    let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
    let C0 := Classical.choose (PParabolic.Boundary.Internal.Necessity.singular_local_budget_paragraph hn p hpc hp2 Cstar hCstar)
    0 < C0 ∧ ∀ (N : ℕ) (K : ℝ), 0 < K →
    ∀ (d : ℕ → ℝ), (∀ i, 0 ≤ d i) → Summable d → (∃ i, 0 < d i) →
    ∀ (Rψ : ℝ), 0 < Rψ →
    ∀ (O L : ℕ → Set (PParabolic.Space n × ℝ)) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧ tsupport (ψ i) ⊆ O i ∪ L i ∧
      tsupport (ψ i) ⊆ PParabolic.euclideanBall Rψ ×ˢ (univ : Set ℝ)) →
    (∀ i, let base : ℤ := (N:ℤ)-1
      let q := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i
      ∃ (hq : 0 < q) (hO : IsCompact (O i))
        (hOQ : O i ⊆ PParabolic.Capacity.cylinder (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) q hq)),
      let ρ := PParabolic.intrinsicRadius p (N+i) q hq
      PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i = ρ ∧
      O i ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)
        (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) ∧
      L i ⊆ {z | 3*ρ/4 < PParabolic.spatialLength z.1 ∧ z.2 ∈ Icc
        (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)} ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding
        { (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) q hq) with
          compactSet := O i, isCompact := hO, subset := hOQ }).toReal ≤
        2*T.threshold*q*ρ^n) →
    ∃ R b c : ℝ, 0 < R ∧ Rψ < R ∧ b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < c ∧ 0 < c ∧
      (∀ z ∈ closure T.theta, z.2 ≤ 0 → z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ i, tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
        {z : PParabolic.Space n × ℝ | z.2 < 0}) ∧
      let base : ℤ := (N:ℤ)-1
      let r : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.intrinsicRadius p.val
        (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) (base+k)
      (∀ k, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (base+k-1)) (PParabolic.Boundary.Necessity.iterationTime (base+k)) ⊆
          PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (r (k+1))) ×ˢ {PParabolic.Boundary.Necessity.iterationTime (base+k)} ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      ∀ m : ℕ, let I := Finset.range (m+1)
        let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
        let ψmax := I.sup' hI ψ
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        ∃ u f : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
            hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (paths j S hS)) ∧
          (∀ j S (hS : b < S) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
              (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) hS 0
              (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) w → w = paths j S hS) ∧
          (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          (∀ j, ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u j z ∧ u j z ≤ a) ∧
          (∀ j S (hS : b < S), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (paths j S hS).interior t) ∧
          (∀ j S (hS : b < S) (ht0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2))
            (ht : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ S),
            paths j S hS ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2), ⟨ht0,ht⟩⟩ = 0) ∧
          (∀ j k, ∀ z ∈ PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            f j z = ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0) ∧
          ∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k))
            (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)), f j z ∂(volume.prod volume)) ≤
            C0 * PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k * r k ^ n := by
  classical
  let C0 := Classical.choose (PParabolic.Boundary.Internal.Necessity.singular_local_budget_paragraph hn p hpc hp2 Cstar hCstar)
  obtain ⟨hC0,hbudget⟩ := Classical.choose_spec (PParabolic.Boundary.Internal.Necessity.singular_local_budget_paragraph hn p hpc hp2 Cstar hCstar)
  refine ⟨hC0,?_⟩
  intro N K hK d hd hs hne Rψ hRψ O L ψ hψ hgeo
  let base : ℤ := (N:ℤ)-1
  let q : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i
  choose hq hO hOQ hrest using hgeo
  let ρ : ℕ → ℝ := fun i => PParabolic.intrinsicRadius p (N+i) (q i) (hq i)
  have hwide (i : ℕ) : PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i = ρ i := (hrest i).1
  have hOt (i : ℕ) : O i ⊆ PParabolic.euclideanBall (2*ρ i) ×ˢ
      Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) := (hrest i).2.1
  have hLt (i : ℕ) : L i ⊆ {z | 3*ρ i/4 < PParabolic.spatialLength z.1 ∧ z.2 ∈ Icc
      (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)} := (hrest i).2.2.1
  have hp : 0 < p.val := by linarith [p.one_lt]
  have hOspace : ∀ i z, z ∈ O i → PParabolic.spatialLength z.1 < 2*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i := by
    intro i z hz
    rw [hwide i]
    exact (hOt i hz).1
  obtain ⟨Rold,hRold,hRψold,hspaceOld,hDspaceOld⟩ := PParabolic.Boundary.Internal.Necessity.singular_tail_common_spatial_reference
    base p.val K hp hp2 hK d hd hs hne Rψ hRψ O L hOspace
  obtain ⟨Rθ,bθ,hRθ,hbθ,hθ⟩ := PParabolic.Boundary.Internal.Necessity.singular_tail_closed_past_bounds T
  let R : ℝ := max Rold Rθ + 1
  have hRoldR : Rold < R := by dsimp [R]; linarith [le_max_left Rold Rθ]
  have hRθR : Rθ < R := by dsimp [R]; linarith [le_max_right Rold Rθ]
  have hR : 0 < R := hRold.trans hRoldR
  have hRψR : Rψ < R := hRψold.trans hRoldR
  have hspace : ∀ i, O i ∪ (L i ∩ (closure (PParabolic.euclideanBall Rψ) ×ˢ univ)) ⊆
      PParabolic.euclideanBall R ×ˢ (univ : Set ℝ) := by
    intro i z hz
    have hh := hspaceOld i hz
    exact ⟨(show PParabolic.spatialLength z.1 < Rold from hh.1).trans hRoldR,hh.2⟩
  have hDspace : ∀ i, closure (PParabolic.euclideanBall (n := n) (64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i)) ⊆ PParabolic.euclideanBall R := by
    intro i x hx
    exact (show PParabolic.spatialLength x < Rold from hDspaceOld i hx).trans hRoldR
  let b0 : ℝ := PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)-1
  let b : ℝ := min b0 bθ - 1
  let c : ℝ := PParabolic.Capacity.Necessity.dyadicTime (N:ℤ)+1
  have hb0 : b < b0 := by dsimp [b]; linarith [min_le_left b0 bθ]
  have hbθ' : b < bθ := by dsimp [b]; linarith [min_le_right b0 bθ]
  have ht := PParabolic.Boundary.Internal.Necessity.singular_tail_common_time_reference N
  have hb : b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) := hb0.trans ht.1
  have hbc : b < c := hb0.trans ht.2.1
  have hc : 0 < c := ht.2.2.1
  have hΘ : ∀ z ∈ closure T.theta, z.2 ≤ 0 → z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    intro z hz hzt
    have hh := hθ z hz hzt
    exact ⟨hh.1.trans hRθR,hbθ'.trans hh.2,hzt.trans_lt hc⟩
  let L' : ℕ → Set (PParabolic.Space n × ℝ) := fun i => L i ∩ (closure (PParabolic.euclideanBall Rψ) ×ˢ univ)
  have hψcover : ∀ i, tsupport (ψ i) ⊆ O i ∪ L' i :=
    PParabolic.Boundary.Internal.Necessity.singular_tail_bounded_outer_support ψ O L Rψ (fun i => (hψ i).2.2.2.1)
      (fun i => (hψ i).2.2.2.2)
  have htimeO (i : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ O i) : z.2 ∈ Ioo b c := by
    have hztime := (hOt i hz).2
    have hh := ht.2.2.2.2.1 i z.2 ⟨hztime.1.le,hztime.2.le⟩
    exact ⟨hb0.trans hh.1,hh.2⟩
  have htimeL (i : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ L' i) : z.2 ∈ Ioo b c :=
    ⟨hb0.trans (ht.2.2.2.2.1 i z.2 (hLt i hz.1).2).1,
      (ht.2.2.2.2.1 i z.2 (hLt i hz.1).2).2⟩
  have href (i : ℕ) : O i ∪ L' i ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    intro z hz
    have hsp := hspace i hz
    rcases hz with hzO | hzL
    · exact ⟨hsp.1,htimeO i z hzO⟩
    · exact ⟨hsp.1,htimeL i z hzL⟩
  have hOt' (i : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ O i) :
      z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) := by
    have hztime := (hOt i hz).2
    have hidx : base+((i:ℤ)+1) = ((N+i:ℕ):ℤ) := by dsimp [base]; ring
    rw [hidx]
    exact ⟨hztime.1.le,hztime.2.le⟩
  have hLt' (i : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ L' i) :
      3*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i/4 < PParabolic.spatialLength z.1 ∧
      z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) (-3*PParabolic.Capacity.Necessity.dyadicTime (base+(i+1))/2) := by
    have hh := hLt i hz.1
    rw [hwide i]
    have hidx : base+((i:ℤ)+1) = ((N+i:ℕ):ℤ) := by dsimp [base]; ring
    rw [hidx]
    exact hh
  let D : ℕ → PParabolic.CapacityDatum n := fun i =>
    { (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) (q i) (hq i)) with
      compactSet := O i, isCompact := hO i, subset := hOQ i }
  have hdspace (i : ℕ) : closure (PParabolic.euclideanBall (n := n) (D i).radius) ⊆ PParabolic.euclideanBall R := by
    change closure (PParabolic.euclideanBall (n := n) (8*T.scale*ρ i)) ⊆ PParabolic.euclideanBall R
    rw [T.singular_scale hp2, ← hwide i]
    convert hDspace i using 1
    ring
  have htimeeq0 (j : ℕ) : PParabolic.intrinsicTime j = PParabolic.Capacity.Necessity.dyadicTime (j:ℤ) := by
    simp [PParabolic.intrinsicTime, PParabolic.Capacity.Necessity.dyadicTime]
  have htimeeq (i : ℕ) : PParabolic.intrinsicTime (N+i) = PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ) := htimeeq0 (N+i)
  have hdbottom (i : ℕ) : b < (D i).bottom := by
    change b < -5 * PParabolic.intrinsicTime (N+i)
    rw [htimeeq]
    exact hb0.trans (ht.2.2.2.1 i).1
  have hdtop (i : ℕ) : (D i).top < c+1 := by
    change PParabolic.intrinsicTime (N+i) < c+1
    rw [htimeeq]
    exact (ht.2.2.2.1 i).2
  have hdcap (i : ℕ) : (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inl ⟨hpc,hp2⟩) (D i)).toReal ≤
      2*T.threshold*(q i*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i ^ n) := by
    have hh := (hrest i).2.2.2
    change (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inl ⟨hpc,hp2⟩) (D i)).toReal ≤ 2*T.threshold*q i*ρ i^n at hh
    rw [hwide i]
    nlinarith [hh]
  let r : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.intrinsicRadius p.val
    (PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k) (base+k)
  have hwpos := PParabolic.Boundary.Internal.Necessity.singular_tail_wider_radii_uniform_bound base p.val K hp hp2 hK d hd hs hne
  have hQ (k : ℕ) : PParabolic.euclideanBall (n := n) (r k) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)) ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b := by
    intro z hz
    have hzbig : z.1 ∈ PParabolic.euclideanBall (64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d k) := by
      change PParabolic.spatialLength z.1 < 64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d k
      have hzsmall : PParabolic.spatialLength z.1 < r k := hz.1
      have hwp := (hwpos.2 k).1
      change 0 < 2*r k at hwp
      change PParabolic.spatialLength z.1 < 64*(2*r k)
      linarith
    have hspacez := hDspace k (subset_closure hzbig)
    have htz := ht.2.2.2.2.2 k z.2 hz.2
    exact ⟨hspacez, hb0.trans htz.1⟩
  refine ⟨R,b,c,hR,hRψR,hb,hbc,hc,hΘ,?_,?_⟩
  · intro i z hz
    have hzOL := hψcover i hz
    have hzQ := href i hzOL
    have hst : z.2 ∈ Icc (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) := by
      rcases hzOL with hzO | hzL
      · have hh := (hOt i hzO).2
        exact ⟨hh.1.le,hh.2.le⟩
      · exact (hLt i hzL.1).2
    have htimepos := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos ((N+i:ℕ):ℤ)
    refine ⟨hzQ, ?_⟩
    change z.2 < 0
    linarith [hst.2]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro k z hz
    have hwp := (hwpos.2 k).1
    have hball : PParabolic.euclideanBall (n := n) (r k) ⊆
        PParabolic.euclideanBall (64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d k) := by
      intro x hx
      change PParabolic.spatialLength x < 64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d k
      have hx' : PParabolic.spatialLength x < r k := hx
      change 0 < 2*r k at hwp
      change PParabolic.spatialLength x < 64*(2*r k)
      linarith
    have hx := hDspace k (closure_mono hball hz.1)
    have hm := PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_time_margin N k
    have hid := PParabolic.Boundary.Internal.Necessity.iteration_time_identities (base+k)
    change z.1 ∈ PParabolic.euclideanBall R ∧ z.2 ∈ Ioo b c
    refine ⟨hx,?_,?_⟩
    · have hlow : b0 < PParabolic.Boundary.Necessity.iterationTime (base+k-1) := by rw [hid.1]; exact hm.1
      exact (hb0.trans hlow).trans_le hz.2.1
    · have hhigh : PParabolic.Boundary.Necessity.iterationTime (base+k) < c := by rw [hid.2.1]; exact hm.2
      exact hz.2.2.trans_lt hhigh
  · intro k z hz
    have hwp := (hwpos.2 (k+1)).1
    have hball : PParabolic.euclideanBall (n := n) (r (k+1)) ⊆
        PParabolic.euclideanBall (64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d (k+1)) := by
      intro x hx
      change PParabolic.spatialLength x < 64*PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d (k+1)
      have hx' : PParabolic.spatialLength x < r (k+1) := hx
      change 0 < 2*r (k+1) at hwp
      change PParabolic.spatialLength x < 64*(2*r (k+1))
      linarith
    have hx := hDspace (k+1) (closure_mono hball hz.1)
    have htime := PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_time_margin N k
    have hspos := PParabolic.Capacity.Internal.Necessity.dyadicTime_pos (base+k)
    have hztime : z.2 = PParabolic.Boundary.Necessity.iterationTime (base+k) := by simpa using hz.2
    change z.1 ∈ PParabolic.euclideanBall R ∧ z.2 ∈ Ioo b c
    refine ⟨hx, ?_, ?_⟩
    · rw [hztime]
      change b < -2*PParabolic.Capacity.Necessity.dyadicTime (base+k)
      exact hb0.trans (lt_trans htime.1 (by linarith))
    · rw [hztime]
      change -2*PParabolic.Capacity.Necessity.dyadicTime (base+k) < c
      exact htime.2
  intro m
  let I := Finset.range (m+1)
  have hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
  have hψdata : ∀ i ∈ I, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ O i ∪ L' i ∧ ∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a := by
    intro i _
    exact ⟨(hψ i).1,(hψ i).2.1,hψcover i,(hψ i).2.2.1⟩
  have hres := hbudget base K hK d hd hs hne R b c a hR hbc ha I ψ O L' hψdata
    (fun i _ => href i) (fun i => (hO i).measurableSet) hOt'
    (fun i z hz => (hLt' i z hz).1) (fun i z hz => (hLt' i z hz).2) hQ D
    (fun _ _ => rfl) (fun _ _ => rfl) (fun i _ => hdspace i)
    (fun i _ => hdbottom i) (fun i _ => hdtop i) (fun i _ => by simpa only [hthreshold] using hdcap i)
  simp only [dif_pos hI] at hres
  obtain ⟨paths,u,f,hsol,huniq,hucont,hubounds,hrep,_hfQ,hsource,_hsupport,_hempty,
    _hsep,_htime,_hradius,_hcover,_hcapfilter,_hcapfull,_hid,_hpoint,hbudget'⟩ := hres
  have hband : ∀ i ∈ I, ∀ z ∈ tsupport (ψ i),
      z.2 ∈ Icc (-9 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2)
        (-3 * PParabolic.Capacity.Necessity.dyadicTime ((N+i : ℕ):ℤ) / 2) := by
    intro i _ z hz
    rcases hψcover i hz with hO | hL
    · exact ⟨(hOt i hO).2.1.le,(hOt i hO).2.2.le⟩
    · exact (hLt i hL.1).2
  obtain ⟨hpE,paths0,hsol0,_huniq0,hzero⟩ := PParabolic.Boundary.Internal.Necessity.singular_tail_penalty_initial_trace
    hn p hpc hp2 N R b c a hR hbc ha.le hb I hI ψ O L' hψdata (fun i _ => href i) hband
  have htrace : ∀ j S (hS : b < S) (ht0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2))
      (ht : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ S),
      paths j S hS ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2), ⟨ht0,ht⟩⟩ = 0 := by
    intro j S hS ht0 ht
    have heq := huniq j S hS (paths0 j S hS) (hsol0 j S hS)
    rw [← heq]
    exact hzero j S hS ht
  exact ⟨paths,u,f,hsol,huniq,hucont,hubounds,hrep,htrace,hsource,hbudget'⟩

private theorem intrinsic_omega_bounds_for_tail {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (T : PParabolic.IntrinsicData n p) (a : ℝ) (ha : 0 < a)
    (j : ℕ) :
    0 ≤ PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ∧
      PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hp T a ha j ≤ a := by
  classical
  let A := PParabolic.Capacity.Internal.Legacy.Sufficiency.intrinsicAdmissibleSet hn p hp T a ha j
  have hB : BddAbove (A ∪ {0}) := by
    refine ⟨a, ?_⟩
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hqa, _hbad⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le
  constructor
  · change 0 ≤ sSup (A ∪ {0})
    exact le_csSup hB (Or.inr (Set.mem_singleton 0))
  · change sSup (A ∪ {0}) ≤ a
    apply csSup_le (s := A ∪ {0}) (by exact ⟨0, Or.inr (Set.mem_singleton 0)⟩)
    rintro x (hx | hx)
    · rcases hx with ⟨_hj, _hq, hqa, _hbad⟩
      exact hqa
    · simpa only [Set.mem_singleton_iff.mp hx] using ha.le


/-- The actual fixed source tail has a uniform local budget for all its
finite maxima, while retaining the small-tail bound for the same index. -/
private theorem singular_tail_fixed_source_budget_full_reference {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (Cstar : ℝ) (hCstar : 0 < Cstar) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (T : PParabolic.IntrinsicData n p), T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ∀ ε C : ℝ, 0 < ε → 0 ≤ C →
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      1 ≤ N ∧ R0 < R ∧ b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < c ∧ 0 < c ∧
      (∀ z ∈ closure T.theta, z.2 ≤ 0 → z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
      let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
      let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let base : ℤ := (N:ℤ)-1
      let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
      let r : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)
      Summable bseq ∧ (∀ k, 0 < bseq k ∧
        PParabolic.Capacity.Necessity.regularizationAlpha p.val*bseq k ≤ bseq (k+1) ∧
        bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*bseq k) ∧
      C*(∑' k, bseq k) < ε*a/2 ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
          {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
        (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
          ∀ z ∈ V, ψ i z = a) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (base+k-1)) (PParabolic.Boundary.Necessity.iterationTime (base+k)) ⊆
          PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (r (k+1))) ×ˢ {PParabolic.Boundary.Necessity.iterationTime (base+k)} ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      ∀ m : ℕ, let I := Finset.range (m+1)
        let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
        let ψmax := I.sup' hI ψ
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        ∃ u f : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
            hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (paths j S hS)) ∧
          (∀ j S (hS : b < S) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
              (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) hS 0
              (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) w → w = paths j S hS) ∧
          (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          (∀ j, ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u j z ∧ u j z ≤ a) ∧
          (∀ j S (hS : b < S), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (paths j S hS).interior t) ∧
          (∀ j S (hS : b < S) (ht0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2))
            (ht : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ S),
            paths j S hS ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2), ⟨ht0,ht⟩⟩ = 0) ∧
          (∀ j k, ∀ z ∈ PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            f j z = ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0) ∧
          ∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k))
            (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)), f j z ∂(volume.prod volume)) ≤ C0*bseq k*r k^n := by
  classical
  let C0 := Classical.choose (PParabolic.Boundary.Internal.Necessity.singular_local_budget_paragraph hn p hpc hp2 Cstar hCstar)
  have hC0 : 0 < C0 := (Classical.choose_spec (PParabolic.Boundary.Internal.Necessity.singular_local_budget_paragraph hn p hpc hp2 Cstar hCstar)).1
  refine ⟨C0,hC0,?_⟩
  intro T hthreshold a R0 ha hR0 hω ε C hε hC
  have happly := (singular_tail_actual_local_budget_full_reference hn p hpc hp2 Cstar hCstar T hthreshold a ha).2
  obtain ⟨N,hN,_hsmall,hseq,Oraw,Lraw,Rψ,ψraw,hRψ,hgeo,hobs⟩ :=
    PParabolic.Boundary.Internal.Necessity.singular_tail_fixed_data_with_smallness hn p hpc hp2 T a ha hω ε C hε hC R0 hR0
  let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
  let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
  let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
  let base : ℤ := (N:ℤ)-1
  let O : ℕ → Set (PParabolic.Space n × ℝ) := fun i => Oraw (N+i)
  let L : ℕ → Set (PParabolic.Space n × ℝ) := fun i => Lraw (N+i)
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun i => ψraw (N+i)
  have hK : 0 < K := by dsimp [K, PParabolic.Capacity.Necessity.regularizationAlpha, PParabolic.Capacity.Necessity.regularizationGamma]; positivity
  have hdpos (i : ℕ) : 0 < d i := by
    dsimp [d]
    exact add_pos_of_nonneg_of_pos (intrinsic_omega_bounds_for_tail hn p hpStanding T a ha (i+N)).1
      (pow_pos (by norm_num : (0:ℝ)<1/2) (i+N))
  have hgeom : Summable (fun j : ℕ => (1/2:ℝ)^j) := summable_geometric_of_abs_lt_one (by norm_num)
  have hdsum : Summable d := (summable_nat_add_iff N).2 (hω.add hgeom)
  have hψ (i : ℕ) := hobs (N+i) (Nat.le_add_right N i)
  have hψdata : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧ tsupport (ψ i) ⊆ O i ∪ L i ∧
      tsupport (ψ i) ⊆ PParabolic.euclideanBall Rψ ×ˢ (univ : Set ℝ) := by
    intro i
    exact ⟨(hψ i).1,(hψ i).2.1,(hψ i).2.2.1,(hψ i).2.2.2.2.1,(hψ i).2.2.2.2.2⟩
  have hgeometry : ∀ i, let q := PParabolic.Capacity.Internal.Necessity.regularizedIntrinsicQ base p.val K d i
      ∃ (hq : 0 < q) (hO : IsCompact (O i))
        (hOQ : O i ⊆ PParabolic.Capacity.cylinder (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) q hq)),
      let ρ := PParabolic.intrinsicRadius p (N+i) q hq
      PParabolic.Capacity.Internal.Necessity.regularizedWiderRadius base p.val K d i = ρ ∧
      O i ⊆ PParabolic.euclideanBall (2*ρ) ×ˢ Ioo (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)
        (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) ∧
      L i ⊆ {z | 3*ρ/4 < PParabolic.spatialLength z.1 ∧ z.2 ∈ Icc
        (-9*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2) (-3*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)/2)} ∧
      (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p hpStanding
        { (PParabolic.Capacity.Sufficiency.intrinsicCapacityData T a ha (N+i) q hq) with
          compactSet := O i, isCompact := hO, subset := hOQ }).toReal ≤
        2*T.threshold*q*ρ^n := by
    intro i
    have hi := hgeo (N+i) (Nat.le_add_right N i)
    dsimp only at hi
    rw [show N+i-N=i by omega] at hi
    obtain ⟨_hωq,_hqa,hqi,hwide,hO,hOQ,_hLc,_hcore,_hOempty,hOt,_hout,_hLempty,hLt,_hfinite,hcap⟩ := hi
    refine ⟨hqi,hO,hOQ,hwide,hOt,hLt,?_⟩
    simpa only [PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity, PParabolic.Capacity.Sufficiency.intrinsicCapacityData, Nat.add_sub_cancel_left] using hcap
  obtain ⟨R,b,c,hR,hRψR,hb,hbc,hc,hΘ,hψQ,hbud⟩ :=
    happly N K hK d (fun i => (hdpos i).le) hdsum ⟨0,hdpos 0⟩ Rψ
      (lt_trans hR0 hRψ) O L ψ hψdata hgeometry
  refine ⟨N,R,b,c,ψ,hN,hRψ.trans hRψR,hb,hbc,hc,hΘ,?_,?_,?_,?_,hbud.1,hbud.2⟩
  · exact hseq.1
  · exact hseq.2.2.2
  · exact hseq.2.1
  · intro i
    exact ⟨(hψ i).1,(hψ i).2.1,hψQ i,(hψ i).2.2.1,(hψ i).2.2.2.1⟩

theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_fixed_budget_full_reference_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    :
    let Cstar := Classical.choose (Classical.choose_spec
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)))
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (T : PParabolic.IntrinsicData n p), T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ∀ ε C : ℝ, 0 < ε → 0 ≤ C →
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      1 ≤ N ∧ R0 < R ∧ b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < c ∧ 0 < c ∧
      (∀ z ∈ closure T.theta, z.2 ≤ 0 → z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
      let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
      let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let base : ℤ := (N:ℤ)-1
      let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
      let r : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)
      Summable bseq ∧ (∀ k, 0 < bseq k ∧
        PParabolic.Capacity.Necessity.regularizationAlpha p.val*bseq k ≤ bseq (k+1) ∧
        bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*bseq k) ∧
      C*(∑' k, bseq k) < ε*a/2 ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
          {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
        (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
          ∀ z ∈ V, ψ i z = a) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (r k)) ×ˢ
        Icc (PParabolic.Boundary.Necessity.iterationTime (base+k-1)) (PParabolic.Boundary.Necessity.iterationTime (base+k)) ⊆
          PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ k, closure (PParabolic.euclideanBall (n := n) (r (k+1))) ×ˢ {PParabolic.Boundary.Necessity.iterationTime (base+k)} ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      ∀ m : ℕ, let I := Finset.range (m+1)
        let hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
        let ψmax := I.sup' hI ψ
        ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
        ∃ u f : ℕ → PParabolic.Space n × ℝ → ℝ,
          (∀ j S (hS : b < S), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding)
            hS 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) (paths j S hS)) ∧
          (∀ j S (hS : b < S) (w : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b S),
            PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
              (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) hS 0
              (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψmax) w → w = paths j S hS) ∧
          (∀ j, ContinuousOn (u j) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          (∀ j, ∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ u j z ∧ u j z ≤ a) ∧
          (∀ j S (hS : b < S), ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
            (fun x => u j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (paths j S hS).interior t) ∧
          (∀ j S (hS : b < S) (ht0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2))
            (ht : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ S),
            paths j S hS ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2), ⟨ht0,ht⟩⟩ = 0) ∧
          (∀ j k, ∀ z ∈ PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            f j z = ((j+1:ℕ):ℝ)*max (ψmax z-u j z) 0) ∧
          ∀ j k, (∫ z in PParabolic.euclideanBall (r k) ×ˢ Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k))
            (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)), f j z ∂(volume.prod volume)) ≤ C0*bseq k*r k^n := by
  classical
  let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
  let Cstar := Classical.choose (Classical.choose_spec hrec)
  have hCstar : 0 < Cstar := by
    obtain ⟨_c, _η, _hL, hpos, _rest⟩ := Classical.choose_spec (Classical.choose_spec hrec)
    exact hpos
  exact Wiener.Necessity.singular_tail_fixed_source_budget_full_reference hn p hpc hp2 Cstar hCstar



/-- Continuous representatives of the actual penalty paths converge locally
uniformly to the exact finite-maximum bounded potential. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_actual_path_local_uniform_convergence {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 < a)
    (N m : ℕ) (hm : N ≤ m) (ψi : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hψfamily : ∀ i, N ≤ i → ContDiff ℝ (⊤ : ℕ∞) (ψi i) ∧
      HasCompactSupport (ψi i) ∧ tsupport (ψi i) ⊆
        PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
      ∀ z, 0 ≤ ψi i z ∧ ψi i z ≤ a)
    (hpE : 2 * (n : ℝ) / ((n : ℝ)+2) < p.val)
    (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c) (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hsol : ∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hpE hbc 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1)
        ((Finset.Icc N m).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,hm⟩⟩ ψi)) (P j))
    (hv : ∀ j, ContinuousOn (v j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c))
    (hrep : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
      (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P j).interior t) :
    ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c →
      TendstoUniformlyOn (fun j z => v j z)
        (fun z => (PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
          ((Finset.Icc N m).sup' ⟨N,Finset.mem_Icc.mpr ⟨le_rfl,hm⟩⟩ ψi) a z).toReal) atTop K := by
  obtain ⟨_hp, paths, u, _hsol, huniq, hsections, _hbound, _hforcing, hconv, _hU⟩ :=
    PParabolic.Boundary.Internal.Necessity.singular_tail_potentials_convergence_use_source hn p hpc hp2 R b c a hR hbc ha N m hm ψi hψfamily
  have heq (j : ℕ) : EqOn (v j) (u j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) := by
    have hpath : P j = paths j c hbc := huniq j c hbc (P j) (hsol j)
    have hrep' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
        (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (paths j c hbc).interior t := by
      simpa only [hpath] using hrep j
    have hu : ContinuousOn (u j) (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) := by
      apply (hsections j c hbc).1.mono
      intro z hz
      exact ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
    exact Wiener.Necessity.singular_tail_same_path_same_representative R b c (v j) (u j)
      (paths j c hbc) (hv j) hu hrep' (hsections j c hbc).2
  intro K hK hKQ
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hconv K hK hKQ)) ε hε] with j hj
  intro z hz
  rw [heq j (hKQ hz)]
  exact hj z hz

/-- For `p_c < p < 2` and summable Wiener terms there is one reference cylinder `Q` and test functions `ψ i`, equal to
`a` near the complement on the dyadic time bands, such that every finite-maximum balayage satisfies
`U_m (0, 0) ≤ C * ∑' k, b k < a / 4`. This is Step 1 of the proof of `prop:necessity` for `p_c < p < 2`, from the
pointwise iteration bound `s:iteration-point`. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_pointwise_finite_small_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2 * (n : ℝ) / ((n : ℝ)+1) < p.val) (hp2 : p.val < 2)
    :
    let Cstar := Classical.choose (Classical.choose_spec
      (PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)))
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ (T : PParabolic.IntrinsicData n p), T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      1 ≤ N ∧ R0 < R ∧ b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < c ∧ 0 < c ∧
      (∀ z ∈ closure T.theta, z.2 ≤ 0 → z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩
          {z : PParabolic.Space n × ℝ | z.2 < 0} ∧
        (∀ z, 0 ≤ ψ i z ∧ ψ i z ≤ a) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
          ∀ z ∈ V, ψ i z = a) ∧
      let hpStanding : (2 * (n : ℝ) / ((n : ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
      let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
      let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
      let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
      let hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
      let hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
      let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
      let Cθ := Classical.choose hstep
      let C : ℝ := Cθ * (C0 ^ (p.val / (p.val + (n : ℝ) * (p.val - 2))) + (2 : ℝ) ^ (1 / (2 - p.val)))
      let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c
      Summable bseq ∧ C * (∑' k, bseq k) < a/4 ∧
      ∀ m : ℕ, (PParabolic.boundedBalayage p Q
          (fun z => (Finset.Icc 0 m).sup' ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩ (fun i => ψ i z)) a (0,0)).toReal ≤
        C * (∑' k, bseq k) := by
  classical
  obtain ⟨C0, hC0, hbudget⟩ :=
    PParabolic.Boundary.Internal.Necessity.singular_tail_fixed_budget_full_reference_source hn p hpc hp2
  refine ⟨C0, hC0, ?_⟩
  intro T hthreshold a R0 ha hR0 hω
  let θ : ℝ := (2 : ℝ) ^ ((-1 : ℝ) / (2 * p.val))
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
  let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications
    n hn p hpc hp2 θ hθ0 hθ1
  let Cθ := Classical.choose hstep
  have hCθ : 0 < Cθ := (Classical.choose_spec hstep).1
  let C : ℝ := Cθ * (C0 ^ (p.val / (p.val + (n : ℝ) * (p.val - 2))) +
    (2 : ℝ) ^ (1 / (2 - p.val)))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨N, R, b, c, ψ, hN, hR0R, hb, hbc, hc, hΘ, hsum, hseq, hsmall, hψ, hwin, _hslice, hpaths⟩ :=
    hbudget T hthreshold a R0 ha hR0 hω (1 / 2) C (by norm_num) hC
  let hpStanding : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc, hp2⟩
  let d : ℕ → ℝ := fun i =>
    PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i + N) + (1 / 2 : ℝ) ^ (i + N)
  let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val *
    PParabolic.Capacity.Necessity.regularizationGamma p.val)
  let bseq : ℕ → ℝ := fun k =>
    PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
  let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) R) b c
  refine ⟨N, R, b, c, ψ, hN, hR0R, hb, hbc, hc, hΘ, hψ, hsum, ?_, ?_⟩
  · change C * (∑' k, bseq k) < a / 4
    calc
      _ < (1 / 2 : ℝ) * a / 2 := hsmall
      _ = a / 4 := by ring
  have hR : 0 < R := hR0.trans hR0R
  have htneg : PParabolic.Boundary.Necessity.iterationTime ((N : ℤ) - 2) < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) (PParabolic.Capacity.Internal.Necessity.dyadicTime_pos _)
  have hbneg : b < 0 := hb.trans htneg
  have h0c := (htneg.trans hc).le
  have horigin : ((0, 0) : PParabolic.Space n × ℝ) ∈ Q := by
    refine ⟨?_, hbneg, hc⟩
    change PParabolic.spatialLength (0 : PParabolic.Space n) < R
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVec,
      WithLp.toLp_zero, norm_zero] using hR
  have hp := PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding
  intro m
  let I := Finset.range (m + 1)
  have hI : I.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
  let ψmax := I.sup' hI ψ
  obtain ⟨paths, u, f, hsol, _huniq, hu, hubound, hrep, hzero, hsource, hmass⟩ := hpaths m
  have hψmaxCont : Continuous ψmax := by
    refine Finset.sup'_induction hI ψ (p := fun g : PParabolic.Space n × ℝ → ℝ => Continuous g) ?_ ?_
    · intro g hg g' hg'
      exact hg.max hg'
    · intro i _
      exact (hψ i).1.continuous
  have hψmaxBound : ∀ z, 0 ≤ ψmax z ∧ ψmax z ≤ a := by
    refine Finset.sup'_induction hI ψ (p := fun g : PParabolic.Space n × ℝ → ℝ => ∀ z, 0 ≤ g z ∧ g z ≤ a) ?_ ?_
    · intro g hg g' hg' z
      exact ⟨le_max_of_le_left (hg z).1, max_le (hg z).2 (hg' z).2⟩
    · intro i _
      exact (hψ i).2.2.2.1
  have hterminal : ∃ δ : ℝ, 0 < δ ∧ ∀ x t, -δ < t → ψmax (x, t) = 0 := by
    let support : Set (PParabolic.Space n × ℝ) := ⋃ i ∈ I, tsupport (ψ i)
    have hcompact : IsCompact support := I.isCompact_biUnion fun i _ => (hψ i).2.1
    have hnegative : ∀ z ∈ support, z.2 < 0 := by
      intro z hz
      simp only [support, Set.mem_iUnion] at hz
      obtain ⟨i, _, hi⟩ := hz
      exact ((hψ i).2.2.1 hi).2
    have hvanish : ∀ z, z ∉ support → ψmax z = 0 := by
      intro z hz
      have hzeroAt : ∀ i ∈ I, ψ i z = 0 := by
        intro i hi
        by_contra hne
        exact hz (Set.mem_biUnion hi (subset_tsupport (ψ i) (Function.mem_support.mpr hne)))
      change (I.sup' hI ψ) z = 0
      rw [Finset.sup'_apply]
      obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hI (fun i => ψ i z)
      exact he.trans (hzeroAt i hi)
    rcases support.eq_empty_or_nonempty with hempty | hnonempty
    · exact ⟨1, one_pos, fun x t _ => hvanish (x, t) (by rw [hempty]; exact Set.notMem_empty _)⟩
    · obtain ⟨z, hz, hmax⟩ := hcompact.exists_isMaxOn hnonempty continuous_snd.continuousOn
      refine ⟨-z.2, neg_pos.mpr (hnegative z hz), fun x t ht => hvanish (x, t) fun hxt => ?_⟩
      exact (not_lt_of_ge (show t ≤ z.2 from hmax hxt)) (by simpa only [neg_neg] using ht)
  let P (j : ℕ) := paths j c hbc
  have hpenalty (j : ℕ) : u j (0, 0) ≤ C * (∑' k, bseq k) :=
    PParabolic.Boundary.Internal.Necessity.singular_finite_penalty_origin_estimate_from_budget
      hn p hpc hp2 hp N R b c a C0 hbc hR hbneg hb.le h0c bseq hseq hsum hwin
      ψmax hψmaxCont hterminal hψmaxBound j (u j) (f j) (P j) (hsol j c hbc)
      (hu j) (hubound j) (hrep j c hbc) (hzero j c hbc hb.le h0c) (hsource j) (hmass j)
  let J := Finset.Icc 0 m
  have hJ : J.Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le m⟩⟩
  have hmaxEq : ψmax = J.sup' hJ ψ := by
    dsimp only [ψmax, I, J]
    simp only [Nat.range_succ_eq_Icc_zero]
  have hsol' (j : ℕ) : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p
      (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hbc 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j + 1) (J.sup' hJ ψ)) (P j) := by
    rw [← hmaxEq]
    exact hsol j c hbc
  have hconv := PParabolic.Boundary.Internal.Necessity.singular_tail_actual_path_local_uniform_convergence
    hn p hpc hp2 R b c a hR hbc ha 0 m (Nat.zero_le m) ψ
    (fun i _ => ⟨(hψ i).1, (hψ i).2.1, (hψ i).2.2.1, (hψ i).2.2.2.1⟩)
    hp P u hsol' (fun j => (hu j).mono (fun _ hz => ⟨hz.1, hz.2.1⟩)) (fun j => hrep j c hbc)
  have hlim := (hconv {(0, 0)} isCompact_singleton (singleton_subset_iff.mpr horigin)).tendsto_at (mem_singleton _)
  have hbound := le_of_tendsto hlim (Eventually.of_forall hpenalty)
  have hpointwise : J.sup' hJ ψ = fun z => J.sup' hJ (fun i => ψ i z) := by
    funext z
    exact Finset.sup'_apply hJ ψ z
  change (PParabolic.boundedBalayage p Q (fun z => J.sup' hJ (fun i => ψ i z)) a (0, 0)).toReal ≤
    C * (∑' k, bseq k)
  rw [← hpointwise]
  exact hbound

/-- At the fixed structural reception constants, the actual penalty paths have
one common iteration and its excess estimate passes to each source potential. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.singular_tail_source_budget_iteration_potential {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hp2 : p.val < 2) :
    let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
    let L := Classical.choose hrec
    let Cstar := Classical.choose (Classical.choose_spec hrec)
    ∃ C0 : ℝ, 0 < C0 ∧
    ∀ (T : PParabolic.IntrinsicData n p), T.scale = L → T.threshold = Cstar →
    ∀ (a R0 : ℝ) (ha : 0 < a), 0 < R0 →
    Summable (fun j : ℕ => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p (Or.inl ⟨hpc,hp2⟩) T a ha j) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (N : ℕ) (R b c : ℝ) (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (hbc : b < c),
      1 ≤ N ∧ R0 < R ∧ b < PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ∧ b < c ∧ 0 < c ∧
      IsCompact (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ∧
      (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∧
      let hpStanding : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
      let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
      let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
      let base : ℤ := (N:ℤ)-1
      let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
      let β : ℤ → ℝ := fun j => bseq (j-base).toNat
      let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
      let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
      let hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
      let hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
        (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
      let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
      let levels := PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 (Classical.choose hstep) β r
      let Cnorm : ℝ := C0 / (((2:ℝ)^(-3/(2*p.val)))^n * (volume (PParabolic.euclideanBall (n := n) 1)).toReal)
      Summable bseq ∧ (∀ k, 0 < bseq k ∧
        PParabolic.Capacity.Necessity.regularizationAlpha p.val*bseq k ≤ bseq (k+1) ∧
        bseq (k+1) ≤ (PParabolic.Capacity.Necessity.regularizationAlpha p.val)⁻¹*bseq k) ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧
        (∀ y, 0 ≤ ψ i y ∧ ψ i y ≤ a) ∧
        ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧
          T.thetaᶜ ∩ ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ R0} ×ˢ
            Icc (-4*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ)) (-2*PParabolic.Capacity.Necessity.dyadicTime ((N+i:ℕ):ℤ))) ⊆ V ∧
          ∀ y ∈ V, ψ i y = a) ∧
      Monotone levels ∧ (∀ j, 0 ≤ levels j) ∧
      (∀ (k : ℕ), levels ⟨base+k,by omega⟩ < ε*a/2 ∧ Cnorm*bseq k < ε*a/2) ∧
      ∀ m : ℕ, let I := Finset.Icc 0 m
        let hI : I.Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
        let ψmax := I.sup' hI ψ
        ∃ (P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c) (u g : ℕ → PParabolic.Space n × ℝ → ℝ),
          (∀ q, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
            (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) hbc
            0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (q+1) ψmax) (P q)) ∧
          (∀ q, ContinuousOn (u q) (PParabolic.Analysis.Comparison.continuationCylinder R b)) ∧
          (∀ q y, y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b → 0 ≤ u q y ∧ u q y ≤ a) ∧
          (∀ q, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b c,
            (fun x => u q (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)] (P q).interior t) ∧
          (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c →
            TendstoUniformlyOn (fun q y => u q y)
              (fun y => (PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ψmax a y).toReal)
              atTop K) ∧
          (∀ q k, ∀ y ∈ PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ×ˢ
            Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            g q y = ((q+1:ℕ):ℝ)*max (ψmax y-u q y) 0) ∧
          (∀ q (hb0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2)) (h0c : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ c),
            P q ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨hb0,h0c⟩⟩ = 0) ∧
          (∀ q k, (∫ y in PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ×ˢ
            Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
            g q y ∂(volume.prod volume)) ≤ C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))^n) ∧
          (∀ (q k : ℕ), let j : ℤ := base+k
            (∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
              max (u q (x,PParabolic.Boundary.Necessity.iterationTime j)-levels ⟨j,by omega⟩) 0) ≤ C0*bseq k*(r j)^n) ∧
          ∀ (k : ℕ), let j : ℤ := base+k
            let M : ℝ := ∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
              max ((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) ψmax a
                (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal-levels ⟨j,by omega⟩) 0
            M ≤ C0*bseq k*(r j)^n ∧
            M/(volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal ≤ Cnorm*bseq k ∧
            M/(volume (PParabolic.euclideanBall (n := n) (r (j+1)))).toReal < ε*a/2 := by
  classical
  let hrec := PParabolic.exists_capacitaryReception n hn p (Or.inl ⟨hpc,hp2⟩)
  let L := Classical.choose hrec
  let Cstar := Classical.choose (Classical.choose_spec hrec)
  obtain ⟨C0,hC0,hbudget⟩ := PParabolic.Boundary.Internal.Necessity.singular_tail_fixed_budget_full_reference_source hn p hpc hp2
  refine ⟨C0,hC0,?_⟩
  intro T _hscale hthreshold a R0 ha hR0 hω ε hε
  let θ : ℝ := (2:ℝ)^((-1:ℝ)/(2*p.val))
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (by norm_num) _
  have hθ1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) (mul_pos (by norm_num) p.pos))
  let hstep := PParabolic.Boundary.Internal.Legacy.Necessity.exists_one_step_excess_estimate_with_penalized_applications n hn p hpc hp2 θ hθ0 hθ1
  let Cθ := Classical.choose hstep
  have hCθ : 0 < Cθ := (Classical.choose_spec hstep).1
  let Clev : ℝ := Cθ*(C0^(p.val/(p.val+(n:ℝ)*(p.val-2))) + (2:ℝ)^(1/(2-p.val)))
  let Cnorm : ℝ := C0 / (((2:ℝ)^(-3/(2*p.val)))^n * (volume (PParabolic.euclideanBall (n := n) 1)).toReal)
  have hlev : 0 ≤ Clev := by dsimp [Clev]; positivity
  have hnorm : 0 ≤ Cnorm := by dsimp [Cnorm]; positivity
  let C : ℝ := max Clev Cnorm
  obtain ⟨N,R,b,c,ψ,hN,hR0R,hb,hbc,hc,hΘ,hsum,hseq,hsmall,hψ,hwin,hslice,hpaths⟩ :=
    hbudget T hthreshold a R0 ha hR0 hω ε C hε (le_trans hlev (le_max_left _ _))
  let hpStanding : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val := Or.inl ⟨hpc,hp2⟩
  let d : ℕ → ℝ := fun i => PParabolic.Capacity.Internal.Legacy.Sufficiency.omega_a hn p hpStanding T a ha (i+N) + (1/2:ℝ)^(i+N)
  let K : ℝ := 2 / (PParabolic.Capacity.Necessity.regularizationAlpha p.val * PParabolic.Capacity.Necessity.regularizationGamma p.val)
  let base : ℤ := (N:ℤ)-1
  let bseq : ℕ → ℝ := fun k => PParabolic.Capacity.Necessity.regularizedSequence (PParabolic.Capacity.Necessity.regularizationAlpha p.val) K d k
  let β : ℤ → ℝ := fun j => bseq (j-base).toNat
  let r : ℤ → ℝ := fun j => PParabolic.Capacity.Necessity.intrinsicRadius p.val (β j) j
  let levels := PParabolic.Boundary.Necessity.intrinsicSequence n N p.val C0 Cθ β r
  have hbp : ∀ k, 0 < bseq k := fun k => (hseq k).1
  have hβ := PParabolic.Boundary.Internal.Necessity.singular_tail_integer_reindex N bseq (PParabolic.Capacity.Necessity.regularizationAlpha p.val) hseq hsum
  have hbβ : ∀ j, base ≤ j → 0 < β j := hβ.1
  have hsβ : Summable (fun j : {j : ℤ // base ≤ j} => β j.val) := hβ.2.2.1
  have hsumEq : (∑' j : {j : ℤ // base ≤ j}, β j.val) = ∑' k, bseq k := hβ.2.2.2
  have hsum0 : 0 ≤ ∑' k, bseq k := tsum_nonneg (fun k => (hbp k).le)
  have hsmallL : Clev * (∑' k, bseq k) < ε*a/2 :=
    (mul_le_mul_of_nonneg_right (le_max_left Clev Cnorm) hsum0).trans_lt hsmall
  have hsmallN : Cnorm * (∑' k, bseq k) < ε*a/2 :=
    (mul_le_mul_of_nonneg_right (le_max_right Clev Cnorm) hsum0).trans_lt hsmall
  obtain ⟨_Cθ,hCθeq,_hCθpos,_hz,_hm,_hnonneg,_hlevel,hstrict⟩ :=
    PParabolic.Boundary.Internal.Necessity.singular_tail_common_levels n N p C0 hn hpc hp2 hC0 β hbβ hsβ
  rw [hCθeq] at hstrict _hm _hnonneg
  have hmono : Monotone levels := _hm
  have hnonneg : ∀ j, 0 ≤ levels j := _hnonneg
  have hlevels : ∀ (k : ℕ), levels ⟨base+k,by omega⟩ < ε*a/2 ∧ Cnorm*bseq k < ε*a/2 := by
    intro k
    constructor
    · have hsmallL' : Clev * (∑' j : {j : ℤ // base ≤ j}, β j.val) < ε*a/2 := by
        rw [hsumEq]
        exact hsmallL
      have hh := hstrict ε a (by simpa only [Clev,Cθ] using hsmallL') (base+k) (by omega)
      simpa only [hCθeq] using hh
    · have hh := hsum.le_tsum k (fun j _ => (hbp j).le)
      exact (mul_le_mul_of_nonneg_left hh hnorm).trans_lt hsmallN
  have hcompact : IsCompact (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) :=
    T.isBounded.isCompact_closure.inter_right (isClosed_le continuous_snd continuous_const)
  have hΘsub : (closure T.theta ∩ {z : PParabolic.Space n × ℝ | z.2 ≤ 0}) ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c := by
    intro z hz
    exact hΘ z hz.1 hz.2
  refine ⟨N,R,b,c,ψ,hbc,hN,hR0R,hb,hbc,hc,hcompact,hΘsub,hsum,hseq,hψ,hmono,hnonneg,hlevels,?_⟩
  intro m
  let I : Finset ℕ := Finset.Icc 0 m
  have hI : I.Nonempty := ⟨0,Finset.mem_Icc.mpr ⟨le_rfl,Nat.zero_le m⟩⟩
  have hIr : I = Finset.range (m+1) := by ext i; simp [I]
  obtain ⟨paths,u,g,hsol,_huniq,hu,hubounds,hrep,hzero,hsource,hraw⟩ := hpaths m
  have hb0 : b ≤ PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) := hb.le
  have h0c : PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2) ≤ c := by
    have hmargin := PParabolic.Boundary.Internal.Necessity.singular_tail_iteration_time_margin N 0
    have hid := PParabolic.Boundary.Internal.Necessity.iteration_time_identities base
    have hidx : base-1 = (N:ℤ)-2 := by dsimp [base]; omega
    rw [hidx] at hid
    linarith [hmargin.2,PParabolic.Capacity.Internal.Necessity.dyadicTime_pos base]
  let P : ℕ → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b c := fun q => paths q c hbc
  have hsol' : ∀ q, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding) hbc 0
      (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (q+1) (I.sup' hI ψ)) (P q) := by
    intro q
    simpa only [hIr] using hsol q c hbc
  have hz : ∀ q, P q ⟨PParabolic.Boundary.Necessity.iterationTime ((N:ℤ)-2),⟨hb0,h0c⟩⟩ = 0 := fun q => hzero q c hbc hb0 h0c
  have hsource' : ∀ q k, ∀ y ∈ PParabolic.euclideanBall (PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k)) ×ˢ
      Ioo (-4*PParabolic.Capacity.Necessity.dyadicTime (base+k)) (-2*PParabolic.Capacity.Necessity.dyadicTime (base+k)),
      g q y = ((q+1:ℕ):ℝ)*max ((I.sup' hI ψ) y-u q y) 0 := by
    simpa only [hIr] using hsource
  have hψfamily : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) ∧ HasCompactSupport (ψ i) ∧
      tsupport (ψ i) ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c ∩ {y : PParabolic.Space n × ℝ | y.2 < 0} ∧
      ∀ y, 0 ≤ ψ i y ∧ ψ i y ≤ a := fun i => ⟨(hψ i).1,(hψ i).2.1,(hψ i).2.2.1,(hψ i).2.2.2.1⟩
  have hp := PParabolic.Capacity.Necessity.restriction_exponent_lower hn p hpStanding
  have hR : 0 < R := hR0.trans hR0R
  have hconv := PParabolic.Boundary.Internal.Necessity.singular_tail_actual_path_local_uniform_convergence hn p hpc hp2 R b c a hR hbc ha
    0 m (Nat.zero_le m) ψ (fun i _ => hψfamily i) hp P u hsol'
    (fun q => (hu q).mono (fun _ hy => ⟨hy.1,hy.2.1⟩)) (fun q => hrep q c hbc)
  have hpot := PParabolic.Boundary.Internal.Necessity.singular_tail_actual_potential_iteration hn p hpc hp2 hp N R b c a C0 hR hbc ha hb0 h0c
    bseq hseq hsum hwin hslice m ψ hψfamily P u g hsol' hu hubounds (fun q => hrep q c hbc) hz hsource' hraw
  have hψmaxCont : Continuous (I.sup' hI ψ) := by
    refine Finset.sup'_induction hI ψ (p := fun f : PParabolic.Space n × ℝ → ℝ => Continuous f) ?_ ?_
    · intro f hf g hg; exact hf.max hg
    · intro i _; exact (hψfamily i).1.continuous
  have hψmaxBound : ∀ y, 0 ≤ (I.sup' hI ψ) y ∧ (I.sup' hI ψ) y ≤ a := by
    refine Finset.sup'_induction hI ψ (p := fun f : PParabolic.Space n × ℝ → ℝ => ∀ y, 0 ≤ f y ∧ f y ≤ a) ?_ ?_
    · intro f hf g hg y
      exact ⟨le_max_of_le_left (hf y).1,max_le (hf y).2 (hg y).2⟩
    · intro i _; exact (hψfamily i).2.2.2
  have hpen : ∀ (q k : ℕ), let j : ℤ := base+k
      (∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
        max (u q (x,PParabolic.Boundary.Necessity.iterationTime j)-levels ⟨j,by omega⟩) 0) ≤ C0*bseq k*(r j)^n := by
    intro q k
    let j : ℤ := base+k
    have hj : base ≤ j := by dsimp [j]; omega
    have hk : β j = bseq k := by dsimp [β,j]; congr 1; omega
    have hit := PParabolic.Boundary.Internal.Necessity.singular_tail_actual_penalty_iteration hn p hpc hp2 hp N R b c a C0 hbc hb0 h0c
      bseq hseq hsum hwin (I.sup' hI ψ) hψmaxCont hψmaxBound q (u q) (g q) (P q)
      (hsol' q) (hu q) (hubounds q) (hrep q c hbc) (hz q) (hsource' q) (hraw q)
    have hh := hit j hj
    change (∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
      max (u q (x,PParabolic.Boundary.Necessity.iterationTime j)-levels ⟨j,by omega⟩) 0) ≤ C0*β j*(r j)^(n:ℝ) at hh
    simpa only [hk,Real.rpow_natCast] using hh
  refine ⟨P,u,g,hsol',hu,hubounds,(fun q => hrep q c hbc),hconv,hsource',?_,hraw,hpen,?_⟩
  · intro q hb0' h0c'
    exact hzero q c hbc hb0' h0c'
  · intro k
    let j : ℤ := base+k
    have hk : β j = bseq k := by dsimp [β,j]; congr 1; omega
    have hkn : β (j+1) = bseq (k+1) := by dsimp [β,j]; congr 1; omega
    let M : ℝ := ∫ x in PParabolic.euclideanBall (n := n) (r (j+1)),
      max ((PParabolic.boundedBalayage p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c) (I.sup' hI ψ) a
        (x,PParabolic.Boundary.Necessity.iterationTime j)).toReal-levels ⟨j,by omega⟩) 0
    have hM : M ≤ C0*bseq k*(r j)^n := hpot k
    have hMnorm : M ≤ C0*bseq k*(PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq k) (base+k))^n := by
      simpa only [r,hk,j] using hM
    have hrequiv : r (j+1) = PParabolic.Capacity.Necessity.intrinsicRadius p.val (bseq (k+1)) (base+((k+1:ℕ):ℤ)) := by
      simp only [r,hkn]
      congr 1
      dsimp [j]
      omega
    refine ⟨hM,?_,?_⟩
    · have hnrm := PParabolic.Boundary.Internal.Necessity.singular_tail_normalized_excess_bound (n := n) base p.val C0 p.pos hp2 hC0 bseq hbp (fun k => (hseq k).2)
      have hh := hnrm.2 k M hMnorm
      simpa only [← hrequiv,Cnorm] using hh
    · have hnrm := PParabolic.Boundary.Internal.Necessity.singular_tail_normalized_excess_strict (n := n) base p.val C0 p.pos hp2 hC0 bseq hbp (fun k => (hseq k).2) hsum ε a (by simpa only [Cnorm] using hsmallN)
      have hh := hnrm k M hMnorm
      simpa only [← hrequiv,Cnorm] using hh

end Wiener.Necessity
end
