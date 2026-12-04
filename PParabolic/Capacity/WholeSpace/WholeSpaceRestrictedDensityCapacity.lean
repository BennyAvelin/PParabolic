/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.Infrastructure.Necessity.RestrictedDensityHeightCapacity
public import PParabolic.Capacity.WholeSpace.WholeSpaceSourceRestriction
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section

section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Necessity
/-- Every compact source has a positive spatial radius and a time slab after
an initial time preceding the prescribed zero-data time. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.compact_source_stabilization_slab {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (b₀ : ℝ) :
    ∃ R b t₁ t₂ : ℝ, 0 < R ∧ b < b₀ ∧ b < t₁ ∧ t₁ ≤ t₂ ∧
      K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ := by
  let C : Set (PParabolic.HilbertVec n) := PParabolic.HilbertVec.ofVecL n '' (Prod.fst '' K)
  have hCc : IsCompact C := (hK.image continuous_fst).image (PParabolic.HilbertVec.ofVecL n).continuous
  obtain ⟨B,hB⟩ := hCc.isBounded.subset_closedBall (0 : PParabolic.HilbertVec n)
  let R := max B 0 + 1
  have hR : 0 < R := by dsimp [R]; linarith [le_max_right B 0]
  obtain ⟨D,hD⟩ := (hK.image continuous_snd).isBounded.subset_closedBall (0 : ℝ)
  let q := |D| + |b₀| + 1
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨R,-q-1,-q,q,hR,?_,by linarith,by linarith,?_⟩
  · dsimp [q]; linarith [neg_abs_le b₀,abs_nonneg D]
  · intro y hy
    have hyR : y.1 ∈ PParabolic.euclideanBall R := by
      have hv : PParabolic.HilbertVec.ofVecL n y.1 ∈ Metric.closedBall 0 B :=
        hB ⟨y.1,⟨y,hy,rfl⟩,rfl⟩
      have hnorm : ‖PParabolic.HilbertVec.ofVecL n y.1‖ ≤ B := by
        simpa only [Metric.mem_closedBall,dist_zero_right] using hv
      have hlen : PParabolic.spatialLength y.1 ≤ B := by
        simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using hnorm
      change PParabolic.spatialLength y.1 < R
      dsimp [R]; linarith [le_max_left B 0]
    have hyD : |y.2| ≤ D := by
      simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hD ⟨y,hy,rfl⟩
    refine ⟨hyR,?_,?_⟩
    · dsimp [q]; linarith [neg_abs_le y.2,le_abs_self D,abs_nonneg b₀]
    · dsimp [q]; linarith [le_abs_self y.2,le_abs_self D,abs_nonneg b₀]
/-- Restricting the compact set to the literal forcing support preserves the
actual indicator density and its integral. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.source_restriction_support_intersection {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (f : PParabolic.Space n × ℝ → ℝ) :
    IsCompact (K ∩ tsupport f) ∧
    PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity (K ∩ tsupport f) f = PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f ∧
    (∫ y in K ∩ tsupport f, f y ∂volume) = ∫ y in K, f y ∂volume := by
  refine ⟨hK.inter_right (isClosed_tsupport f), PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity_inter_tsupport K f,?_⟩
  calc
    (∫ y in K ∩ tsupport f, f y ∂volume) = ∫ y, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity (K ∩ tsupport f) f y := by
      rw [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,integral_indicator (hK.isClosed.inter (isClosed_tsupport f)).measurableSet]
    _ = ∫ y, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y := by rw [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity_inter_tsupport]
    _ = ∫ y in K, f y ∂volume := by rw [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,integral_indicator hK.isClosed.measurableSet]
end Wiener.Necessity
end

section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Weak
open Wiener.Replacement Wiener.LocalEnergy.Weak.Trace
open scoped Topology ENNReal
namespace Wiener.Necessity
/-- The original whole-space energy path provides the actual forced energy
witness and its source bound on any finite ball and time window. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.whole_space_localized_bounded_source {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ U G)
    (he : ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G)
    (hfm : Measurable f) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ᵐ y ∂(volume.prod volume), 0 ≤ f y ∧ f y ≤ M)
    (P : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))))
    (hP : ∀ᵐ t ∂volume, (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,t))
    (a : ℝ) (hU : ∀ᵐ y ∂(volume.prod volume), 0 ≤ U y ∧ U y ≤ a)
    (R b T : ℝ) (hbT : b < T) :
    ∃ (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p (PParabolic.Analysis.isOpen_euclideanBall R))
      (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)),
      PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
        (PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall R) b T) z d ∧
      PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R) hp
        (fun y => f (y.1,y.2.val)) z d ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ (PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall R) b T).interior t x ∧
        (PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall R) b T).interior t x ≤ a) := by
  have hfNorm : ∀ᵐ y ∂(volume.prod volume), ‖f y‖ ≤ M := by
    filter_upwards [hf] with y hy
    exact abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
  obtain ⟨z,d,hfull,heq,_hgrad⟩ := PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.localize_whole_space_forced_energy_path hn p hp
    U f G hE he hfm M hfNorm P hP (PParabolic.euclideanBall R) (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R).isCompact_closure b T hbT
  have hUs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ U (x,t.val) ∧ U (x,t.val) ≤ a := by
    have hrestr : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.euclideanBall R) b T, 0 ≤ U y ∧ U y ≤ a := by
      apply ae_mono _ hU
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
      exact Measure.restrict_le_self
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections ((PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (P := fun y => 0 ≤ U y ∧ U y ≤ a)).2 hrestr)
  have hshare := PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath_raw U P hP (PParabolic.euclideanBall R) b T
  refine ⟨z,d,hfull,heq,?_⟩
  filter_upwards [hshare,hUs] with t ht hu
  filter_upwards [ht,hu] with x hx hb
  exact hx.symm ▸ hb
/-- Every actual zero-data restricted-source solution compares with the
original whole-space solution on each finite ball and closed time slice. -/
theorem _root_.PParabolic.Capacity.Internal.Necessity.whole_space_restricted_solution_comparison {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2 * (n : ℝ) / ((n : ℝ) + 2) < p.val)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ U G)
    (he : ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G)
    (hfm : Measurable f) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ᵐ y ∂(volume.prod volume), 0 ≤ f y ∧ f y ≤ M)
    (P : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))))
    (hP : ∀ᵐ t ∂volume, (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,t))
    (a : ℝ) (hU : ∀ᵐ y ∂(volume.prod volume), 0 ≤ U y ∧ U y ≤ a)
    (R b T : ℝ) (hR : 0 < R) (hbT : b < T)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (v : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) b T)
    (hv : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R) (PParabolic.Analysis.isBounded_euclideanBall R)
      hp hbT 0 (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) v) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ v t x ∧ v t x ≤ P t.val x ∧ P t.val x ≤ a := by
  obtain ⟨z,d,hfull,heq,hPB⟩ := PParabolic.Capacity.Internal.Necessity.whole_space_localized_bounded_source hn p hp U f G hE he hfm M hM hf
    P hP a hU R b T hbT
  let Q := PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall R) b T
  have hQbounds : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
      0 ≤ Q t x ∧ Q t x ≤ a :=
    Q.interval_of_ae hbT (PParabolic.Analysis.isBounded_euclideanBall R) a hPB
  have hfsub : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall R) b T,
      0 ≤ f (y.1,y.2.val) ∧ f (y.1,y.2.val) ≤ M := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (P := fun y => 0 ≤ f y ∧ f y ≤ M)).2
    apply ae_mono _ hf
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
    exact Measure.restrict_le_self
  have hfsec := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections hfsub
  have hFLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => f (x,t.val)) p.dual.q (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) := by
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
    filter_upwards [hfsec] with t ht
    apply MemLp.of_bound ((hfm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) M
    filter_upwards [ht] with x hx
    change |f (x,t.val)| ≤ M
    exact abs_le.mpr ⟨by linarith [hx.1],hx.2⟩
  have hFm : Measurable (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f) :=
    hfm.indicator hK.isClosed.measurableSet
  have hgLp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      MemLp (fun x => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) p.dual.q
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)) := by
    let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (n := n) R)) :=
      isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall R).measure_lt_top.ne
    filter_upwards [hfsec] with t ht
    apply MemLp.of_bound ((hFm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) M
    filter_upwards [ht] with x hx
    by_cases hmem : (x,t.val) ∈ K
    · simpa [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hmem] using (abs_le.mpr ⟨by linarith [hx.1],hx.2⟩)
    · simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hmem,hM]
  have hQpos : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R), 0 ≤ Q t x :=
    fun t => (hQbounds t).mono (fun _ h => h.1)
  have hcmp := PParabolic.Capacity.Internal.Necessity.restricted_indicator_solution_le_original hn p (PParabolic.Analysis.isOpen_euclideanBall R)
    (PParabolic.Analysis.isBounded_euclideanBall R) (PParabolic.Regularity.Internal.LocalEnergy.Singular.Lower.hasLipschitzBoundary_euclideanBall hR)
    hbT hp K f (hfsub.mono fun _ h => h.1) hFLp hgLp hfull heq hQpos hv
  intro t
  have hraw := PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae (subset_univ (PParabolic.euclideanBall R)) (P t.val)
  filter_upwards [hcmp t,hQbounds t,hraw] with x hc hb hr
  change Q t x = P t.val x at hr
  exact ⟨hc.1,hr ▸ hc.2,hr ▸ hb.2⟩
end Wiener.Necessity
end

section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.Capacity
open Wiener.Replacement Wiener.LocalEnergy.Weak.Trace
open scoped Topology ENNReal
namespace Wiener.Necessity
/-- The original whole-space source and energy path provide the finite-ball
data required for the stabilized whole-space capacity inequality. -/
private theorem whole_space_bounded_density_finite {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (S₀ : Set (PParabolic.Space n × ℝ)) (hS₀ : IsCompact S₀)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ U G)
    (he : ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G)
    (hfm : Measurable f) (hfc : HasCompactSupport f) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ᵐ y ∂(volume.prod volume), 0 ≤ f y ∧ f y ≤ M)
    (P : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))))
    (hP : ∀ᵐ t ∂volume, (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,t))
    (a : ℝ) (ha : 0 < a) (hU : ∀ᵐ y ∂(volume.prod volume), 0 ≤ U y ∧ U y ≤ a)
    (b₀ : ℝ) (hzero : ∀ t < b₀, P t = 0) :
    ∃ (L b c : ℝ) (hL : 0 < L) (hbc : b < c)
      (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c),
      b < b₀ ∧ (∀ t < b, P t = 0) ∧
      tsupport f ⊆ PParabolic.euclideanBall L ×ˢ Ioo b c ∧
      S₀ ⊆ PParabolic.euclideanBall L ×ˢ Ioo b c ∧
      IsCompact (K ∩ tsupport f) ∧
      PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity (K ∩ tsupport f) f = PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f ∧
      (∫ y in K ∩ tsupport f, f y ∂volume) = (∫ y in K, f y ∂volume) ∧
      (∫ y, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y ∂volume) = (∫ y in K, f y ∂volume) ∧
      let dcap : PParabolic.CapacityDatum n := ⟨L,b,c,a,K,hL,hbc,ha,hK,hKQ⟩
      let Ω := PParabolic.Capacity.continuation dcap
      let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
        (volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y)))
      IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      ν.support ⊆ {y : Ω | y.val ∈ K} ∧
      (∃ w : PParabolic.Space n × ℝ → ℝ, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        ∃ vS : ∀ S : ℝ, c < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S,
        (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inr hp2)) (hbc.trans hS) 0
          (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS)) ∧
        (∀ S hS, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
          0 ≤ vS S hS t x ∧ vS S hS t x ≤ P t.val x ∧ P t.val x ≤ a) ∧
        (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inr hp2)) hS
          (vS S hS ⟨c,hbc.le,hS.le⟩) (fun _ _ _ => 0) (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath (vS S hS) hbc.le le_rfl)) ∧
        (∀ S hS, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (vS S hS).interior t) ∧
        (∀ y : Ω, 0 ≤ w y.val ∧ w y.val ≤ a) ∧
        PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω w ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω w H ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val) (volume.restrict Ω) ∧
          Integrable (fun y : Ω => φ.val y.val) ν ∧
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val y) = ∫ y : Ω, φ.val y.val ∂ν) ∧
        Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 0) ∧
        (∀ T : ℝ, b < T → ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall L),
          MemLp z p.q (volume.restrict (Ioo b T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo b T),
            ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] fun x => w (x,t))) ∧
      ν (Subtype.val ⁻¹' K) = ENNReal.ofReal (∫ y in K, f y ∂volume) ∧
      (∫ y in K, f y ∂volume) ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) dcap).toReal := by
  classical
  have hUnion : IsCompact ((K ∪ tsupport f) ∪ S₀) := (hK.union hfc.isCompact).union hS₀
  obtain ⟨R,b,t₁,t₂,hR,hbb₀,hbt₁,ht₁t₂,hUnionSlab⟩ :=
    PParabolic.Capacity.Internal.Necessity.compact_source_stabilization_slab ((K ∪ tsupport f) ∪ S₀) hUnion b₀
  have hKslab : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ :=
    subset_union_left.trans (subset_union_left.trans hUnionSlab)
  let L := R + 1
  let c := t₂ + 1
  have hRL : R < L := by dsimp [L]; linarith
  have hL : 0 < L := hR.trans hRL
  have ht₂c : t₂ < c := by dsimp [c]; linarith
  have hbc : b < c := hbt₁.trans (ht₁t₂.trans_lt ht₂c)
  have hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c := by
    intro y hy
    have hk := hKslab hy
    exact ⟨(show PParabolic.spatialLength y.1 < L from (show PParabolic.spatialLength y.1 < R from hk.1).trans hRL),
      hbt₁.trans_le hk.2.1, hk.2.2.trans_lt ht₂c⟩
  have hfSlab : tsupport f ⊆ PParabolic.euclideanBall L ×ˢ Ioo b c := by
    intro y hy
    have hk := hUnionSlab (Or.inl (Or.inr hy))
    exact ⟨(show PParabolic.spatialLength y.1 < L from (show PParabolic.spatialLength y.1 < R from hk.1).trans hRL),
      hbt₁.trans_le hk.2.1, hk.2.2.trans_lt ht₂c⟩
  have hS₀Slab : S₀ ⊆ PParabolic.euclideanBall L ×ˢ Ioo b c := by
    intro y hy
    have hk := hUnionSlab (Or.inr hy)
    exact ⟨(show PParabolic.spatialLength y.1 < L from (show PParabolic.spatialLength y.1 < R from hk.1).trans hRL),
      hbt₁.trans_le hk.2.1, hk.2.2.trans_lt ht₂c⟩
  have hRclosure : closure (PParabolic.euclideanBall (n := n) L) ⊆ PParabolic.euclideanBall (L+1) := by
    have hlencont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hclosed : IsClosed {x : PParabolic.Space n | PParabolic.spatialLength x ≤ L} := isClosed_Iic.preimage hlencont
    have hcl : closure (PParabolic.euclideanBall (n := n) L) ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ L} := by
      apply closure_minimal
      · intro x hx; exact (show PParabolic.spatialLength x < L from hx).le
      · exact hclosed
    intro x hx
    change PParabolic.spatialLength x < L+1
    have hx' : PParabolic.spatialLength x ≤ L := hcl hx
    linarith
  have hbOuter : b-1 < b := by linarith
  have hcOuter : c < c+1 := by linarith
  have htime : b-1 < c+1 := by linarith
  let hp := PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inr hp2)
  obtain ⟨z,d,hfull,heq,hPB⟩ := PParabolic.Capacity.Internal.Necessity.whole_space_localized_bounded_source hn p hp U f G hE he
    hfm M hM hf P hP a hU (L+1) (b-1) (c+1) htime
  have hfOuter : ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall (L+1) ×ˢ Ioo (b-1) (c+1) → 0 ≤ f y ∧ f y ≤ M :=
    hf.mono (fun _ hy _ => hy)
  have hcap := PParabolic.Capacity.Internal.Necessity.restricted_density_ae_height_capacity_use_source hn p (Or.inr hp2) (L+1) L (b-1) b c
    (c+1) M a hL hRclosure hbOuter hbc hcOuter hM ha K hK hKQ f
    hfm.aestronglyMeasurable hfOuter (PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall (L+1)) (b-1) (c+1))
    z d hfull heq hPB
  dsimp only at hcap ⊢
  obtain ⟨hνloc,hνreg,hνsupp,⟨w,H,vS,hsol,hshare,hbound,hlocal,hH,hsource,hinit,htrace⟩,
      hmass,_hcaple,hreal⟩ := hcap
  have hcmp : ∀ S hS, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
      0 ≤ vS S hS t x ∧ vS S hS t x ≤ P t.val x ∧ P t.val x ≤ a := by
    intro S hS
    exact PParabolic.Capacity.Internal.Necessity.whole_space_restricted_solution_comparison hn p hp U f G hE he hfm M hM hf
      P hP a hU L b S hL (hbc.trans hS) K hK (vS S hS) (hsol S hS)
  have hFzero : ∀ x t, c ≤ t → PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t) = 0 := by
    intro x t ht
    have hnot : (x,t) ∉ K := by
      intro hk
      have htime := (hKQ hk).2.2
      linarith
    simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hnot]
  have hpost : ∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
      hp hS (vS S hS ⟨c,hbc.le,hS.le⟩) (fun _ _ _ => 0)
        (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath (vS S hS) hbc.le le_rfl) := by
    intro S hS
    exact (hsol S hS).homogeneous_continuation hbc.le hS hFzero
  obtain ⟨hcompactInter,hFinter,hIntegralInter⟩ := PParabolic.Capacity.Internal.Necessity.source_restriction_support_intersection K hK f
  have hIntegralF : (∫ y, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y ∂volume) = ∫ y in K, f y ∂volume := by
    rw [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,integral_indicator hK.isClosed.measurableSet]
  refine ⟨L,b,c,hL,hbc,hKQ,hbb₀,(fun t ht => hzero t (ht.trans hbb₀)),hfSlab,hS₀Slab,hcompactInter,hFinter,hIntegralInter,hIntegralF,
    hνloc,hνreg,hνsupp,⟨w,H,vS,hsol,hcmp,hpost,hshare,hbound,hlocal,hH,hsource,hinit,htrace⟩,
    hmass,hreal⟩
end Wiener.Necessity
end

section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.Capacity
open Wiener.Replacement Wiener.LocalEnergy.Weak.Trace
open scoped Topology ENNReal
namespace Wiener.Necessity

theorem _root_.PParabolic.Capacity.Internal.Necessity.whole_space_bounded_density_e11 {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ U G)
    (he : ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G)
    (hfm : AEStronglyMeasurable f (volume.prod volume)) (hfc : HasCompactSupport f) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ᵐ y ∂(volume.prod volume), 0 ≤ f y ∧ f y ≤ M)
    (P : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))))
    (hP : ∀ᵐ t ∂volume, (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,t))
    (a : ℝ) (ha : 0 < a) (hU : ∀ᵐ y ∂(volume.prod volume), 0 ≤ U y ∧ U y ≤ a)
    (b₀ : ℝ) (hzero : ∀ t < b₀, P t = 0) :
    ∃ (L b c : ℝ) (hL : 0 < L) (hbc : b < c)
      (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c),
      b < b₀ ∧ (∀ t < b, P t = 0) ∧
      tsupport f ⊆ PParabolic.euclideanBall L ×ˢ Ioo b c ∧
      IsCompact (K ∩ tsupport f) ∧
      PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity (K ∩ tsupport f) f = PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f ∧
      (∫ y in K ∩ tsupport f, f y ∂volume) = (∫ y in K, f y ∂volume) ∧
      (∫ y, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y ∂volume) = (∫ y in K, f y ∂volume) ∧
      let dcap : PParabolic.CapacityDatum n := ⟨L,b,c,a,K,hL,hbc,ha,hK,hKQ⟩
      let Ω := PParabolic.Capacity.continuation dcap
      let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
        (volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y)))
      IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      ν.support ⊆ {y : Ω | y.val ∈ K} ∧
      ν.support ⊆ {y : Ω | y.val ∈ K ∩ tsupport f} ∧
      (∃ w : PParabolic.Space n × ℝ → ℝ, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        ∃ vS : ∀ S : ℝ, c < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S,
        (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inr hp2)) (hbc.trans hS) 0
          (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS)) ∧
        (∀ S hS, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
          0 ≤ vS S hS t x ∧ vS S hS t x ≤ P t.val x ∧ P t.val x ≤ a) ∧
        (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inr hp2)) hS
          (vS S hS ⟨c,hbc.le,hS.le⟩) (fun _ _ _ => 0) (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath (vS S hS) hbc.le le_rfl)) ∧
        (∀ S hS, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (vS S hS).interior t) ∧
        (∀ y : Ω, 0 ≤ w y.val ∧ w y.val ≤ a) ∧
        PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω w ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω w H ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val) (volume.restrict Ω) ∧
          Integrable (fun y : Ω => φ.val y.val) ν ∧
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val y) = ∫ y : Ω, φ.val y.val ∂ν) ∧
        Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 0) ∧
        (∀ T : ℝ, b < T → ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall L),
          MemLp z p.q (volume.restrict (Ioo b T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo b T),
            ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] fun x => w (x,t))) ∧
      ν (Subtype.val ⁻¹' K) = ENNReal.ofReal (∫ y in K, f y ∂volume) ∧
      ν (Subtype.val ⁻¹' (K ∩ tsupport f)) = ENNReal.ofReal (∫ y in K, f y ∂volume) ∧
      (∫ y in K, f y ∂volume) ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
          ⟨L,b,c,a,K ∩ tsupport f,hL,hbc,ha,hK.inter_right (isClosed_tsupport f),
            inter_subset_left.trans hKQ⟩).toReal ∧
      (∫ y in K, f y ∂volume) ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) dcap).toReal := by
  classical
  let f' := (tsupport f).indicator (hfm.mk f)
  have hf'm : Measurable f' := hfm.measurable_mk.indicator (isClosed_tsupport f).measurableSet
  have hf'c : HasCompactSupport f' := by
    apply hfc.isCompact.of_isClosed_subset (isClosed_tsupport f')
    exact closure_minimal Set.support_indicator_subset (isClosed_tsupport f)
  have hfeq : f =ᵐ[volume.prod volume] f' := by
    filter_upwards [hfm.ae_eq_mk] with y hy
    by_cases hyS : y ∈ tsupport f
    · simpa [f',hyS] using hy
    · have hz : f y = 0 := image_eq_zero_of_notMem_tsupport hyS
      simp [f',hyS,hz]
  have hf' : ∀ᵐ y ∂(volume.prod volume), 0 ≤ f' y ∧ f' y ≤ M := by
    filter_upwards [hf,hfeq] with y hy heq
    rw [← heq]
    exact hy
  have he' : ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f' G := by
    intro b T φ
    have hmeas : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T ≤ volume.prod volume := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
      exact Measure.restrict_le_self
    have hfg : (fun y => f y * φ.val y) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T]
        fun y => f' y * φ.val y := by
      filter_upwards [ae_mono hmeas hfeq] with y hy
      rw [hy]
    exact (he b T φ).trans (integral_congr_ae hfg)
  have hfeqVol : f =ᵐ[volume] f' := by simpa only [Measure.volume_eq_prod] using hfeq
  have hF : PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f =ᵐ[volume] PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f' := by
    filter_upwards [hfeqVol] with y hy
    by_cases hmem : y ∈ K <;> simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hmem,hy]
  have hρ : volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y)) =
      volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f' y)) := by
    ext A hA
    rw [withDensity_apply _ hA,withDensity_apply _ hA]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hF] with y hy
    rw [hy]
  have hIntegral : (∫ y in K, f y ∂volume) = ∫ y in K, f' y ∂volume :=
    integral_congr_ae (ae_restrict_of_ae hfeqVol)
  obtain ⟨L,b,c,hL,hbc,hKQ,hbb₀,hzeroB,_hfSlab,hfOriginalSlab,_hcompactInter,_hFinter,_hIntegralInter,_hIntegralF,
    hνloc,hνreg,hνsupp,⟨w,H,vS,hsol,hcmp,hpost,hshare,hbound,hlocal,hH,hsource,hinit,htrace⟩,
    hmass,hcap⟩ := Wiener.Necessity.whole_space_bounded_density_finite hn p hp2 K hK (tsupport f) hfc.isCompact U f' G
      hE he' hf'm hf'c M hM hf' P hP a ha hU b₀ hzero
  have hsol' : ∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L)
      (PParabolic.Analysis.isBounded_euclideanBall L) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inr hp2))
      (hbc.trans hS) 0 (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS) := by
    intro S hS
    have hfg : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f' (y.1,y.2.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S] fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (y.1,y.2.val) := by
      apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (P := fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f' y = PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y)).2
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      exact ae_restrict_of_ae hF.symm
    exact PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.congr_density_ae
      (f := fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f' (y.1,y.2.val))
      (g := fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (y.1,y.2.val)) (hsol S hS) hfg
  have ⟨hcompactInter,hFinter,hIntegralInter⟩ := PParabolic.Capacity.Internal.Necessity.source_restriction_support_intersection K hK f
  have hIntegralF : (∫ y, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y ∂volume) = ∫ y in K, f y ∂volume := by
    rw [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,integral_indicator hK.isClosed.measurableSet]
  simp only [← hρ] at hνloc hνreg hνsupp hsource hmass
  rw [← hIntegral] at hmass hcap
  let K' := K ∩ tsupport f
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder L b
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioi
  have hK'Ω : K' ⊆ Ω := fun y hy => ⟨(hKQ hy.1).1,(hKQ hy.1).2.1⟩
  have hfK' : ∀ᵐ y ∂((volume.prod volume).restrict K'), 0 ≤ f y ∧ f y ≤ M :=
    ae_restrict_of_ae hf
  let : IsFiniteMeasure ((volume.prod volume).restrict K') :=
    isFiniteMeasure_restrict.mpr hcompactInter.measure_lt_top.ne
  have hfBound : ∀ᵐ y ∂((volume.prod volume).restrict K'), |f y| ≤ M := by
    filter_upwards [hfK'] with y hy
    exact abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
  have hfMem : MemLp f (⊤ : ℝ≥0∞) ((volume.prod volume).restrict K') :=
    MemLp.of_bound (hfm.mono_measure Measure.restrict_le_self) M hfBound
  have hfInt : IntegrableOn f K' volume := by
    have h := (hfMem.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ ⊤)).integrable le_rfl
    change Integrable f (volume.restrict K')
    rw [Measure.volume_eq_prod]
    exact h
  have hfNonneg : ∀ᵐ y ∂volume.restrict K', 0 ≤ f y := by
    simpa only [Measure.volume_eq_prod] using hfK'.mono (fun _ hy => hy.1)
  have hden := PParabolic.Capacity.Internal.Necessity.source_restricted_density_measure_source Ω hΩ K' hcompactInter hK'Ω f hfInt hfNonneg
  dsimp only at hden
  rw [hFinter] at hden
  have hsuppInter := hden.2.2.2.1
  have hmassInter := hden.2.2.2.2.2.1
  rw [hIntegralInter] at hmassInter
  let d' : PParabolic.CapacityDatum n := ⟨L,b,c,a,K',hL,hbc,ha,hcompactInter,inter_subset_left.trans hKQ⟩
  let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
    (volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y)))
  obtain ⟨μ,_hl,_hr,_hrep,_hsupp,_hmem,hupper,_hsup,_heq,_hid,_hidreal,hcapμ,_hSup,_hreal,_hrealSet,hfin,_hfinreal⟩ :=
    PParabolic.Capacity.Internal.Capacity.compactCapacity_height_source_consistency hn p (Or.inr hp2) d'
  have hle : ν (Subtype.val ⁻¹' K') ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d' := by
    rw [hcapμ]
    apply hupper ν
    exact ⟨hνloc,hνreg,hsuppInter,w,H,hbound,hlocal,hH,hsource,hinit,htrace⟩
  have hrealInter : (∫ y in K, f y ∂volume) ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d').toReal := by
    have hnonneg : 0 ≤ ∫ y in K, f y ∂volume := by
      rw [← hIntegralInter]
      exact integral_nonneg_of_ae hfNonneg
    change ν (Subtype.val ⁻¹' K') = ENNReal.ofReal (∫ y in K, f y ∂volume) at hmassInter
    have hm := ENNReal.toReal_mono hfin.ne hle
    rw [hmassInter, ENNReal.toReal_ofReal hnonneg] at hm
    exact hm
  exact ⟨L,b,c,hL,hbc,hKQ,hbb₀,hzeroB,hfOriginalSlab,hcompactInter,hFinter,hIntegralInter,hIntegralF,
    hνloc,hνreg,hνsupp,hsuppInter,⟨w,H,vS,hsol',hcmp,hpost,hshare,hbound,hlocal,hH,hsource,hinit,htrace⟩,
    hmass,hmassInter,hrealInter,hcap⟩
end Wiener.Necessity
end

section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.Capacity
open Wiener.Replacement Wiener.LocalEnergy.Weak.Trace
open scoped Topology ENNReal
namespace Wiener.Necessity
/-- The original whole-space source and energy path provide the finite-ball
data required for the stabilized whole-space capacity inequality. -/
private theorem whole_space_bounded_density_stabilized {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (capWS : ℝ → Set (PParabolic.Space n × ℝ) → ℝ≥0∞)
    (hWS1 : ∀ (R b t₂ a : ℝ) (_hR : 0 < R) (ha : 0 < a),
      ∃ L₀ : ℝ,
        ∀ (K : Set (PParabolic.Space n × ℝ)) (t₁ : ℝ) (hK : IsCompact K)
          (_hKslab : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
          (L c : ℝ) (_hL₀L : L₀ ≤ L) (_ht₂c : t₂ < c)
          (hL : 0 < L) (hbc : b < c) (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c),
          let d : PParabolic.CapacityDatum n := ⟨L,b,c,a,K,hL,hbc,ha,hK,hKQ⟩
          capWS a K = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d ∧
          (∀ (c' : ℝ) (hbc' : b < c') (_ht₂c' : t₂ < c')
            (hKQ' : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c'),
            PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d =
              PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
                ⟨L,b,c',a,K,hL,hbc',ha,hK,hKQ'⟩) ∧
          (let P : PParabolic.Space n × ℝ → ℝ := fun z =>
            (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
          ∃ μ : Measure (PParabolic.Capacity.continuation d),
            IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
            (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) P G ∧
              ∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
                Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G η.val)
                  (volume.restrict (PParabolic.Capacity.continuation d)) ∧
                (∫ z in PParabolic.Capacity.continuation d,
                  PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G η.val z) =
                  ∫ z : PParabolic.Capacity.continuation d, η.val z.val ∂μ) ∧
            μ.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ K}))
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (S₀ : Set (PParabolic.Space n × ℝ)) (hS₀ : IsCompact S₀)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ U G)
    (he : ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G)
    (hfm : Measurable f) (hfc : HasCompactSupport f) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ᵐ y ∂(volume.prod volume), 0 ≤ f y ∧ f y ≤ M)
    (P : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))))
    (hP : ∀ᵐ t ∂volume, (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,t))
    (a : ℝ) (ha : 0 < a) (hU : ∀ᵐ y ∂(volume.prod volume), 0 ≤ U y ∧ U y ≤ a)
    (b₀ : ℝ) (hzero : ∀ t < b₀, P t = 0) :
    ∃ (L b c : ℝ) (hL : 0 < L) (hbc : b < c)
      (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c),
      b < b₀ ∧ (∀ t < b, P t = 0) ∧
      tsupport f ⊆ PParabolic.euclideanBall L ×ˢ Ioo b c ∧
      S₀ ⊆ PParabolic.euclideanBall L ×ˢ Ioo b c ∧
      IsCompact (K ∩ tsupport f) ∧
      PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity (K ∩ tsupport f) f = PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f ∧
      (∫ y in K ∩ tsupport f, f y ∂volume) = (∫ y in K, f y ∂volume) ∧
      (∫ y, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y ∂volume) = (∫ y in K, f y ∂volume) ∧
      let dcap : PParabolic.CapacityDatum n := ⟨L,b,c,a,K,hL,hbc,ha,hK,hKQ⟩
      let Ω := PParabolic.Capacity.continuation dcap
      let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
        (volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y)))
      IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      ν.support ⊆ {y : Ω | y.val ∈ K} ∧
      (∃ w : PParabolic.Space n × ℝ → ℝ, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        ∃ vS : ∀ S : ℝ, c < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S,
        (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inr hp2)) (hbc.trans hS) 0
          (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS)) ∧
        (∀ S hS, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
          0 ≤ vS S hS t x ∧ vS S hS t x ≤ P t.val x ∧ P t.val x ≤ a) ∧
        (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inr hp2)) hS
          (vS S hS ⟨c,hbc.le,hS.le⟩) (fun _ _ _ => 0) (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath (vS S hS) hbc.le le_rfl)) ∧
        (∀ S hS, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (vS S hS).interior t) ∧
        (∀ y : Ω, 0 ≤ w y.val ∧ w y.val ≤ a) ∧
        PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω w ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω w H ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val) (volume.restrict Ω) ∧
          Integrable (fun y : Ω => φ.val y.val) ν ∧
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val y) = ∫ y : Ω, φ.val y.val ∂ν) ∧
        Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 0) ∧
        (∀ T : ℝ, b < T → ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall L),
          MemLp z p.q (volume.restrict (Ioo b T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo b T),
            ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] fun x => w (x,t))) ∧
      ν (Subtype.val ⁻¹' K) = ENNReal.ofReal (∫ y in K, f y ∂volume) ∧
      (∫ y in K, f y ∂volume) ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) dcap).toReal ∧
      (∫ y in K, f y ∂volume) ≤ (capWS a K).toReal := by
  classical
  have hUnion : IsCompact ((K ∪ tsupport f) ∪ S₀) := (hK.union hfc.isCompact).union hS₀
  obtain ⟨R,b,t₁,t₂,hR,hbb₀,hbt₁,ht₁t₂,hUnionSlab⟩ :=
    PParabolic.Capacity.Internal.Necessity.compact_source_stabilization_slab ((K ∪ tsupport f) ∪ S₀) hUnion b₀
  have hKslab : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂ :=
    subset_union_left.trans (subset_union_left.trans hUnionSlab)
  obtain ⟨L₀,hstab⟩ := hWS1 R b t₂ a hR ha
  let L := max L₀ R + 1
  let c := t₂ + 1
  have hL₀L : L₀ ≤ L := by dsimp [L]; linarith [le_max_left L₀ R]
  have hRL : R < L := by dsimp [L]; linarith [le_max_right L₀ R]
  have hL : 0 < L := hR.trans hRL
  have ht₂c : t₂ < c := by dsimp [c]; linarith
  have hbc : b < c := hbt₁.trans (ht₁t₂.trans_lt ht₂c)
  have hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c := by
    intro y hy
    have hk := hKslab hy
    exact ⟨(show PParabolic.spatialLength y.1 < L from (show PParabolic.spatialLength y.1 < R from hk.1).trans hRL),
      hbt₁.trans_le hk.2.1, hk.2.2.trans_lt ht₂c⟩
  have hfSlab : tsupport f ⊆ PParabolic.euclideanBall L ×ˢ Ioo b c := by
    intro y hy
    have hk := hUnionSlab (Or.inl (Or.inr hy))
    exact ⟨(show PParabolic.spatialLength y.1 < L from (show PParabolic.spatialLength y.1 < R from hk.1).trans hRL),
      hbt₁.trans_le hk.2.1, hk.2.2.trans_lt ht₂c⟩
  have hS₀Slab : S₀ ⊆ PParabolic.euclideanBall L ×ˢ Ioo b c := by
    intro y hy
    have hk := hUnionSlab (Or.inr hy)
    exact ⟨(show PParabolic.spatialLength y.1 < L from (show PParabolic.spatialLength y.1 < R from hk.1).trans hRL),
      hbt₁.trans_le hk.2.1, hk.2.2.trans_lt ht₂c⟩
  have hRclosure : closure (PParabolic.euclideanBall (n := n) L) ⊆ PParabolic.euclideanBall (L+1) := by
    have hlencont : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    have hclosed : IsClosed {x : PParabolic.Space n | PParabolic.spatialLength x ≤ L} := isClosed_Iic.preimage hlencont
    have hcl : closure (PParabolic.euclideanBall (n := n) L) ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ L} := by
      apply closure_minimal
      · intro x hx; exact (show PParabolic.spatialLength x < L from hx).le
      · exact hclosed
    intro x hx
    change PParabolic.spatialLength x < L+1
    have hx' : PParabolic.spatialLength x ≤ L := hcl hx
    linarith
  have hbOuter : b-1 < b := by linarith
  have hcOuter : c < c+1 := by linarith
  have htime : b-1 < c+1 := by linarith
  let hp := PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inr hp2)
  obtain ⟨z,d,hfull,heq,hPB⟩ := PParabolic.Capacity.Internal.Necessity.whole_space_localized_bounded_source hn p hp U f G hE he
    hfm M hM hf P hP a hU (L+1) (b-1) (c+1) htime
  have hfOuter : ∀ᵐ y ∂(volume.prod volume),
      y ∈ PParabolic.euclideanBall (L+1) ×ˢ Ioo (b-1) (c+1) → 0 ≤ f y ∧ f y ≤ M :=
    hf.mono (fun _ hy _ => hy)
  have hcap := PParabolic.Capacity.Internal.Necessity.restricted_density_ae_height_capacity_use_source hn p (Or.inr hp2) (L+1) L (b-1) b c
    (c+1) M a hL hRclosure hbOuter hbc hcOuter hM ha K hK hKQ f
    hfm.aestronglyMeasurable hfOuter (PParabolic.Capacity.Internal.LocalEnergy.Weak.Trace.wholeSpaceRestrictPath P (PParabolic.euclideanBall (L+1)) (b-1) (c+1))
    z d hfull heq hPB
  have heqCap := (hstab K t₁ hK hKslab L c hL₀L ht₂c hL hbc hKQ).1
  dsimp only at hcap ⊢
  obtain ⟨hνloc,hνreg,hνsupp,⟨w,H,vS,hsol,hshare,hbound,hlocal,hH,hsource,hinit,htrace⟩,
      hmass,_hcaple,hreal⟩ := hcap
  have hcmp : ∀ S hS, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
      0 ≤ vS S hS t x ∧ vS S hS t x ≤ P t.val x ∧ P t.val x ≤ a := by
    intro S hS
    exact PParabolic.Capacity.Internal.Necessity.whole_space_restricted_solution_comparison hn p hp U f G hE he hfm M hM hf
      P hP a hU L b S hL (hbc.trans hS) K hK (vS S hS) (hsol S hS)
  have hFzero : ∀ x t, c ≤ t → PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t) = 0 := by
    intro x t ht
    have hnot : (x,t) ∉ K := by
      intro hk
      have htime := (hKQ hk).2.2
      linarith
    simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hnot]
  have hpost : ∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
      hp hS (vS S hS ⟨c,hbc.le,hS.le⟩) (fun _ _ _ => 0)
        (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath (vS S hS) hbc.le le_rfl) := by
    intro S hS
    exact (hsol S hS).homogeneous_continuation hbc.le hS hFzero
  obtain ⟨hcompactInter,hFinter,hIntegralInter⟩ := PParabolic.Capacity.Internal.Necessity.source_restriction_support_intersection K hK f
  have hIntegralF : (∫ y, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y ∂volume) = ∫ y in K, f y ∂volume := by
    rw [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,integral_indicator hK.isClosed.measurableSet]
  refine ⟨L,b,c,hL,hbc,hKQ,hbb₀,(fun t ht => hzero t (ht.trans hbb₀)),hfSlab,hS₀Slab,hcompactInter,hFinter,hIntegralInter,hIntegralF,
    hνloc,hνreg,hνsupp,⟨w,H,vS,hsol,hcmp,hpost,hshare,hbound,hlocal,hH,hsource,hinit,htrace⟩,
    hmass,hreal,?_⟩
  rw [heqCap]
  exact hreal
end Wiener.Necessity
end

section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.LocalEnergy.Weak Wiener.Capacity
open Wiener.Replacement Wiener.LocalEnergy.Weak.Trace
open scoped Topology ENNReal
namespace Wiener.Necessity

private theorem whole_space_bounded_density_stabilized_ae {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (capWS : ℝ → Set (PParabolic.Space n × ℝ) → ℝ≥0∞)
    (hWS1 : ∀ (R b t₂ a : ℝ) (_hR : 0 < R) (ha : 0 < a),
      ∃ L₀ : ℝ,
        ∀ (K : Set (PParabolic.Space n × ℝ)) (t₁ : ℝ) (hK : IsCompact K)
          (_hKslab : K ⊆ PParabolic.euclideanBall R ×ˢ Icc t₁ t₂)
          (L c : ℝ) (_hL₀L : L₀ ≤ L) (_ht₂c : t₂ < c)
          (hL : 0 < L) (hbc : b < c) (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c),
          let d : PParabolic.CapacityDatum n := ⟨L,b,c,a,K,hL,hbc,ha,hK,hKQ⟩
          capWS a K = PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d ∧
          (∀ (c' : ℝ) (hbc' : b < c') (_ht₂c' : t₂ < c')
            (hKQ' : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c'),
            PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d =
              PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
                ⟨L,b,c',a,K,hL,hbc',ha,hK,hKQ'⟩) ∧
          (let P : PParabolic.Space n × ℝ → ℝ := fun z =>
            (PParabolic.balayage p d.radius d.bottom (PParabolic.Capacity.obstacle d) z).toReal
          ∃ μ : Measure (PParabolic.Capacity.continuation d),
            IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
            (∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
              PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.Capacity.continuation d) P G ∧
              ∀ η : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Capacity.continuation d),
                Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G η.val)
                  (volume.restrict (PParabolic.Capacity.continuation d)) ∧
                (∫ z in PParabolic.Capacity.continuation d,
                  PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G η.val z) =
                  ∫ z : PParabolic.Capacity.continuation d, η.val z.val ∂μ) ∧
            μ.support ⊆ {z : PParabolic.Capacity.continuation d | z.val ∈ K}))
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (U f : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Set.univ U G)
    (he : ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f G)
    (hfm : AEStronglyMeasurable f (volume.prod volume)) (hfc : HasCompactSupport f) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ᵐ y ∂(volume.prod volume), 0 ≤ f y ∧ f y ≤ M)
    (P : C(ℝ, PParabolic.FunctionSpaces.ValueLp (Set.univ : Set (PParabolic.Space n))))
    (hP : ∀ᵐ t ∂volume, (P t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure Set.univ] fun x => U (x,t))
    (a : ℝ) (ha : 0 < a) (hU : ∀ᵐ y ∂(volume.prod volume), 0 ≤ U y ∧ U y ≤ a)
    (b₀ : ℝ) (hzero : ∀ t < b₀, P t = 0) :
    ∃ (L b c : ℝ) (hL : 0 < L) (hbc : b < c)
      (hKQ : K ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall L) b c),
      b < b₀ ∧ (∀ t < b, P t = 0) ∧
      tsupport f ⊆ PParabolic.euclideanBall L ×ˢ Ioo b c ∧
      IsCompact (K ∩ tsupport f) ∧
      PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity (K ∩ tsupport f) f = PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f ∧
      (∫ y in K ∩ tsupport f, f y ∂volume) = (∫ y in K, f y ∂volume) ∧
      (∫ y, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y ∂volume) = (∫ y in K, f y ∂volume) ∧
      let dcap : PParabolic.CapacityDatum n := ⟨L,b,c,a,K,hL,hbc,ha,hK,hKQ⟩
      let Ω := PParabolic.Capacity.continuation dcap
      let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
        (volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y)))
      IsLocallyFiniteMeasure ν ∧ Measure.Regular ν ∧
      ν.support ⊆ {y : Ω | y.val ∈ K} ∧
      ν.support ⊆ {y : Ω | y.val ∈ K ∩ tsupport f} ∧
      (∃ w : PParabolic.Space n × ℝ → ℝ, ∃ H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        ∃ vS : ∀ S : ℝ, c < S → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall L) b S,
        (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inr hp2)) (hbc.trans hS) 0
          (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS)) ∧
        (∀ S hS, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b S, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L),
          0 ≤ vS S hS t x ∧ vS S hS t x ≤ P t.val x ∧ P t.val x ≤ a) ∧
        (∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L) (PParabolic.Analysis.isBounded_euclideanBall L)
          (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inr hp2)) hS
          (vS S hS ⟨c,hbc.le,hS.le⟩) (fun _ _ _ => 0) (PParabolic.Equation.LocalEnergy.Weak.Trace.restrictPath (vS S hS) hbc.le le_rfl)) ∧
        (∀ S hS, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b S,
          (fun x => w (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] (vS S hS).interior t) ∧
        (∀ y : Ω, 0 ≤ w y.val ∧ w y.val ≤ a) ∧
        PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Ω w ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω w H ∧
        (∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω,
          Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val) (volume.restrict Ω) ∧
          Integrable (fun y : Ω => φ.val y.val) ν ∧
          (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p w H φ.val y) = ∫ y : Ω, φ.val y.val ∂ν) ∧
        Tendsto (fun t : ℝ => eLpNorm (fun x => w (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b c) (𝓝 0) ∧
        (∀ T : ℝ, b < T → ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p (PParabolic.Analysis.isOpen_euclideanBall L),
          MemLp z p.q (volume.restrict (Ioo b T)) ∧
          ∀ᵐ t ∂volume.restrict (Ioo b T),
            ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall L)] fun x => w (x,t))) ∧
      ν (Subtype.val ⁻¹' K) = ENNReal.ofReal (∫ y in K, f y ∂volume) ∧
      ν (Subtype.val ⁻¹' (K ∩ tsupport f)) = ENNReal.ofReal (∫ y in K, f y ∂volume) ∧
      (∫ y in K, f y ∂volume) ≤
        (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2)
          ⟨L,b,c,a,K ∩ tsupport f,hL,hbc,ha,hK.inter_right (isClosed_tsupport f),
            inter_subset_left.trans hKQ⟩).toReal ∧
      (∫ y in K, f y ∂volume) ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) dcap).toReal ∧
      (∫ y in K, f y ∂volume) ≤ (capWS a K).toReal := by
  classical
  let f' := (tsupport f).indicator (hfm.mk f)
  have hf'm : Measurable f' := hfm.measurable_mk.indicator (isClosed_tsupport f).measurableSet
  have hf'c : HasCompactSupport f' := by
    apply hfc.isCompact.of_isClosed_subset (isClosed_tsupport f')
    exact closure_minimal Set.support_indicator_subset (isClosed_tsupport f)
  have hfeq : f =ᵐ[volume.prod volume] f' := by
    filter_upwards [hfm.ae_eq_mk] with y hy
    by_cases hyS : y ∈ tsupport f
    · simpa [f',hyS] using hy
    · have hz : f y = 0 := image_eq_zero_of_notMem_tsupport hyS
      simp [f',hyS,hz]
  have hf' : ∀ᵐ y ∂(volume.prod volume), 0 ≤ f' y ∧ f' y ≤ M := by
    filter_upwards [hf,hfeq] with y hy heq
    rw [← heq]
    exact hy
  have he' : ∀ b T : ℝ, PParabolic.Capacity.Internal.LocalEnergy.Weak.SatisfiesRawForcedEquation p Set.univ b T U f' G := by
    intro b T φ
    have hmeas : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (Set.univ : Set (PParabolic.Space n)) b T ≤ volume.prod volume := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
      exact Measure.restrict_le_self
    have hfg : (fun y => f y * φ.val y) =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Set.univ b T]
        fun y => f' y * φ.val y := by
      filter_upwards [ae_mono hmeas hfeq] with y hy
      rw [hy]
    exact (he b T φ).trans (integral_congr_ae hfg)
  have hfeqVol : f =ᵐ[volume] f' := by simpa only [Measure.volume_eq_prod] using hfeq
  have hF : PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f =ᵐ[volume] PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f' := by
    filter_upwards [hfeqVol] with y hy
    by_cases hmem : y ∈ K <;> simp [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,hmem,hy]
  have hρ : volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y)) =
      volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f' y)) := by
    ext A hA
    rw [withDensity_apply _ hA,withDensity_apply _ hA]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae hF] with y hy
    rw [hy]
  have hIntegral : (∫ y in K, f y ∂volume) = ∫ y in K, f' y ∂volume :=
    integral_congr_ae (ae_restrict_of_ae hfeqVol)
  obtain ⟨L,b,c,hL,hbc,hKQ,hbb₀,hzeroB,_hfSlab,hfOriginalSlab,_hcompactInter,_hFinter,_hIntegralInter,_hIntegralF,
    hνloc,hνreg,hνsupp,⟨w,H,vS,hsol,hcmp,hpost,hshare,hbound,hlocal,hH,hsource,hinit,htrace⟩,
    hmass,hcap,hwhole⟩ := whole_space_bounded_density_stabilized hn p hp2 capWS hWS1 K hK (tsupport f) hfc.isCompact U f' G
      hE he' hf'm hf'c M hM hf' P hP a ha hU b₀ hzero
  have hsol' : ∀ S hS, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall L)
      (PParabolic.Analysis.isBounded_euclideanBall L) (PParabolic.Capacity.Necessity.restriction_exponent_lower hn p (Or.inr hp2))
      (hbc.trans hS) 0 (fun x t _ => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (x,t.val)) (vS S hS) := by
    intro S hS
    have hfg : (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b S => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f' (y.1,y.2.val)) =ᵐ[
        PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall L) b S] fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (y.1,y.2.val) := by
      apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff (P := fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f' y = PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y)).2
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      exact ae_restrict_of_ae hF.symm
    exact PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution.congr_density_ae
      (f := fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f' (y.1,y.2.val))
      (g := fun y => PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f (y.1,y.2.val)) (hsol S hS) hfg
  have ⟨hcompactInter,hFinter,hIntegralInter⟩ := PParabolic.Capacity.Internal.Necessity.source_restriction_support_intersection K hK f
  have hIntegralF : (∫ y, PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y ∂volume) = ∫ y in K, f y ∂volume := by
    rw [PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity,integral_indicator hK.isClosed.measurableSet]
  simp only [← hρ] at hνloc hνreg hνsupp hsource hmass
  rw [← hIntegral] at hmass hcap hwhole
  let K' := K ∩ tsupport f
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder L b
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall L).prod isOpen_Ioi
  have hK'Ω : K' ⊆ Ω := fun y hy => ⟨(hKQ hy.1).1,(hKQ hy.1).2.1⟩
  have hfK' : ∀ᵐ y ∂((volume.prod volume).restrict K'), 0 ≤ f y ∧ f y ≤ M :=
    ae_restrict_of_ae hf
  let : IsFiniteMeasure ((volume.prod volume).restrict K') :=
    isFiniteMeasure_restrict.mpr hcompactInter.measure_lt_top.ne
  have hfBound : ∀ᵐ y ∂((volume.prod volume).restrict K'), |f y| ≤ M := by
    filter_upwards [hfK'] with y hy
    exact abs_le.mpr ⟨by linarith [hy.1],hy.2⟩
  have hfMem : MemLp f (⊤ : ℝ≥0∞) ((volume.prod volume).restrict K') :=
    MemLp.of_bound (hfm.mono_measure Measure.restrict_le_self) M hfBound
  have hfInt : IntegrableOn f K' volume := by
    have h := (hfMem.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ ⊤)).integrable le_rfl
    change Integrable f (volume.restrict K')
    rw [Measure.volume_eq_prod]
    exact h
  have hfNonneg : ∀ᵐ y ∂volume.restrict K', 0 ≤ f y := by
    simpa only [Measure.volume_eq_prod] using hfK'.mono (fun _ hy => hy.1)
  have hden := PParabolic.Capacity.Internal.Necessity.source_restricted_density_measure_source Ω hΩ K' hcompactInter hK'Ω f hfInt hfNonneg
  dsimp only at hden
  rw [hFinter] at hden
  have hsuppInter := hden.2.2.2.1
  have hmassInter := hden.2.2.2.2.2.1
  rw [hIntegralInter] at hmassInter
  let d' : PParabolic.CapacityDatum n := ⟨L,b,c,a,K',hL,hbc,ha,hcompactInter,inter_subset_left.trans hKQ⟩
  let ν : Measure Ω := Measure.comap (Subtype.val : Ω → PParabolic.Space n × ℝ)
    (volume.withDensity (fun y => ENNReal.ofReal (PParabolic.Capacity.Internal.Necessity.sourceRestrictionDensity K f y)))
  obtain ⟨μ,_hl,_hr,_hrep,_hsupp,_hmem,hupper,_hsup,_heq,_hid,_hidreal,hcapμ,_hSup,_hreal,_hrealSet,hfin,_hfinreal⟩ :=
    PParabolic.Capacity.Internal.Capacity.compactCapacity_height_source_consistency hn p (Or.inr hp2) d'
  have hle : ν (Subtype.val ⁻¹' K') ≤ PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d' := by
    rw [hcapμ]
    apply hupper ν
    exact ⟨hνloc,hνreg,hsuppInter,w,H,hbound,hlocal,hH,hsource,hinit,htrace⟩
  have hrealInter : (∫ y in K, f y ∂volume) ≤ (PParabolic.Capacity.Internal.Legacy.Capacity.compactCapacity hn p (Or.inr hp2) d').toReal := by
    have hnonneg : 0 ≤ ∫ y in K, f y ∂volume := by
      rw [← hIntegralInter]
      exact integral_nonneg_of_ae hfNonneg
    change ν (Subtype.val ⁻¹' K') = ENNReal.ofReal (∫ y in K, f y ∂volume) at hmassInter
    have hm := ENNReal.toReal_mono hfin.ne hle
    rw [hmassInter, ENNReal.toReal_ofReal hnonneg] at hm
    exact hm
  exact ⟨L,b,c,hL,hbc,hKQ,hbb₀,hzeroB,hfOriginalSlab,hcompactInter,hFinter,hIntegralInter,hIntegralF,
    hνloc,hνreg,hνsupp,hsuppInter,⟨w,H,vS,hsol',hcmp,hpost,hshare,hbound,hlocal,hH,hsource,hinit,htrace⟩,
    hmass,hmassInter,hrealInter,hcap,hwhole⟩
end Wiener.Necessity
end
