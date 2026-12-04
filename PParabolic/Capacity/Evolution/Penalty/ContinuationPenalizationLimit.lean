/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.ReductionAndPenaltyConvergence
import PParabolic.Capacity.CompactReduction
import PParabolic.Supersolutions.ConstantFutureExtension
import PParabolic.Supersolutions.Comparison.IntrinsicTransport
import PParabolic.Supersolutions.Majorants
import PParabolic.Obstacle.Penalty.NecessityPositivePartContinuation
namespace Wiener
end Wiener
namespace Wiener.Evolution
end Wiener.Evolution
namespace Wiener.Evolution.Penalty
end Wiener.Evolution.Penalty

public section
noncomputable section
namespace Wiener.Evolution.Penalty
open Set MeasureTheory Filter Wiener Wiener.Evolution
open Wiener.Comparison Wiener.LocalEnergy.Scaling
open scoped Topology ENNReal

private theorem penalty_cylinder_order_of_sections {n : ℕ}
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

private theorem penalty_monotone_tendsto_sup (f : ℕ → ℝ) (hf : Monotone f)
    (hb : BddAbove (range f)) : Tendsto f atTop (𝓝 (sSup (range f))) := by
  apply tendsto_order.2
  constructor
  · intro c hc
    have hex : ∃ j, c < f j := by
      by_contra h
      have hh : sSup (range f) ≤ c := csSup_le (range_nonempty f) (by
        rintro y ⟨j,rfl⟩
        exact le_of_not_gt (fun hj => h ⟨j,hj⟩))
      exact not_lt_of_ge hh hc
    obtain ⟨j,hj⟩ := hex
    exact eventually_atTop.2 ⟨j, fun k hk => hj.trans_le (hf hk)⟩
  · intro c hc
    exact Eventually.of_forall fun j => (le_csSup hb ⟨j,rfl⟩).trans_lt hc

private theorem superparabolic_restrict_open_source {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (hV : IsOpen V) (hVU : V ⊆ U) :
    PParabolic.IsSuperparabolic p V v := by
  refine ⟨hv.1.mono hVU, fun z hz => hv.2.1 z (hVU hz), ?_, ?_⟩
  · intro z hz
    apply mem_closure_iff.mpr
    intro N hN hzN
    obtain ⟨y, hyNG⟩ := mem_closure_iff.mp (hv.2.2.1 (hVU hz))
      (N ∩ V) (hN.inter hV) ⟨hzN, hz⟩
    exact ⟨y, ⟨hyNG.1.1, ⟨hyNG.1.2, hyNG.2.2⟩⟩⟩
  · intro a b s t hab hst hbox h hc hp hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hc hp hbd z hz

private theorem constant_future_extension_subparabolic_source {n : ℕ} (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (hΘ : IsOpen Θ)
    (v : PParabolic.Space n × ℝ → EReal) (m M : ℝ)
    (hv : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) v)
    (hb : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ, (m : EReal) ≤ v z ∧ v z ≤ (M : EReal)) :
    PParabolic.IsSubparabolic p Θ (PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ v m) := by
  have hstruct := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_negative_lsc_and_finite p Θ hΘ v m M hv hb
  have husc := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_usc p Θ hΘ v m M hv hb
  have hbounds := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_bounds Θ hΘ v m M hb
  refine ⟨hstruct.1, hstruct.2.1, hstruct.2.2, ?_⟩
  intro a b s t hab hst hbox h hc hp hbd
  by_cases ht : t < 0
  · exact PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_negative_box p Θ v m hv a b s t hab hst
      ht hbox h hc hp hbd
  · by_cases hs : 0 ≤ s
    · exact PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_future_box p Θ hΘ v m M hb a b s t hst hs
        hbox h hc hp hbd
    · exact PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_compare_crossing_box p Θ hΘ v m M hv hb a b s t hab
        (lt_of_not_ge hs) (le_of_not_gt ht) hbox h hc hp hbd

private theorem finite_majorant_extend_to_continuation {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b T a : ℝ) (ha : 0 ≤ a)
    (v : PParabolic.Space n × ℝ → EReal)
    (hv : PParabolic.IsSuperparabolic p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) v)
    (hbound : ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
      0 ≤ v z ∧ v z ≤ (a : EReal)) :
    ∃ V : PParabolic.Space n × ℝ → EReal,
      PParabolic.IsSuperparabolic p (PParabolic.Analysis.Comparison.continuationCylinder R b) V ∧
      (∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T, V z = v z) ∧
      (∀ z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, 0 ≤ V z) := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let Θ : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R (b-T)
  let τ : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) T 1
      (1 ^ (2-p.val) * 1 ^ p.val)
  let τi : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (z.1,z.2-T)
  have hscale : (1:ℝ)^(2-p.val) * (1:ℝ)^p.val = 1 := by simp
  have hτ (z : PParabolic.Space n × ℝ) : τ z = (z.1,T+z.2) := by
    rcases z with ⟨x,t⟩
    simp [τ, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime]
  have hτiτ (z : PParabolic.Space n × ℝ) : τi (τ z) = z := by
    rcases z with ⟨x,t⟩
    simp only [hτ, τi]
    congr 1
    ring
  have hττi (z : PParabolic.Space n × ℝ) : τ (τi z) = z := by
    rcases z with ⟨x,t⟩
    rw [hτ]
    simp [τi]
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hΘ : IsOpen Θ := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hpreQ : τ ⁻¹' Q = PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ := by
    ext z
    rw [Set.mem_preimage]
    rw [hτ z]
    simp only [Q, Θ, PParabolic.spaceTimeCylinder, PParabolic.Analysis.Comparison.continuationCylinder, PParabolic.Supersolutions.Internal.Comparison.negativeTimePart,
      Set.mem_prod, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi]
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx,hbt,htT⟩
      exact ⟨⟨hx, by linarith⟩, by linarith⟩
    · rintro ⟨⟨hx,hbt⟩,htT⟩
      exact ⟨hx, by linarith, by linarith⟩
  have hpreΩ : τ ⁻¹' Ω = Θ := by
    ext z
    rw [Set.mem_preimage]
    rw [hτ z]
    simp only [Ω, Θ, PParabolic.Analysis.Comparison.continuationCylinder, Set.mem_prod, Set.mem_Ioi]
    constructor <;> rintro ⟨hx,hbt⟩ <;> exact ⟨hx, by linarith⟩
  have hvShift0 :=
    (PParabolic.Supersolutions.Internal.Comparison.intrinsic_superparabolic_transport_source hn p hp Q hQ 1 1 T
      (by norm_num) (by norm_num) v).mp hv
  have hvShift : PParabolic.IsSuperparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) (fun z => v (τ z)) := by
    rw [hpreQ] at hvShift0
    simpa [τ, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime] using hvShift0
  let vs : PParabolic.Space n × ℝ → EReal := fun z => -v (τ z)
  have hvSub : PParabolic.IsSubparabolic p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) vs := by
    simpa [PParabolic.IsSubparabolic, vs] using
      (PParabolic.isSuperparabolic_iff_isSubparabolic_neg p (PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ) (fun z => v (τ z))).mp hvShift
  have hbShift : ∀ z ∈ PParabolic.Supersolutions.Internal.Comparison.negativeTimePart Θ,
      (-a : EReal) ≤ vs z ∧ vs z ≤ 0 := by
    intro z hz
    have hzQ : τ z ∈ Q := by
      have hzpre : z ∈ τ ⁻¹' Q := by rw [hpreQ]; exact hz
      exact Set.mem_preimage.mp hzpre
    have hbv := hbound (τ z) hzQ
    constructor
    · exact EReal.neg_le_neg_iff.mpr hbv.2
    · change -v (τ z) ≤ (0 : EReal)
      simpa only [neg_zero] using EReal.neg_le_neg_iff.mpr hbv.1
  let vf : PParabolic.Space n × ℝ → EReal := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension Θ vs (-a)
  have hvfSub : PParabolic.IsSubparabolic p Θ vf :=
    constant_future_extension_subparabolic_source p Θ hΘ vs (-a) 0 hvSub hbShift
  have hvfSuper : PParabolic.IsSuperparabolic p Θ (fun z => -vf z) := by
    apply (PParabolic.isSuperparabolic_iff_isSubparabolic_neg p Θ (fun z => -vf z)).2
    simpa using hvfSub
  let V : PParabolic.Space n × ℝ → EReal := fun z => -vf (τi z)
  have hVShift : PParabolic.IsSuperparabolic p (τ ⁻¹' Ω)
      (fun z => ((1⁻¹ : ℝ) : EReal) * V (τ z)) := by
    rw [hpreΩ]
    simpa [V, hτiτ] using hvfSuper
  have hVSuper : PParabolic.IsSuperparabolic p Ω V :=
    (PParabolic.Supersolutions.Internal.Comparison.intrinsic_superparabolic_transport_source hn p hp Ω hΩ 1 1 T
      (by norm_num) (by norm_num) V).mpr hVShift
  have hVQ : ∀ z ∈ Q, V z = v z := by
    intro z hz
    have ht : (τi z).2 < 0 := by
      change z.2-T < 0
      linarith [hz.2.2]
    dsimp [V, vf, vs]
    rw [PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension, if_pos ht]
    rw [hττi]
    simp only [neg_neg]
  have hVnonneg : ∀ z ∈ Ω, 0 ≤ V z := by
    intro z hz
    have hzΘ : τi z ∈ Θ := by
      rw [← hpreΩ]
      change τ (τi z) ∈ Ω
      rw [hττi]
      exact hz
    have hbvf := PParabolic.Supersolutions.Internal.Comparison.constantFutureExtension_bounds Θ hΘ vs (-a) 0 hbShift (τi z) hzΘ
    have hle0 : vf (τi z) ≤ (0:EReal) := by
      dsimp [vf] at hbvf ⊢
      simpa [max_eq_right (show -a ≤ 0 by linarith)] using hbvf.2
    dsimp [V]
    simpa using EReal.neg_le_neg_iff.mpr hle0
  exact ⟨V,hVSuper,hVQ,hVnonneg⟩

private theorem continuation_reduction_eq_finite_horizon {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b T a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) :
    ∀ z ∈ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T,
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T) ψ z =
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ z := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hQ : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hΩ : IsOpen Ω := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hQΩ : Q ⊆ Ω := by
    intro z hz
    exact ⟨hz.1,hz.2.1⟩
  have hΩQ (w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ) :
      PParabolic.IsSuperparabolic p Q w.val ∧ ∀ z ∈ Q, 0 ≤ w.val z ∧ (ψ z : EReal) ≤ w.val z := by
    refine ⟨superparabolic_restrict_open_source w.property.1 hQ hQΩ, ?_⟩
    intro z hz
    exact w.property.2 z (hQΩ hz)
  have hQleΩ (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z := by
    change (⨅ w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, w.val z) ≤ _
    apply le_iInf
    intro w
    exact iInf_le_of_le ⟨w.val,hΩQ w⟩ le_rfl
  have hΩleQ (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ z ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z := by
    change (⨅ w : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ, w.val z) ≤ _
    apply le_iInf
    intro w
    let v : PParabolic.Space n × ℝ → EReal := fun y => min (w.val y) (a : EReal)
    have hv : PParabolic.IsSuperparabolic p Q v := by
      exact w.property.1.min (PParabolic.IsSuperparabolic.const p Q hQ a)
    have hbound : ∀ y ∈ Q, 0 ≤ v y ∧ v y ≤ (a:EReal) := by
      intro y hy
      have hw := w.property.2 y hy
      refine ⟨le_min hw.1 (EReal.coe_nonneg.mpr ha), min_le_right _ _⟩
    have hmajor : ∀ y ∈ Q, (ψ y : EReal) ≤ v y := by
      intro y hy
      have hw := w.property.2 y hy
      exact le_min hw.2 (EReal.coe_le_coe_iff.mpr (hbψ y).2)
    obtain ⟨V,hV,hVQ,hVnonneg⟩ :=
      finite_majorant_extend_to_continuation hn p hp R b T a ha v hv hbound
    have hVmajor : ∀ y ∈ Ω, 0 ≤ V y ∧ (ψ y : EReal) ≤ V y := by
      intro y hy
      have hnonneg := hVnonneg y hy
      by_cases hyQ : y ∈ Q
      · rw [hVQ y hyQ]
        exact ⟨hbound y hyQ |>.1,hmajor y hyQ⟩
      · have hyts : y ∉ tsupport ψ := fun h => hyQ (hsψ h)
        have hzero : ψ y = 0 := image_eq_zero_of_notMem_tsupport hyts
        rw [hzero]
        exact ⟨hnonneg, hnonneg⟩
    have hVmem : V ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Ω ψ := ⟨hV,hVmajor⟩
    calc
      _ ≤ V z := iInf_le_of_le ⟨V,hVmem⟩ le_rfl
      _ = v z := hVQ z hz
      _ ≤ w.val z := min_le_left _ _
  intro z hz
  exact le_antisymm (hQleΩ z hz) (hΩleQ z hz)

private theorem ballInfimum_eq_of_eq_on_ball {n : ℕ}
    (f g : PParabolic.Space n × ℝ → EReal) (z : PParabolic.Space n × ℝ) (r : ℝ)
    (hfg : ∀ y ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r, f y = g y) :
    PParabolic.Analysis.Internal.Comparison.ballInfimum f z r = PParabolic.Analysis.Internal.Comparison.ballInfimum g z r := by
  apply le_antisymm <;> apply le_iInf
  · intro y
    calc
      PParabolic.Analysis.Internal.Comparison.ballInfimum f z r ≤ f y.val := iInf_le_of_le y le_rfl
      _ = g y.val := hfg y.val y.property
  · intro y
    calc
      PParabolic.Analysis.Internal.Comparison.ballInfimum g z r ≤ g y.val := iInf_le_of_le y le_rfl
      _ = f y.val := (hfg y.val y.property).symm

private theorem ballInfimum_le_of_ball_subset {n : ℕ}
    (f g : PParabolic.Space n × ℝ → EReal) (z : PParabolic.Space n × ℝ) (r s : ℝ)
    (hrs : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z s)
    (hfg : ∀ y ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r, f y = g y) :
    PParabolic.Analysis.Internal.Comparison.ballInfimum f z s ≤ PParabolic.Analysis.Internal.Comparison.ballInfimum g z r := by
  apply le_iInf
  intro y
  calc
    PParabolic.Analysis.Internal.Comparison.ballInfimum f z s ≤ f y.val :=
      iInf_le_of_le ⟨y.val,hrs y.property⟩ le_rfl
    _ = g y.val := hfg y.val y.property

private theorem continuation_regularization_eq_finite_horizon {n : ℕ}
    (Q Ω : Set (PParabolic.Space n × ℝ)) (hQ : IsOpen Q) (_hΩ : IsOpen Ω) (hQΩ : Q ⊆ Ω)
    (f g : PParabolic.Space n × ℝ → EReal) (heq : ∀ y ∈ Q, f y = g y)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
    PParabolic.Analysis.Comparison.lowerRegularization Q g z = PParabolic.Analysis.Comparison.lowerRegularization Ω f z := by
  apply le_antisymm
  · unfold PParabolic.Analysis.Comparison.lowerRegularization
    apply iSup_le
    intro r
    have hball : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r.val ⊆ Ω := r.property.2.trans hQΩ
    refine le_iSup_of_le ⟨r.val,r.property.1,hball⟩ ?_
    simpa only [Subtype.coe_mk] using
      (ballInfimum_eq_of_eq_on_ball g f z r.val
        (fun y hy => (heq y (r.property.2 hy)).symm)).le
  · unfold PParabolic.Analysis.Comparison.lowerRegularization
    apply iSup_le
    intro r
    have hVopen : IsOpen (Q ∩ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r.val) :=
      hQ.inter (PParabolic.Analysis.Internal.Comparison.isOpen_spaceTimeBall z r.val)
    have hzV : z ∈ Q ∩ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r.val :=
      ⟨hz,PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z r.property.1⟩
    obtain ⟨s,hs,hsub⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small z (hVopen.mem_nhds hzV)
    let rs : {r : ℝ // 0 < r ∧ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ Q} :=
      ⟨s,hs,hsub.trans Set.inter_subset_left⟩
    have hsmall : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z s ⊆ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r.val :=
      hsub.trans Set.inter_subset_right
    refine le_trans (ballInfimum_le_of_ball_subset f g z s r.val hsmall
      (fun y hy => heq y (rs.property.2 hy))) ?_
    exact le_iSup_of_le rs le_rfl

/-- Measure convergence for the global continuation penalty family at each
continuous parameter. -/
theorem _root_.PParabolic.Capacity.Internal.Evolution.Penalty.suff_penalization_continuation_e8_use_application {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b c a : ℝ) (hR : 0 < R) (hbc : b < c) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : Continuous ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b c)
    (hbψ : ∀ z, 0 ≤ ψ z ∧ ψ z ≤ a) :
    ∃ hpSmall : 2*(n:ℝ)/((n:ℝ)+2) < p.val,
    ∃ paths : ℕ → PParabolic.Obstacle.Evolution.Penalty.PenaltyHorizonFamily n R b,
      (∀ N T (hT : b < T), PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hpSmall hT 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) (paths N T hT)) ∧
      ∀ T : ℝ, (hcT : c < T) →
        let Q := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
        ∃ (U : PParabolic.Space n × ℝ → ℝ)
          (v : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
          (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (ν : ℕ → Measure Q) (μ : Measure Q),
          (∀ z ∈ Q, PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z = (U z : EReal) ∧
            PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ) z = (U z : EReal)) ∧
          (∀ z ∈ Q, PParabolic.balayage p R b ψ z = (U z : EReal)) ∧
          (∀ j, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
            (PParabolic.Analysis.isBounded_euclideanBall R) hpSmall (lt_trans hbc hcT) 0
            (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty (j+1) ψ) (paths (j+1) T (lt_trans hbc hcT)) ) ∧
          (∀ j, PParabolic.IsWeakSupersolutionWith p Q (v j) (G j)) ∧
          (∀ j, ∀ᵐ z ∂volume.restrict Q, 0 ≤ v j z ∧ v j z ≤ a) ∧
          (∀ᵐ z ∂volume.restrict Q, Monotone (fun j => v j z)) ∧
          (∀ᵐ z ∂volume.restrict Q, Tendsto (fun j => v j z) atTop (𝓝 (U z))) ∧
          (∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
              ((paths (j+1) T (lt_trans hbc hcT)).interior t : PParabolic.Space n → ℝ)) ∧
          PParabolic.IsWeakSupersolutionWith p Q
            (fun z => sSup (Set.range (fun j => v j z))) H ∧
          (∀ᵐ z ∂volume.restrict Q,
            sSup (Set.range (fun j => v j z)) = U z) ∧
          PParabolic.IsWeakSupersolutionWith p Q U H ∧
          IsLocallyFiniteMeasure μ ∧ Measure.Regular μ ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ) (volume.restrict Q) ∧
            Integrable (fun z : Q => φ.val z.val) μ ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p U H φ z ∂volume.restrict Q) =
              ∫ z : Q, φ.val z.val ∂μ) ∧
          (∀ j, IsLocallyFiniteMeasure (ν j) ∧ Measure.Regular (ν j)) ∧
          (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ)
              (volume.restrict Q) ∧
            Integrable (fun z : Q => φ.val z.val) (ν j) ∧
            (∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (v j) (G j) φ z
              ∂volume.restrict Q) = ∫ z : Q, φ.val z.val ∂ν j) ∧
          (∀ j, ∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            (∫ y, ((j+1:ℕ):ℝ) * max (ψ y-max (v j y) 0) 0 * φ.val y
              ∂volume.restrict Q) = ∫ z : Q, φ.val z.val ∂ν j) ∧
          (∀ j, (ν j).support ⊆ {z : Q | z.val ∈ tsupport ψ}) ∧
          μ.support ⊆ {z : Q | z.val ∈ tsupport ψ} ∧
          (∀ φ : PParabolic.Analysis.smoothTestSubmodule Q,
            Tendsto (fun j => ∫ z : Q, φ.val z.val ∂ν j) atTop
              (𝓝 (∫ z : Q, φ.val z.val ∂μ))) := by
  classical
  dsimp only
  let Ω : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hpc : 2*(n:ℝ)/((n:ℝ)+1) < p.val := by
    rcases hp with ⟨hpc,_⟩ | hp2
    · exact hpc
    · have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hd : 0 < (n:ℝ)+1 := by positivity
      have hf : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
        apply (div_lt_iff₀ hd).2
        nlinarith
      exact hf.trans hp2
  obtain ⟨hpSmall,paths,_U,hpaths,huniq,_hcompat,_hglobal,hpathBounds,
      _hprefix,_hoff,hpathOrder,_hpen⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_necessity_positive_part_continuation n hn p hpc R hR b c hbc a ha
      ψ hψ hcψ hsψ hbψ
  refine ⟨hpSmall,paths,hpaths,?_⟩
  intro T hcT
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.spaceTimeCylinder (PParabolic.euclideanBall R) b T
  have hT : b < T := hbc.trans hcT
  have hsψT : tsupport ψ ⊆ Q := by
    intro z hz
    have hz' := hsψ hz
    exact ⟨hz'.1,hz'.2.1,hz'.2.2.trans hcT⟩
  obtain ⟨U,_hUcont,_hEnvelope,_hEnvelopeReduction,hReduction,hRest⟩ :=
    PParabolic.Capacity.Internal.Evolution.Penalty.continuous_penalty_e8_source_identification hn p hp R b c a T hR hbc ha
      hT hcT ψ hψ hcψ hsψ hbψ
  rcases hRest with ⟨_hpSmall,localPaths,v,G,H,ν,μ,hlocalPaths,hraw,hshare,hsource,
      hRawLimit,hLU,hRawU,hμloc,hμreg,hμrep,hνreg,hνrep,hνsupp,hμsupp,
      hνlim,_hMass⟩
  have hpath (j : ℕ) : localPaths j = paths (j+1) T hT :=
    huniq (j+1) T hT (localPaths j) (hlocalPaths j)
  have hsections (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R),
        0 ≤ v j (x,t.val) ∧ v j (x,t.val) ≤ a := by
    filter_upwards [hshare j] with t ht
    filter_upwards [ht,hpathBounds (j+1) T hT (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hb
    rw [hx,hpath j]
    exact hb
  have hbound (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, 0 ≤ v j z ∧ v j z ≤ a := by
    have hlo := Wiener.Evolution.Penalty.penalty_cylinder_order_of_sections (PParabolic.euclideanBall R) b T
      (fun _ => 0) (v j) aestronglyMeasurable_const ((hraw j).1.1)
      ((hsections j).mono fun _ hz => hz.mono fun _ hx => hx.1)
    have hhi := Wiener.Evolution.Penalty.penalty_cylinder_order_of_sections (PParabolic.euclideanBall R) b T
      (v j) (fun _ => a) ((hraw j).1.1) aestronglyMeasurable_const
      ((hsections j).mono fun _ hz => hz.mono fun _ hx => hx.2)
    exact hlo.and hhi
  have hadj (j : ℕ) : ∀ᵐ z ∂volume.restrict Q, v j z ≤ v (j+1) z := by
    apply Wiener.Evolution.Penalty.penalty_cylinder_order_of_sections (PParabolic.euclideanBall R) b T
      (v j) (v (j+1)) ((hraw j).1.1) ((hraw (j+1)).1.1)
    filter_upwards [hshare j,hshare (j+1)] with t hj hk
    filter_upwards [hj,hk,hpathOrder (j+1) T hT (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with x hx hy ho
    rw [hx,hy,hpath j,hpath (j+1)]
    exact ho
  have hmono : ∀ᵐ z ∂volume.restrict Q, Monotone (fun j => v j z) := by
    filter_upwards [ae_all_iff.mpr hadj] with z hz
    exact monotone_nat_of_le_succ hz
  have hlimSup : ∀ᵐ z ∂volume.restrict Q,
      Tendsto (fun j => v j z) atTop (𝓝 (sSup (Set.range (fun j => v j z)))) := by
    filter_upwards [hmono,ae_all_iff.mpr hbound] with z hm hz
    apply Wiener.Evolution.Penalty.penalty_monotone_tendsto_sup _ hm
    exact ⟨a,by rintro y ⟨j,rfl⟩; exact (hz j).2⟩
  have hlimU : ∀ᵐ z ∂volume.restrict Q, Tendsto (fun j => v j z) atTop (𝓝 (U z)) := by
    filter_upwards [hlimSup,hLU] with z hlim hz
    simpa [hz] using hlim
  have hredCont := Wiener.Evolution.Penalty.continuation_reduction_eq_finite_horizon hn p hp R b T a
    ha ψ hbψ hsψT
  have hregCont := Wiener.Evolution.Penalty.continuation_regularization_eq_finite_horizon Q Ω
    ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo) ((PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi)
    (fun z hz => ⟨hz.1,hz.2.1⟩)
    (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ)
    (fun z hz => (hredCont z hz).symm)
  have hpin (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      PParabolic.balayage p R b ψ z = (U z : EReal) := by
    change PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z = _
    calc
      PParabolic.Analysis.Comparison.lowerRegularization Ω (PParabolic.Supersolutions.Comparison.pointwiseReduction p Ω ψ) z =
          PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ) z := (hregCont z hz).symm
      _ = (U z : EReal) := (hReduction z hz).2
  have hshareGlobal (j : ℕ) : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => v j (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
        ((paths (j+1) T hT).interior t : PParabolic.Space n → ℝ) := by
    simpa only [hpath j] using hshare j
  refine ⟨U,v,G,H,ν,μ,?_,?_,?_,hraw,hbound,hmono,hlimU,hshareGlobal,
    hRawLimit,hLU,hRawU,hμloc,hμreg,hμrep,hνreg,hνrep,hsource,hνsupp,hμsupp,hνlim⟩
  · intro z hz
    exact hReduction z hz
  · intro z hz
    exact hpin z hz
  · intro j
    exact hpaths (j+1) T hT

end Wiener.Evolution.Penalty
end
