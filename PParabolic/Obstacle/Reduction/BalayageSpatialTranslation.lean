/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Obstacle.Capacity.SuperToWeak
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

private theorem superparabolic_translate_space_source {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → EReal)
    (hu : PParabolic.IsSuperparabolic p U u) (x0 : PParabolic.Space n) :
    PParabolic.IsSuperparabolic p ((fun z => ((x0, 0) : PParabolic.Space n × ℝ)+z) ⁻¹' U)
      (fun z => u (((x0, 0) : PParabolic.Space n × ℝ)+z)) := by
  let z0 : PParabolic.Space n × ℝ := (x0, 0)
  have hcancel (w : PParabolic.Space n × ℝ) : -z0 + (z0+w) = w := by abel
  let e := Homeomorph.addLeft z0
  let V := (fun z => z0+z) ⁻¹' U
  change PParabolic.IsSuperparabolic p V (fun z => u (z0+z))
  refine ⟨?_, fun z hz => hu.2.1 (z0+z) hz, ?_, ?_⟩
  · exact hu.1.comp e.continuous.continuousOn (fun _ hz => hz)
  · intro z hz
    have hz' : e z ∈ closure {w | w ∈ U ∧ u w ≠ ⊤} := hu.2.2.1 hz
    have hz'' : z ∈ e.symm '' closure {w | w ∈ U ∧ u w ≠ ⊤} := by
      exact ⟨e z, hz', e.symm_apply_apply z⟩
    rw [e.symm.image_closure] at hz''
    apply closure_mono _ hz''
    rintro y ⟨w, ⟨hwU, hwfinite⟩, rfl⟩
    have heq : z0 + e.symm w = w := e.apply_symm_apply w
    refine ⟨?_, ?_⟩
    · change z0 + e.symm w ∈ U
      rwa [heq]
    · change u (z0 + e.symm w) ≠ ⊤
      rwa [heq]
  · intro a b s t hab hst hbox h hc hp hbd z hz
    have himages := PParabolic.Obstacle.Internal.Comparison.spatial_translation_comparison_images_source x0 a b s t
    change e '' PParabolic.Analysis.Comparison.comparisonBox a b s t = PParabolic.Analysis.Comparison.comparisonBox (x0+a) (x0+b) s t ∧
      e '' PParabolic.Analysis.Comparison.comparisonBoundary a b s t = PParabolic.Analysis.Comparison.comparisonBoundary (x0+a) (x0+b) s t at himages
    have hcl : closure (PParabolic.Analysis.Comparison.comparisonBox (x0+a) (x0+b) s t) =
        e '' closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) := by
      rw [e.image_closure, himages.1]
    have hboxU : closure (PParabolic.Analysis.Comparison.comparisonBox (x0+a) (x0+b) s t) ⊆ U := by
      rw [hcl]
      rintro y ⟨w, hw, rfl⟩
      exact hbox hw
    have hpre : (fun y => (-z0)+y) ⁻¹' PParabolic.Analysis.Comparison.comparisonBox a b s t =
        PParabolic.Analysis.Comparison.comparisonBox (x0+a) (x0+b) s t := by
      rw [← himages.1]
      ext y
      constructor
      · intro hy
        refine ⟨-z0+y, hy, ?_⟩
        change z0+(-z0+y) = y
        exact add_neg_cancel_left z0 y
      · rintro ⟨w, hw, rfl⟩
        change -z0+(z0+w) ∈ PParabolic.Analysis.Comparison.comparisonBox a b s t
        simpa only [hcancel] using hw
    have hcont : ContinuousOn (fun y => h ((-z0)+y))
        (closure (PParabolic.Analysis.Comparison.comparisonBox (x0+a) (x0+b) s t)) := by
      apply hc.comp (by fun_prop)
      intro y hy
      rw [hcl] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      change -z0+(z0+w) ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)
      simpa only [hcancel] using hw
    have hpara : PParabolic.IsPParabolic p (PParabolic.Analysis.Comparison.comparisonBox (x0+a) (x0+b) s t)
        (fun y => h ((-z0)+y)) := by
      refine ⟨hcont.mono subset_closure, ?_⟩
      have hs := PParabolic.Obstacle.Internal.LocalEnergy.Weak.weak_solution_translate_source hp.2 (-z0)
      rw [hpre] at hs
      exact hs
    have hboundary : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary (x0+a) (x0+b) s t,
        (h ((-z0)+y) : EReal) ≤ u y := by
      intro y hy
      rw [← himages.2] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      change (h (-z0+(z0+w)) : EReal) ≤ u (z0+w)
      simpa only [hcancel] using hbd w hw
    have hab' : ∀ i, (x0+a) i < (x0+b) i := by
      intro i
      change x0 i + a i < x0 i + b i
      linarith only [hab i]
    have hez : e z ∈ PParabolic.Analysis.Comparison.comparisonBox (x0+a) (x0+b) s t := by
      rw [← himages.1]
      exact ⟨z, hz, rfl⟩
    have hresult := hu.2.2.2 (x0+a) (x0+b) s t hab' hst hboxU
      (fun y => h ((-z0)+y)) hcont hpara hboundary (e z) hez
    change (h (-z0+(z0+z)) : EReal) ≤ u (z0+z) at hresult
    simpa only [hcancel] using hresult

/-- Spatial translation transports the actual infimum over all majorants. -/
private theorem pointwiseReduction_translate_space_source {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (ψ : PParabolic.Space n × ℝ → ℝ) (x0 : PParabolic.Space n)
    (z : PParabolic.Space n × ℝ) :
    PParabolic.Supersolutions.Comparison.pointwiseReduction p ((fun y => ((x0,0) : PParabolic.Space n × ℝ)+y) ⁻¹' U)
      (fun y => ψ (((x0,0) : PParabolic.Space n × ℝ)+y)) z =
    PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ (((x0,0) : PParabolic.Space n × ℝ)+z) := by
  let z0 : PParabolic.Space n × ℝ := (x0,0)
  let V := (fun y => z0+y) ⁻¹' U
  have hback : ((fun y => (-z0)+y) ⁻¹' V) = U := by
    ext y
    change z0 + (-z0+y) ∈ U ↔ y ∈ U
    rw [add_neg_cancel_left]
  have hcancel (y : PParabolic.Space n × ℝ) : -z0+(z0+y)=y := by abel
  have hcancel' (y : PParabolic.Space n × ℝ) : z0+(-z0+y)=y := by abel
  change PParabolic.Supersolutions.Comparison.pointwiseReduction p V (fun y => ψ (z0+y)) z = PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ (z0+z)
  unfold PParabolic.Supersolutions.Comparison.pointwiseReduction
  apply le_antisymm
  · apply le_iInf
    intro v
    let w : PParabolic.Space n × ℝ → EReal := fun y => v.val (z0+y)
    have hw : w ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p V (fun y => ψ (z0+y)) := by
      refine ⟨superparabolic_translate_space_source p U v.val v.property.1 x0, ?_⟩
      intro y hy
      exact v.property.2 (z0+y) hy
    exact (iInf_le (fun u : PParabolic.Supersolutions.Comparison.pointwiseMajorants p V (fun y => ψ (z0+y)) => u.val z) ⟨w,hw⟩)
  · apply le_iInf
    intro w
    let v : PParabolic.Space n × ℝ → EReal := fun y => w.val (-z0+y)
    have hv : v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ := by
      constructor
      · have hh := superparabolic_translate_space_source p V w.val w.property.1 (-x0)
        have heq : ((-x0,0) : PParabolic.Space n × ℝ) = -z0 := by simp [z0]
        rw [heq] at hh
        change PParabolic.IsSuperparabolic p ((fun y => (-z0)+y) ⁻¹' V) v at hh
        rwa [hback] at hh
      · intro y hy
        have hyV : -z0+y ∈ V := by
          change z0+(-z0+y) ∈ U
          rwa [hcancel']
        have hh := w.property.2 (-z0+y) hyV
        change 0 ≤ v y ∧ (ψ (z0+(-z0+y)) : EReal) ≤ v y at hh
        simpa only [hcancel'] using hh
    have hh := iInf_le (fun u : PParabolic.Supersolutions.Comparison.pointwiseMajorants p U ψ => u.val (z0+z)) ⟨v,hv⟩
    simpa only [v,hcancel] using hh

/-- The lower regularization commutes with spatial translation on the open carrier. -/
private theorem lowerRegularization_translate_space_source {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → EReal) (x0 : PParabolic.Space n)
    (z : PParabolic.Space n × ℝ) (hz : ((x0,0) : PParabolic.Space n × ℝ)+z ∈ U) :
    PParabolic.Analysis.Comparison.lowerRegularization ((fun y => ((x0,0) : PParabolic.Space n × ℝ)+y) ⁻¹' U)
      (fun y => u (((x0,0) : PParabolic.Space n × ℝ)+y)) z =
    PParabolic.Analysis.Comparison.lowerRegularization U u (((x0,0) : PParabolic.Space n × ℝ)+z) := by
  let z0 : PParabolic.Space n × ℝ := (x0,0)
  let e := Homeomorph.addLeft z0
  let V := (fun y => z0+y) ⁻¹' U
  let v : PParabolic.Space n × ℝ → EReal := fun y => u (z0+y)
  have hV : IsOpen V := hU.preimage e.continuous
  have hUz : e z ∈ U := hz
  have hVz : z ∈ V := hz
  have hUenv := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope U hU u
  have hVenv := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope V hV v
  have hL : LowerSemicontinuousOn (fun y => PParabolic.Analysis.Comparison.lowerRegularization U u (e y)) V :=
    hUenv.1.comp e.continuous.continuousOn (fun _ hy => hy)
  have hA : PParabolic.Analysis.Comparison.lowerRegularization U u (e z) ≤ PParabolic.Analysis.Comparison.lowerRegularization V v z := by
    apply hVenv.2.2 _ hL _ z hVz
    intro y hy
    exact hUenv.2.1 (e y) hy
  have hL' : LowerSemicontinuousOn (fun y => PParabolic.Analysis.Comparison.lowerRegularization V v (e.symm y)) U := by
    apply hVenv.1.comp e.symm.continuous.continuousOn
    intro y hy
    change z0 + e.symm y ∈ U
    have heq : z0+e.symm y = y := e.apply_symm_apply y
    rwa [heq]
  have hB : PParabolic.Analysis.Comparison.lowerRegularization V v z ≤ PParabolic.Analysis.Comparison.lowerRegularization U u (e z) := by
    have hh := hUenv.2.2 (fun y => PParabolic.Analysis.Comparison.lowerRegularization V v (e.symm y)) hL' ?_ (e z) hUz
    · simpa using hh
    · intro y hy
      have hyV : e.symm y ∈ V := by
        change z0+e.symm y ∈ U
        have heq : z0+e.symm y = y := e.apply_symm_apply y
        rwa [heq]
      have hm := hVenv.2.1 (e.symm y) hyV
      change PParabolic.Analysis.Comparison.lowerRegularization V v (e.symm y) ≤ u (z0+e.symm y) at hm
      have heq : z0+e.symm y = y := e.apply_symm_apply y
      rwa [heq] at hm
  exact le_antisymm hB hA

/-- The literal reduction and its lower regularization commute with translation. -/
private theorem balayage_translate_space_source {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (ψ : PParabolic.Space n × ℝ → ℝ)
    (x0 : PParabolic.Space n) (z : PParabolic.Space n × ℝ)
    (hz : ((x0,0) : PParabolic.Space n × ℝ)+z ∈ U) :
    PParabolic.Analysis.Comparison.lowerRegularization ((fun y => ((x0,0) : PParabolic.Space n × ℝ)+y) ⁻¹' U)
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p ((fun y => ((x0,0) : PParabolic.Space n × ℝ)+y) ⁻¹' U)
        (fun y => ψ (((x0,0) : PParabolic.Space n × ℝ)+y))) z =
    PParabolic.Analysis.Comparison.lowerRegularization U (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ)
      (((x0,0) : PParabolic.Space n × ℝ)+z) := by
  have heq : PParabolic.Supersolutions.Comparison.pointwiseReduction p ((fun y => ((x0,0) : PParabolic.Space n × ℝ)+y) ⁻¹' U)
      (fun y => ψ (((x0,0) : PParabolic.Space n × ℝ)+y)) =
      (fun y => PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ (((x0,0) : PParabolic.Space n × ℝ)+y)) := by
    funext y
    exact pointwiseReduction_translate_space_source p U ψ x0 y
  rw [heq]
  exact lowerRegularization_translate_space_source U hU (PParabolic.Supersolutions.Comparison.pointwiseReduction p U ψ) x0 z hz

/-- A box obstacle and an arbitrary ball translate to the corresponding
centered potential. -/
theorem _root_.PParabolic.Obstacle.Internal.Comparison.box_obstacle_balayage_arbitrary_ball_translate {n : ℕ} (p : PParabolic.Exponent)
    (R b s T amp : ℝ) (center lo hi : PParabolic.Space n) (z : PParabolic.Space n × ℝ)
    (hz : z ∈ PParabolic.Analysis.Comparison.continuationCylinder R b) :
    PParabolic.balayage p R b
      ((Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i-center i) (hi i-center i)) ×ˢ Set.Icc s T).indicator (fun _ => amp)) z =
    PParabolic.Analysis.Comparison.lowerRegularization
      {y : PParabolic.Space n × ℝ | PParabolic.spatialLength (y.1-center) < R ∧ b < y.2}
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p
        {y : PParabolic.Space n × ℝ | PParabolic.spatialLength (y.1-center) < R ∧ b < y.2}
        ((Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ×ˢ Set.Icc s T).indicator (fun _ => amp)))
      (((center,0) : PParabolic.Space n × ℝ)+z) := by
  let U : Set (PParabolic.Space n × ℝ) := {y | PParabolic.spatialLength (y.1-center) < R ∧ b < y.2}
  let K : Set (PParabolic.Space n × ℝ) := (Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i))) ×ˢ Set.Icc s T
  let K' : Set (PParabolic.Space n × ℝ) := (Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i-center i) (hi i-center i))) ×ˢ Set.Icc s T
  have hU : IsOpen U := by
    change IsOpen ((fun y : PParabolic.Space n × ℝ => PParabolic.spatialLength (y.1-center)) ⁻¹' Set.Iio R ∩
      (fun y : PParabolic.Space n × ℝ => y.2) ⁻¹' Set.Ioi b)
    have hc : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
      simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using (PParabolic.HilbertVec.ofVecL n).continuous.norm
    exact (isOpen_Iio.preimage (hc.comp (continuous_fst.sub continuous_const))).inter
      (isOpen_Ioi.preimage continuous_snd)
  have hpre : ((fun y => ((center,0) : PParabolic.Space n × ℝ)+y) ⁻¹' U) = PParabolic.Analysis.Comparison.continuationCylinder R b := by
    ext y
    change (PParabolic.spatialLength ((center+y.1)-center) < R ∧ b < (0+y.2)) ↔
      (PParabolic.spatialLength y.1 < R ∧ b < y.2)
    have heq : center+y.1-center=y.1 := by abel
    simp [heq]
  have hK : ∀ y : PParabolic.Space n × ℝ, ((center,0) : PParabolic.Space n × ℝ)+y ∈ K ↔ y ∈ K' := by
    intro y
    simp only [K,K',Set.mem_prod,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_Icc,
      Prod.fst_add,Prod.snd_add,Pi.add_apply,zero_add]
    constructor <;> rintro ⟨hx,ht⟩ <;> refine ⟨?_,ht⟩ <;> intro i <;> have hi' := hx i <;> constructor <;> linarith [hi'.1,hi'.2]
  have hψ : (fun y => K.indicator (fun _ => amp) (((center,0) : PParabolic.Space n × ℝ)+y)) =
      K'.indicator (fun _ => amp) := by
    funext y
    by_cases hy : y ∈ K'
    · have hy' := (hK y).2 hy
      simp [Set.indicator_of_mem,hy,hy']
    · have hy' : ((center,0) : PParabolic.Space n × ℝ)+y ∉ K := fun h => hy ((hK y).1 h)
      simp [Set.indicator_of_notMem,hy,hy']
  have hzU : ((center,0) : PParabolic.Space n × ℝ)+z ∈ U := by
    change z ∈ ((fun y => ((center,0) : PParabolic.Space n × ℝ)+y) ⁻¹' U)
    rw [hpre]
    exact hz
  have heq := Wiener.Comparison.balayage_translate_space_source p U hU (K.indicator (fun _ => amp)) center z hzU
  rw [hpre,hψ] at heq
  exact heq

end Wiener.Comparison
end
