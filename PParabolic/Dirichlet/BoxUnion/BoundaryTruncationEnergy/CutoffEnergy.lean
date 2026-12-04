/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryTruncationEnergy.EnergyBound
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Equation.Weak.Basic.Adapters
import PParabolic.FunctionSpaces.Sobolev.Restriction.SobolevRestriction
import PParabolic.FunctionSpaces.TimeDependent.IntervalPartition.Banach
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
open Set Filter MeasureTheory Wiener.Evolution Wiener.LocalEnergy.Weak
open scoped Topology ENNReal ContDiff
namespace Wiener.Resolutivity.Dirichlet

/-- A fixed cutoff profile equal to one locally yields energy for the actual zero extension. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cutoff_profile_local_energy {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {a b : ℝ} (uraw : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) (k : ℝ)
    (Q : Set (PParabolic.Space n × ℝ)) (hQtime : Q ⊆ univ ×ˢ Ioo a b)
    (χ : PParabolic.Space n × ℝ → ℝ) (hχone : ∀ z ∈ Q, χ =ᶠ[𝓝 z] (fun _ => 1))
    (Z : PParabolic.FunctionSpaces.Evolution.Time a b → PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))))
    (hZ : MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure a b))
    (hZv : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b,
      ((Z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] D.indicator (fun x =>
        χ (x,t.val) * max (uraw (x,t.val)-k) 0))
    (hZg : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a b, ∀ i : Fin n,
      (fun x => (Z t).val.snd x i) =ᵐ[volume] D.indicator (fun x =>
        χ (x,t.val) * (if k < uraw (x,t.val) then G (x,t.val) i else 0) +
        max (uraw (x,t.val)-k) 0 * fderiv ℝ (fun y => χ (y,t.val)) x (PParabolic.FunctionSpaces.Internal.basisVec i)))
    (hv : AEStronglyMeasurable (fun z => D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1)
      (volume.restrict Q))
    (hg : AEStronglyMeasurable (fun z => D.indicator (fun x =>
      if k < uraw (x,z.2) then G (x,z.2) else 0) z.1) (volume.restrict Q)) :
    let v : PParabolic.Space n × ℝ → ℝ := fun z => D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1
    let Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => D.indicator (fun x =>
      if k < uraw (x,z.2) then G (x,z.2) else 0) z.1
    PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q v Gv ∧ PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Q v Gv ∧
      PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p Q v := by
  classical
  let v : PParabolic.Space n × ℝ → ℝ := fun z => D.indicator (fun x => max (uraw (x,z.2)-k) 0) z.1
  let Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n := fun z => D.indicator (fun x =>
    if k < uraw (x,z.2) then G (x,z.2) else 0) z.1
  let Z0 : ℝ → PParabolic.Sobolev p (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))) :=
    PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend Z
  have hZ0 : MemLp Z0 p.q (volume.restrict (Ioo a b)) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_timeMeasure_iff).1
    have heq : (fun t : PParabolic.FunctionSpaces.Evolution.Time a b => Z0 t.val) = Z := by
      funext t
      simp only [Z0, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property]
    rw [heq]
    exact hZ
  have hval : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((Z0 t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume] D.indicator (fun x =>
        χ (x,t) * max (uraw (x,t)-k) 0) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff).1
    filter_upwards [hZv] with t ht
    simpa only [Z0, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property] using ht
  have hgrad : ∀ᵐ t ∂volume.restrict (Ioo a b), ∀ i : Fin n,
      (fun x => (Z0 t).val.snd x i) =ᵐ[volume] D.indicator (fun x =>
        χ (x,t) * (if k < uraw (x,t) then G (x,t) i else 0) +
        max (uraw (x,t)-k) 0 * fderiv ℝ (fun y => χ (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) := by
    apply (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff).1
    filter_upwards [hZg] with t ht
    simpa only [Z0, PParabolic.FunctionSpaces.Internal.Evolution.IntervalPartition.zeroExtend, dif_pos t.property] using ht
  have henergy : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p Q v Gv := by
    refine ⟨hv,hg,?_⟩
    intro B hB hBc c d hcd hBQ
    by_cases hne : B.Nonempty
    · have htime : Ioo c d ⊆ Ioo a b := by
        intro t ht
        obtain ⟨x,hx⟩ := hne
        have hz : (x,t) ∈ closure B ×ˢ Icc c d := ⟨subset_closure hx,⟨ht.1.le,ht.2.le⟩⟩
        exact (hQtime (hBQ hz)).2
      have hBQ' : PParabolic.spaceTimeCylinder B c d ⊆ Q := by
        intro z hz
        exact hBQ ⟨subset_closure hz.1,⟨hz.2.1.le,hz.2.2.le⟩⟩
      have hmeasure : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B c d ≤ volume.restrict Q := by
        rw [show PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure B c d = volume.restrict (PParabolic.spaceTimeCylinder B c d) from
          Measure.prod_restrict B (Ioo c d)]
        exact Measure.restrict_mono hBQ' le_rfl
      let R := PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev p
        (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))) hB (subset_univ B)
      let ZB : ℝ → PParabolic.Sobolev p hB := fun t => R (Z0 t)
      have hZB : MemLp ZB p.q (volume.restrict (Ioo c d)) :=
        (R.comp_memLp' hZ0).mono_measure (Measure.restrict_mono htime le_rfl)
      have hshare : ∀ᵐ t ∂volume.restrict (Ioo c d),
          ((ZB t).val.fst : PParabolic.Space n → ℝ) =ᵐ[volume.restrict B] (fun x => v (x,t)) ∧
          ((ZB t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict B] (fun x => Gv (x,t)) := by
        filter_upwards [ae_mono (Measure.restrict_mono htime le_rfl) hval,
          ae_mono (Measure.restrict_mono htime le_rfl) hgrad,
          ae_restrict_mem measurableSet_Ioo] with t htval htgrad htt
        have hχval (x : PParabolic.Space n) (hx : x ∈ B) : χ (x,t) = 1 :=
          (hχone (x,t) (hBQ ⟨subset_closure hx,⟨htt.1.le,htt.2.le⟩⟩)).self_of_nhds
        have hχgrad (x : PParabolic.Space n) (hx : x ∈ B) (i : Fin n) :
            fderiv ℝ (fun y => χ (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0 := by
          have he := (hχone (x,t) (hBQ ⟨subset_closure hx,⟨htt.1.le,htt.2.le⟩⟩)).comp_tendsto
            ((continuous_id.prodMk continuous_const).tendsto x)
          change (fun y => χ (y,t)) =ᶠ[𝓝 x] (fun _ => 1) at he
          rw [he.fderiv_eq, fderiv_const_apply]
          rfl
        constructor
        · filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_value_ae p
            (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))) hB (subset_univ B) (Z0 t),
            ae_mono Measure.restrict_le_self htval, ae_restrict_mem hB.measurableSet] with x hx hxval hxB
          rw [hx, hxval]
          change D.indicator (fun x => χ (x,t) * max (uraw (x,t)-k) 0) x =
            D.indicator (fun x => max (uraw (x,t)-k) 0) x
          by_cases hxD : x ∈ D
          · simp only [indicator_of_mem hxD, hχval x hxB, one_mul]
          · simp only [indicator_of_notMem hxD]
        · have hall : ∀ᵐ x ∂volume.restrict B, ∀ i : Fin n,
              (Z0 t).val.snd x i = D.indicator (fun x =>
                χ (x,t) * (if k < uraw (x,t) then G (x,t) i else 0) +
                max (uraw (x,t)-k) 0 * fderiv ℝ (fun y => χ (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) x :=
            ae_all_iff.mpr (fun i => ae_mono Measure.restrict_le_self (htgrad i))
          filter_upwards [PParabolic.FunctionSpaces.Internal.LocalEnergy.Singular.Comparison.restrictSobolev_gradient_ae p
            (isOpen_univ : IsOpen (univ : Set (PParabolic.Space n))) hB (subset_univ B) (Z0 t),
            hall, ae_restrict_mem hB.measurableSet] with x hx hxi hxB
          apply PiLp.ext
          intro i
          rw [congrArg (fun y : PParabolic.HilbertVec n => y i) hx, hxi i]
          change D.indicator (fun x => χ (x,t) * (if k < uraw (x,t) then G (x,t) i else 0) +
            max (uraw (x,t)-k) 0 * fderiv ℝ (fun y => χ (y,t)) x (PParabolic.FunctionSpaces.Internal.basisVec i)) x =
            (D.indicator (fun x => if k < uraw (x,t) then G (x,t) else 0) x) i
          by_cases hxD : x ∈ D
          · simp only [indicator_of_mem hxD, hχval x hxB, hχgrad x hxB i, one_mul, mul_zero, add_zero]
            split <;> rfl
          · simp only [indicator_of_notMem hxD, PiLp.zero_apply]
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_of_profile hB (hBc.isBounded.subset subset_closure) ZB hZB
        (hv.mono_measure hmeasure) (hg.mono_measure hmeasure) hshare
    · have hBempty : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      subst B
      have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (∅ : Set (PParabolic.Space n)) c d = 0 := by
        simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.restrict_empty, Measure.zero_prod]
      refine ⟨by rw [hμ]; exact memLp_measure_zero, by rw [hμ]; exact memLp_measure_zero, ?_⟩
      filter_upwards with t
      intro i φ _ _ _
      simp only [Measure.restrict_empty, integral_zero_measure, neg_zero]
  exact ⟨henergy, henergy.hasCoherentSpatialGradient, henergy.hasLocalBochnerSobolev⟩
end Wiener.Resolutivity.Dirichlet
