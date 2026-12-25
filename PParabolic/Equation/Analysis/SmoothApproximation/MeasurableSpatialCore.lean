/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Analysis.SmoothApproximation.BoundedSpatial
public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.ProductAndPairing
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Analysis.ConjugateExponent
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener

theorem _root_.PParabolic.Equation.Internal.exists_simple_approximation_in_closure {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E]
    (μ : Measure α) (p : PParabolic.Exponent) (A : Set E) (hA0 : (0 : E) ∈ A)
    (f : α → E) (hf : MemLp f p.q μ)
    (hA : ∀ᵐ t ∂μ, f t ∈ closure A) :
    ∃ s : ℕ → SimpleFunc α E,
      (∀ k, MemLp (s k) p.q μ) ∧ (∀ k t, s k t ∈ A) ∧
      Tendsto (fun k => eLpNorm (fun t => s k t-f t) p.q μ) atTop (𝓝 0) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let g := hf.aestronglyMeasurable.mk f
  have hgm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have heq : f =ᵐ[μ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hgp : MemLp g p.q μ := (memLp_congr_ae heq).mp hf
  have hgc : ∀ᵐ t ∂μ, g t ∈ closure A := by
    filter_upwards [hA,heq] with t ht he
    exact he ▸ ht
  let s := fun k => SimpleFunc.approxOn g hgm A 0 hA0 k
  refine ⟨s,fun k => SimpleFunc.memLp_approxOn hgm hgp hA0 MemLp.zero k,
    fun k t => SimpleFunc.approxOn_mem hgm hA0 k t,?_⟩
  have ht := SimpleFunc.tendsto_approxOn_Lp_eLpNorm hgm hA0 p.q_lt_top.ne hgc
    (by simpa only [sub_zero] using hgp.eLpNorm_lt_top)
  apply ht.congr
  intro k
  exact eLpNorm_congr_ae (EventuallyEq.rfl.sub heq.symm)

/-- Value and gradient classes of the actual capped supported smooth functions. -/
def _root_.PParabolic.Equation.Internal.cappedSpatialSmoothPairs {n : ℕ} (p : PParabolic.Exponent) (D : Set (PParabolic.Space n))
    (M : ℝ) (nonneg : Bool) :
    Set (Lp ℝ p.q (volume.restrict D) × Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) :=
  {z | ∃ a : PParabolic.Space n → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) a ∧ HasCompactSupport a ∧ tsupport a ⊆ D ∧
      (∀ x, |a x| ≤ M) ∧ (nonneg = true → ∀ x, 0 ≤ a x) ∧
      (z.1 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] a ∧
      (z.2 : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] PParabolic.FunctionSpaces.smoothSpatialGradient a}

theorem _root_.PParabolic.Equation.Internal.zero_mem_cappedSpatialSmoothPairs {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (M : ℝ) (hM : 0 ≤ M) (nonneg : Bool) :
    0 ∈ PParabolic.Equation.Internal.cappedSpatialSmoothPairs p D M nonneg := by
  refine ⟨fun _ => 0,contDiff_const,HasCompactSupport.zero,?_,?_,?_,?_,?_⟩
  · change tsupport (0 : PParabolic.Space n → ℝ) ⊆ D
    simp only [tsupport_zero,empty_subset]
  · intro x
    simpa only [abs_zero] using hM
  · intro _ x
    exact le_rfl
  · exact Lp.coeFn_zero ℝ p.q (volume.restrict D)
  · filter_upwards [Lp.coeFn_zero (PParabolic.HilbertVec n) p.q (volume.restrict D)] with x hx
    change (0 : Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)) x = _
    rw [hx]
    apply PiLp.ext
    intro i
    simp [PParabolic.FunctionSpaces.smoothSpatialGradient]

private theorem zeroTrace_pair_mem_cappedSpatialSmoothPairs_closure {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (M : ℝ) (hM : 0 ≤ M) (nonneg : Bool)
    (z : Lp ℝ p.q (volume.restrict D) × Lp (PParabolic.HilbertVec n) p.q (volume.restrict D))
    (hz : ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (z.1 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] u.toFun ∧
      (z.2 : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (u.grad x))
    (hzM : ∀ᵐ x ∂volume.restrict D, |z.1 x| ≤ M)
    (hz0 : nonneg = true → ∀ᵐ x ∂volume.restrict D, 0 ≤ z.1 x) :
    z ∈ closure (PParabolic.Equation.Internal.cappedSpatialSmoothPairs p D M nonneg) := by
  obtain ⟨u,hzu,hzg⟩ := hz
  have huM : ∀ᵐ x ∂volume.restrict D, |u x| ≤ M := by
    filter_upwards [hzM,hzu] with x hx he
    rwa [← he]
  obtain ⟨a,ha,hv,hg,hpos⟩ := PParabolic.FunctionSpaces.Internal.exists_bounded_zeroTrace_smooth_approximation p hD u M hM huM
  have ham (k : ℕ) : MemLp (a k) p.q (volume.restrict D) :=
    ((ha k).1.continuous.memLp_of_hasCompactSupport (ha k).2.1).restrict D
  have hgm (k : ℕ) : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient (a k)) p.q (volume.restrict D) :=
    PParabolic.FunctionSpaces.Internal.memLp_smoothSpatialGradient p (ha k).1 (ha k).2.1
  let A (k : ℕ) := ((ham k).toLp (a k),(hgm k).toLp (PParabolic.FunctionSpaces.smoothSpatialGradient (a k)))
  have hAval : Tendsto (fun k => (A k).1) atTop (𝓝 z.1) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => (A k).1) z.1).mpr
    apply hv.congr
    intro k
    exact (eLpNorm_congr_ae ((ham k).coeFn_toLp.sub hzu)).symm
  have hAgrad : Tendsto (fun k => (A k).2) atTop (𝓝 z.2) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun k => (A k).2) z.2).mpr
    apply hg.congr
    intro k
    exact (eLpNorm_congr_ae ((hgm k).coeFn_toLp.sub hzg)).symm
  apply mem_closure_of_tendsto (Filter.Tendsto.prodMk_nhds hAval hAgrad)
  apply Eventually.of_forall
  intro k
  refine ⟨a k,(ha k).1,(ha k).2.1,(ha k).2.2.1,(ha k).2.2.2,?_,
    (ham k).coeFn_toLp,(hgm k).coeFn_toLp⟩
  intro htrue
  apply hpos
  filter_upwards [hz0 htrue,hzu] with x hx he
  rwa [← he]

private theorem exists_capped_spatial_smooth_pair_simple_approximation
    {α : Type*} [MeasurableSpace α] (μ : Measure α) {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D)
    (M : ℝ) (hM : 0 ≤ M) (nonneg : Bool)
    (Z : α → Lp ℝ p.q (volume.restrict D) × Lp (PParabolic.HilbertVec n) p.q (volume.restrict D))
    (hZ : MemLp Z p.q μ)
    (hZW : ∀ᵐ t ∂μ, ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      ((Z t).1 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] u.toFun ∧
      ((Z t).2 : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (u.grad x))
    (hZM : ∀ᵐ t ∂μ, ∀ᵐ x ∂volume.restrict D, |(Z t).1 x| ≤ M)
    (hZ0 : nonneg = true → ∀ᵐ t ∂μ, ∀ᵐ x ∂volume.restrict D, 0 ≤ (Z t).1 x) :
    ∃ s : ℕ → SimpleFunc α
      (Lp ℝ p.q (volume.restrict D) × Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)),
      (∀ k, MemLp (s k) p.q μ) ∧
      (∀ k t, s k t ∈ PParabolic.Equation.Internal.cappedSpatialSmoothPairs p D M nonneg) ∧
      Tendsto (fun k => eLpNorm (fun t => s k t-Z t) p.q μ) atTop (𝓝 0) := by
  let : Fact (p.q ≠ ∞) := ⟨p.q_lt_top.ne⟩
  let E := Lp ℝ p.q (volume.restrict D) × Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)
  let : SecondCountableTopology E := inferInstance
  apply PParabolic.Equation.Internal.exists_simple_approximation_in_closure μ p
    (PParabolic.Equation.Internal.cappedSpatialSmoothPairs p D M nonneg)
    (PParabolic.Equation.Internal.zero_mem_cappedSpatialSmoothPairs p D M hM nonneg) Z hZ
  have hp : ∀ᵐ t ∂μ, nonneg = true → ∀ᵐ x ∂volume.restrict D, 0 ≤ (Z t).1 x := by
    by_cases hn : nonneg = true
    · filter_upwards [hZ0 hn] with t ht
      exact fun _ => ht
    · exact Eventually.of_forall (fun _ h => (hn h).elim)
  filter_upwards [hZW,hZM,hp] with t ht hM' hpos
  exact zeroTrace_pair_mem_cappedSpatialSmoothPairs_closure p hD M hM nonneg (Z t) ht hM' hpos

theorem _root_.PParabolic.Equation.Internal.exists_raw_capped_spatial_simple_approximation {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (b T : ℝ)
    (f : PParabolic.Space n × ℝ → ℝ) (g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (M : ℝ) (hM : 0 ≤ M) (nonneg : Bool)
    (hf : MemLp f p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hg : MemLp g p.q (volume.restrict (D ×ˢ Ioo b T)))
    (hfM : ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), |f z| ≤ M)
    (hslices : ∀ᵐ t ∂volume.restrict (Ioo b T), ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      (fun x => f (x,t)) =ᵐ[volume.restrict D] u.toFun ∧
      (fun x => g (x,t)) =ᵐ[volume.restrict D] fun x => PParabolic.HilbertVec.ofVec (u.grad x))
    (hf0 : nonneg = true → ∀ᵐ z ∂volume.restrict (D ×ˢ Ioo b T), 0 ≤ f z) :
    ∃ Z : PParabolic.FunctionSpaces.Evolution.Time b T →
      Lp ℝ p.q (volume.restrict D) × Lp (PParabolic.HilbertVec n) p.q (volume.restrict D),
      MemLp Z p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        ((Z t).1 : PParabolic.Space n → ℝ) =ᵐ[volume.restrict D] (fun x => f (x,t.val)) ∧
        ((Z t).2 : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[volume.restrict D] (fun x => g (x,t.val))) ∧
      ∃ s : ℕ → SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time b T)
        (Lp ℝ p.q (volume.restrict D) × Lp (PParabolic.HilbertVec n) p.q (volume.restrict D)),
        (∀ k, MemLp (s k) p.q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) ∧
        (∀ k t, s k t ∈ PParabolic.Equation.Internal.cappedSpatialSmoothPairs p D M nonneg) ∧
        Tendsto (fun k => eLpNorm (fun t => s k t-Z t) p.q
          (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)) atTop (𝓝 0) := by
  let μ := volume.restrict D
  let ν := PParabolic.FunctionSpaces.Evolution.timeMeasure b T
  have hraw : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (D ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have hf' : MemLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => f (z.1,z.2.val)) p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr (hraw ▸ hf)
  have hg' : MemLp (fun z : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => g (z.1,z.2.val)) p.q
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.memLp_spaceTimeMeasure_iff.mpr (hraw ▸ hg)
  obtain ⟨eF,heF,_⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D b T
    (E := ℝ) p.q p.q_lt_top.ne
  obtain ⟨eG,heG,_⟩ := PParabolic.FunctionSpaces.Internal.BochnerFoundations.exists_spaceTimeLp_isometry D b T
    (E := PParabolic.HilbertVec n) p.q p.q_lt_top.ne
  let F := eF (hf'.toLp (fun z => f (z.1,z.2.val)))
  let G := eG (hg'.toLp (fun z => g (z.1,z.2.val)))
  have hFsec : ∀ᵐ t ∂ν, (F t : PParabolic.Space n → ℝ) =ᵐ[μ] (fun x => f (x,t.val)) := by
    have h0 := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hf'.coeFn_toLp)
    filter_upwards [heF (hf'.toLp _),h0] with t ht hx
    exact ht.trans hx
  have hGsec : ∀ᵐ t ∂ν, (G t : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ] (fun x => g (x,t.val)) := by
    have h0 := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hg'.coeFn_toLp)
    filter_upwards [heG (hg'.toLp _),h0] with t ht hx
    exact ht.trans hx
  let Z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp ℝ p.q μ × Lp (PParabolic.HilbertVec n) p.q μ := fun t => (F t,G t)
  have hZ : MemLp Z p.q ν := by
    apply ((Lp.memLp F).norm.add (Lp.memLp G).norm).of_le
      ((Lp.aestronglyMeasurable F).prodMk (Lp.aestronglyMeasurable G))
    filter_upwards with t
    change ‖(F t,G t)‖ ≤ ‖‖F t‖+‖G t‖‖
    rw [Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  have hZW : ∀ᵐ t ∂ν, ∃ u : PParabolic.FunctionSpaces.W10pFunction D p.q,
      ((Z t).1 : PParabolic.Space n → ℝ) =ᵐ[μ] u.toFun ∧
      ((Z t).2 : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[μ] fun x => PParabolic.HilbertVec.ofVec (u.grad x) := by
    filter_upwards [hFsec,hGsec,PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr hslices]
      with t hft hgt ht
    obtain ⟨u,hu,hgu⟩ := ht
    exact ⟨u,hft.trans hu,hgt.trans hgu⟩
  have hZM : ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, |(Z t).1 x| ≤ M := by
    have h0 := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr (hraw ▸ hfM)
    have h1 := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h0)
    filter_upwards [hFsec,h1] with t ht hM'
    filter_upwards [ht,hM'] with x hx hMx
    rwa [hx]
  have hZ0 : nonneg = true → ∀ᵐ t ∂ν, ∀ᵐ x ∂μ, 0 ≤ (Z t).1 x := by
    intro hpos
    have h0 := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr (hraw ▸ hf0 hpos)
    have h1 := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h0)
    filter_upwards [hFsec,h1] with t ht hp
    filter_upwards [ht,hp] with x hx hpx
    rwa [hx]
  obtain ⟨s,hsm,hsA,hslim⟩ := Wiener.exists_capped_spatial_smooth_pair_simple_approximation
    ν p hD M hM nonneg Z hZ hZW hZM hZ0
  refine ⟨Z,hZ,?_,s,hsm,hsA,hslim⟩
  filter_upwards [hFsec,hGsec] with t ht hgt
  exact ⟨ht,hgt⟩

end Wiener
end
