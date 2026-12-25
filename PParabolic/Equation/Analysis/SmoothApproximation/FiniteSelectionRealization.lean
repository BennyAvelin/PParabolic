/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Analysis.SmoothApproximation.SpatialSectionsNorm
public import PParabolic.Equation.Analysis.SmoothApproximation.CommonSpatialCore
public import PParabolic.Equation.Weak.Basic.MeasureAdapters
public import PParabolic.Equation.Weak.WeakMinLimit
public import PParabolic.Equation.Analysis.SmoothApproximation.FiniteTimeSmoothing
public import PParabolic.FunctionSpaces.GelfandTriple.GelfandTimeSmoothing
namespace Wiener
end Wiener

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Wiener

def _root_.PParabolic.Equation.Internal.simpleSelectionTimeSet {B : Type*} {b T : ℝ}
    (s : SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time b T) B) (a c : ℝ) (i : {z // z ∈ s.range}) : Set ℝ :=
  Subtype.val '' {t : PParabolic.FunctionSpaces.Evolution.Time b T | t.val ∈ Icc a c ∧ s t = i.val}

def _root_.PParabolic.Equation.Internal.finiteSpatialSectionProfile {ι E : Type*} [Fintype ι] {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ι → Set ℝ) (v : ι → PParabolic.Space n → E) (z : PParabolic.Space n × ℝ) : E :=
  ∑ i, (A i).indicator (fun _ => (1 : ℝ)) z.2 • v i z.1

theorem _root_.PParabolic.Equation.Internal.measurableSet_simpleSelectionTimeSet {B : Type*} {b T : ℝ}
    (s : SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time b T) B) (a c : ℝ) (i : {z // z ∈ s.range}) :
    MeasurableSet (PParabolic.Equation.Internal.simpleSelectionTimeSet s a c i) := by
  apply (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image'
  exact (measurableSet_Icc.preimage measurable_subtype_coe).inter (s.measurableSet_fiber i.val)

theorem _root_.PParabolic.Equation.Internal.simpleSelectionTimeSet_subset {B : Type*} {b T : ℝ}
    (s : SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time b T) B) (a c : ℝ) (i : {z // z ∈ s.range}) :
    PParabolic.Equation.Internal.simpleSelectionTimeSet s a c i ⊆ Icc a c := by
  rintro t ⟨u,hu,rfl⟩
  exact hu.1

private theorem mem_simpleSelectionTimeSet_iff {B : Type*} {b T a c : ℝ}
    (s : SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time b T) B) (i : {z // z ∈ s.range}) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    t.val ∈ PParabolic.Equation.Internal.simpleSelectionTimeSet s a c i ↔ t.val ∈ Icc a c ∧ s t = i.val := by
  constructor
  · rintro ⟨u,hu,he⟩
    have hut : u = t := Subtype.ext he
    exact hut ▸ hu
  · intro ht
    exact ⟨t,ht,rfl⟩

theorem _root_.PParabolic.Equation.Internal.pairwise_disjoint_simpleSelectionTimeSet {B : Type*} {b T a c : ℝ}
    (s : SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time b T) B) :
    Pairwise (fun i j : {z // z ∈ s.range} =>
      Disjoint (PParabolic.Equation.Internal.simpleSelectionTimeSet s a c i) (PParabolic.Equation.Internal.simpleSelectionTimeSet s a c j)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro t ⟨u,hu,he⟩ ⟨w,hw,he'⟩
  have huw : u = w := Subtype.ext (he.trans he'.symm)
  have hs : i.val = j.val := hu.2.symm.trans ((congrArg s huw).trans hw.2)
  exact hij (Subtype.ext hs)

private theorem finiteSpatialSectionProfile_on_time {B E : Type*} {n : ℕ} {b T a c : ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time b T) B) (v : {z // z ∈ s.range} → PParabolic.Space n → E)
    (x : PParabolic.Space n) (t : PParabolic.FunctionSpaces.Evolution.Time b T) :
    PParabolic.Equation.Internal.finiteSpatialSectionProfile (PParabolic.Equation.Internal.simpleSelectionTimeSet s a c) v (x,t.val) =
      if t.val ∈ Icc a c then v ⟨s t,s.mem_range_self t⟩ x else 0 := by
  classical
  by_cases ht : t.val ∈ Icc a c
  · rw [if_pos ht]
    let i : {z // z ∈ s.range} := ⟨s t,s.mem_range_self t⟩
    change (∑ j, (PParabolic.Equation.Internal.simpleSelectionTimeSet s a c j).indicator (fun _ => (1 : ℝ)) t.val • v j x) = v i x
    rw [Finset.sum_eq_single i]
    · rw [indicator_of_mem ((mem_simpleSelectionTimeSet_iff s i t).mpr ⟨ht,rfl⟩),one_smul]
    · intro j _hj hji
      have hn : t.val ∉ PParabolic.Equation.Internal.simpleSelectionTimeSet s a c j := by
        intro hmem
        have he := ((mem_simpleSelectionTimeSet_iff s j t).mp hmem).2
        exact hji (Subtype.ext he.symm)
      rw [indicator_of_notMem hn,zero_smul]
    · intro hn
      exact (hn (Finset.mem_univ i)).elim
  · rw [if_neg ht]
    apply Finset.sum_eq_zero
    intro i _hi
    have hn : t.val ∉ PParabolic.Equation.Internal.simpleSelectionTimeSet s a c i :=
      fun hmem => ht (PParabolic.Equation.Internal.simpleSelectionTimeSet_subset s a c i hmem)
    rw [indicator_of_notMem hn,zero_smul]

private theorem stronglyMeasurable_finiteSpatialSectionProfile {ι E : Type*} [Fintype ι] {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ι → Set ℝ) (v : ι → PParabolic.Space n → E)
    (hA : ∀ i, MeasurableSet (A i)) (hv : ∀ i, StronglyMeasurable (v i)) :
    StronglyMeasurable (PParabolic.Equation.Internal.finiteSpatialSectionProfile A v) :=
  Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    ((stronglyMeasurable_const.indicator (hA i)).comp_measurable measurable_snd).smul
      ((hv i).comp_measurable measurable_fst)

private theorem eLpNorm_raw_cylinder_eq_of_Lp_sections {n : ℕ} {D : Set (PParabolic.Space n)} {b T : ℝ}
    {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    {U : PParabolic.Space n × ℝ → E}
    (hU : AEStronglyMeasurable U (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (W : PParabolic.FunctionSpaces.Evolution.Time b T → Lp E q (PParabolic.FunctionSpaces.spatialMeasure D))
    (hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (W t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => U (x,t.val)) :
    eLpNorm U q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) =
      eLpNorm W q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  have hm : MeasurePreserving (PParabolic.Equation.Internal.LocalEnergy.Weak.includeTime (n := n) (b := b) (T := T))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    ⟨(PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime b T).measurable,
      PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T⟩
  have hUt := hU.comp_measurePreserving hm
  have he := PParabolic.Analysis.Internal.eLpNorm_prod_eq_of_Lp_sections hq hUt W hsec
  exact (eLpNorm_comp_measurePreserving hU hm).symm.trans he

private theorem finiteSpatialSectionProfile_error_le {B E : Type*} {n : ℕ} {D : Set (PParabolic.Space n)} {b T a c : ℝ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (s : SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time b T) B) (pr : B → Lp E q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v : {z // z ∈ s.range} → PParabolic.Space n → E)
    (hv : ∀ i, AEStronglyMeasurable (v i) (PParabolic.FunctionSpaces.spatialMeasure D))
    (hrep : ∀ i, (pr i.val : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v i)
    (Z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp E q (PParabolic.FunctionSpaces.spatialMeasure D))
    {F : PParabolic.Space n × ℝ → E} (hF : MemLp F q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hZsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (Z t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F (x,t.val))
    (hZzero : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val ∉ Icc a c → Z t = 0) :
    MemLp (PParabolic.Equation.Internal.finiteSpatialSectionProfile (PParabolic.Equation.Internal.simpleSelectionTimeSet s a c) v) q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ∧
    eLpNorm (fun z => PParabolic.Equation.Internal.finiteSpatialSectionProfile (PParabolic.Equation.Internal.simpleSelectionTimeSet s a c) v z-F z) q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) ≤
        eLpNorm (fun t => pr (s t)-Z t) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let W : PParabolic.FunctionSpaces.Evolution.Time b T → Lp E q (PParabolic.FunctionSpaces.spatialMeasure D) :=
    {t | t.val ∈ Icc a c}.indicator (fun t => pr (s t))
  have htime : MeasurableSet {t : PParabolic.FunctionSpaces.Evolution.Time b T | t.val ∈ Icc a c} :=
    measurableSet_Icc.preimage measurable_subtype_coe
  have hW : MemLp W q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) :=
    ((s.map pr).memLp_of_isFiniteMeasure q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)).indicator htime.nullMeasurableSet
  have hWsec (t : PParabolic.FunctionSpaces.Evolution.Time b T) : (W t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Equation.Internal.finiteSpatialSectionProfile (PParabolic.Equation.Internal.simpleSelectionTimeSet s a c) v (x,t.val) := by
    by_cases ht : t.val ∈ Icc a c
    · change (({t : PParabolic.FunctionSpaces.Evolution.Time b T | t.val ∈ Icc a c}.indicator (fun t => pr (s t))) t : PParabolic.Space n → E) =ᵐ[_] _
      rw [indicator_of_mem (show t ∈ {u : PParabolic.FunctionSpaces.Evolution.Time b T | u.val ∈ Icc a c} from ht)]
      simpa only [finiteSpatialSectionProfile_on_time,if_pos ht] using hrep ⟨s t,s.mem_range_self t⟩
    · change (({t : PParabolic.FunctionSpaces.Evolution.Time b T | t.val ∈ Icc a c}.indicator (fun t => pr (s t))) t : PParabolic.Space n → E) =ᵐ[_] _
      rw [indicator_of_notMem (show t ∉ {u : PParabolic.FunctionSpaces.Evolution.Time b T | u.val ∈ Icc a c} from ht)]
      filter_upwards [Lp.coeFn_zero E q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx
      change (0 : Lp E q (PParabolic.FunctionSpaces.spatialMeasure D)) x = 0 at hx
      rw [finiteSpatialSectionProfile_on_time,if_neg ht]
      exact hx
  have hRsmc : AEStronglyMeasurable (PParabolic.Equation.Internal.finiteSpatialSectionProfile (PParabolic.Equation.Internal.simpleSelectionTimeSet s a c) v)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := by
    apply Finset.aestronglyMeasurable_fun_sum
    intro i _hi
    exact ((stronglyMeasurable_const.indicator (PParabolic.Equation.Internal.measurableSet_simpleSelectionTimeSet s a c i)).comp_measurable
      measurable_snd).aestronglyMeasurable.smul (hv i).comp_fst
  have hnorm := eLpNorm_raw_cylinder_eq_of_Lp_sections hq hRsmc W (Eventually.of_forall hWsec)
  have hR : MemLp (PParabolic.Equation.Internal.finiteSpatialSectionProfile (PParabolic.Equation.Internal.simpleSelectionTimeSet s a c) v) q
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) :=
    (memLp_iff_eLpNorm_of_ne_zero (show q ≠ 0 from (zero_lt_one.trans_le Fact.out).ne')).2
      (hnorm.trans_lt hW.eLpNorm_lt_top)
  refine ⟨hR,?_⟩
  have hdiffsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (W t-Z t : Lp E q (PParabolic.FunctionSpaces.spatialMeasure D)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      fun x => PParabolic.Equation.Internal.finiteSpatialSectionProfile (PParabolic.Equation.Internal.simpleSelectionTimeSet s a c) v (x,t.val)-F (x,t.val) := by
    filter_upwards [hZsec] with t ht
    filter_upwards [Lp.coeFn_sub (W t) (Z t),hWsec t,ht] with x hsub hw hz
    exact hsub.trans (congrArg₂ (fun y z : E => y-z) hw hz)
  have hdiffm : AEStronglyMeasurable
      (fun z => PParabolic.Equation.Internal.finiteSpatialSectionProfile (PParabolic.Equation.Internal.simpleSelectionTimeSet s a c) v z-F z)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T) := hR.aestronglyMeasurable.sub hF.aestronglyMeasurable
  rw [eLpNorm_raw_cylinder_eq_of_Lp_sections hq hdiffm (fun t => W t-Z t) hdiffsec]
  have heq : (fun t => W t - Z t) =ᵐ[PParabolic.FunctionSpaces.Evolution.timeMeasure b T]
      {t | t.val ∈ Icc a c}.indicator (fun t => pr (s t) - Z t) := by
    filter_upwards [hZzero] with t ht
    by_cases hmem : t ∈ {u : PParabolic.FunctionSpaces.Evolution.Time b T | u.val ∈ Icc a c}
    · simp only [W, indicator_of_mem hmem]
    · simp only [W, indicator_of_notMem hmem, ht hmem, sub_zero]
  rw [eLpNorm_congr_ae heq]
  exact eLpNorm_indicator_le _ htime.nullMeasurableSet

theorem _root_.PParabolic.Equation.Internal.Lp_time_profile_zero_off_strip {n : ℕ} {D : Set (PParabolic.Space n)} {b T a c : ℝ}
    {E : Type*} [NormedAddCommGroup E] {q : ℝ≥0∞}
    (Z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp E q (PParabolic.FunctionSpaces.spatialMeasure D)) {F : PParabolic.Space n × ℝ → E}
    (hsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (Z t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F (x,t.val))
    (hs : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T, z.2 ∉ Icc a c → F z = 0) :
    ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val ∉ Icc a c → Z t = 0 := by
  have hs' := PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mpr hs
  have ht := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := PParabolic.FunctionSpaces.Evolution.timeMeasure b T) (ν := PParabolic.FunctionSpaces.spatialMeasure D)).quasiMeasurePreserving.ae hs')
  filter_upwards [hsec,ht] with t hzt hst
  intro htn
  apply Lp.ext
  filter_upwards [hzt,hst,Lp.coeFn_zero E q (PParabolic.FunctionSpaces.spatialMeasure D)] with x hx hsx hzero
  exact hx.trans ((hsx htn).trans hzero.symm)

theorem _root_.PParabolic.Equation.Internal.finiteSpatialSectionProfile_full_error_le {B E : Type*} {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : MeasurableSet D) {b T a c : ℝ} (hba : b < a) (hcT : c < T)
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (s : SimpleFunc (PParabolic.FunctionSpaces.Evolution.Time b T) B) (pr : B → Lp E q (PParabolic.FunctionSpaces.spatialMeasure D))
    (v : {z // z ∈ s.range} → PParabolic.Space n → E)
    (hv : ∀ i, AEStronglyMeasurable (v i) (PParabolic.FunctionSpaces.spatialMeasure D))
    (hv0 : ∀ i x, x ∉ D → v i x = 0)
    (hrep : ∀ i, (pr i.val : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] v i)
    (Z : PParabolic.FunctionSpaces.Evolution.Time b T → Lp E q (PParabolic.FunctionSpaces.spatialMeasure D))
    {F : PParabolic.Space n × ℝ → E} (hF : MemLp F q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T))
    (hZsec : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (Z t : PParabolic.Space n → E) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => F (x,t.val))
    (hZzero : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, t.val ∉ Icc a c → Z t = 0) :
    MemLp (PParabolic.Equation.Internal.finiteSpatialSectionProfile (PParabolic.Equation.Internal.simpleSelectionTimeSet s a c) v) q volume ∧
    eLpNorm (fun z => PParabolic.Equation.Internal.finiteSpatialSectionProfile (PParabolic.Equation.Internal.simpleSelectionTimeSet s a c) v z-
      (D ×ˢ Ioo b T).indicator F z) q volume ≤
        eLpNorm (fun t => pr (s t)-Z t) q (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let U := D ×ˢ Ioo b T
  let R := PParabolic.Equation.Internal.finiteSpatialSectionProfile (PParabolic.Equation.Internal.simpleSelectionTimeSet s a c) v
  have hU : MeasurableSet U := hD.prod measurableSet_Ioo
  have hraw : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = (volume : Measure (PParabolic.Space n × ℝ)).restrict U := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  obtain ⟨hR,herr⟩ := Wiener.finiteSpatialSectionProfile_error_le hq s pr v hv hrep Z hF hZsec hZzero
  have hRzero (z : PParabolic.Space n × ℝ) (hz : z ∉ U) : R z = 0 := by
    apply Finset.sum_eq_zero
    intro i _hi
    by_cases hx : z.1 ∈ D
    · have htime : z.2 ∉ PParabolic.Equation.Internal.simpleSelectionTimeSet s a c i := by
        intro ht
        have hm := PParabolic.Equation.Internal.simpleSelectionTimeSet_subset s a c i ht
        exact hz ⟨hx,hba.trans_le hm.1,hm.2.trans_lt hcT⟩
      rw [indicator_of_notMem htime,zero_smul]
    · rw [hv0 i z.1 hx,smul_zero]
  have hind : U.indicator R = R := by
    funext z
    by_cases hz : z ∈ U
    · exact indicator_of_mem hz _
    · rw [indicator_of_notMem hz,hRzero z hz]
  have hRglobal : MemLp R q volume := by
    rw [hraw] at hR
    have hi := (memLp_indicator_iff_restrict hU.nullMeasurableSet).mpr hR
    rwa [hind] at hi
  refine ⟨hRglobal,?_⟩
  have he : (fun z => R z-U.indicator F z) = U.indicator (fun z => R z-F z) := by
    funext z
    by_cases hz : z ∈ U
    · rw [indicator_of_mem hz,indicator_of_mem hz]
    · rw [indicator_of_notMem hz,indicator_of_notMem hz,hRzero z hz,sub_self]
  change eLpNorm (fun z => R z-U.indicator F z) q volume ≤ _
  rw [he,eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet,← hraw]
  exact herr

theorem _root_.PParabolic.Equation.Internal.finiteSpatialSectionProfile_real_eq {ι : Type*} [Fintype ι] {n : ℕ}
    (A : ι → Set ℝ) (v : ι → PParabolic.Space n → ℝ) :
    PParabolic.Equation.Internal.finiteSpatialSectionProfile A v = PParabolic.Equation.Internal.finiteSpatialTimeProfile A v := by
  funext z
  apply Finset.sum_congr rfl
  intro i _hi
  exact mul_comm _ _

theorem _root_.PParabolic.Equation.Internal.finiteSpatialSectionProfile_gradient_coord {ι : Type*} [Fintype ι] {n : ℕ}
    (A : ι → Set ℝ) (v : ι → PParabolic.Space n → ℝ) (z : PParabolic.Space n × ℝ) (j : Fin n) :
    PParabolic.Equation.Internal.finiteSpatialSectionProfile A (fun i => PParabolic.FunctionSpaces.smoothSpatialGradient (v i)) z j =
      PParabolic.Equation.Internal.finiteSpatialTimeProfile A (fun i x => fderiv ℝ (v i) x (PParabolic.FunctionSpaces.Internal.basisVec j)) z := by
  change (PiLp.proj 2 (fun _ : Fin n => ℝ) j : PParabolic.HilbertVec n →L[ℝ] ℝ)
    (∑ i, (A i).indicator (fun _ => (1 : ℝ)) z.2 • PParabolic.FunctionSpaces.smoothSpatialGradient (v i) z.1) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _hi
  change (A i).indicator (fun _ => (1 : ℝ)) z.2 * fderiv ℝ (v i) z.1 (PParabolic.FunctionSpaces.Internal.basisVec j) = _
  exact mul_comm _ _

end Wiener
end
