/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Existence.HomogeneousReplacement.Degenerate.HomogeneousReplacementProvider
public import PParabolic.Regularity.Upper.Continuous.Degenerate.RealAverage
public import PParabolic.Regularity.Upper.Energy.Raw
public import PParabolic.Regularity.Singular.Necessity.InteriorMassSmoothing
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Wiener.Necessity

private theorem exists_replacement_with_raw_sections
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b T : ℝ) (hbt : b < T) :
    let D := PParabolic.euclideanBall (n := n) (4*R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)
    let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
    ∀ (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
      ContinuousOn U (D ×ˢ Set.univ) →
      (∃ M : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → |U y| ≤ M) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ)) →
      (∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ U y) →
      MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y) →
      (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d) →
      ∃ v : PParabolic.FunctionSpaces.Evolution.HPath D b T,
        v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u ∧
        (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
          ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
            PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v z d ∧
            PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d) ∧
        ∃ V : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior v t : PParabolic.Space n → ℝ)) ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D,
            0 ≤ V (x,t.val) ∧ V (x,t.val) ≤ U (x,t)) := by
  dsimp only
  intro u U f hcont hbound hshare hnonneg hf hf0 henergy
  obtain ⟨v, hv, _, horder⟩ :=
    PParabolic.Existence.Internal.Replacement.HomogeneousReplacementProvider.homogeneous_replacement
      hn p hp2 R hR b T hbt u U f hcont hbound hshare hnonneg hf hf0 henergy
  obtain ⟨z,d,hE,heq⟩ := hv.2.2
  obtain ⟨V,G,hweak,hraw⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_of_fullEnergy
    hn p (PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R))
      (PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R))
      (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2) hbt v z d hE heq
  refine ⟨v,hv.1,hv.2.1,⟨z,d,hE,heq⟩,V,G,hweak,?_,?_⟩
  · exact hraw.mono fun _ ht => ht.1
  · filter_upwards [hraw,horder] with t ht ho
    filter_upwards [ht.1,ho] with x hx hxo
    rw [hx]
    exact hxo
/-- Upgrade nested sections of genuinely measurable representatives to product-measure order. -/
lemma _root_.PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (mu : Measure α) (nu : Measure β) [SFinite mu] [SFinite nu]
    (f g : α × β → ℝ) (hf : AEStronglyMeasurable f (mu.prod nu))
    (hg : AEStronglyMeasurable g (mu.prod nu))
    (h : ∀ᵐ y ∂nu, ∀ᵐ x ∂mu, f (x,y) ≤ g (x,y)) :
    ∀ᵐ z ∂mu.prod nu, f z ≤ g z := by
  have hfe := hf.ae_eq_mk
  have hge := hg.ae_eq_mk
  have hfs := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hfe)
  have hgs := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hge)
  have hs : ∀ᵐ y ∂nu, ∀ᵐ x ∂mu, hf.mk f (x,y) ≤ hg.mk g (x,y) := by
    filter_upwards [h,hfs,hgs] with y hy hfy hgy
    filter_upwards [hy,hfy,hgy] with x hx hfx hgx
    simp only [Prod.swap_prod_mk] at hfx hgx
    rwa [←hfx,←hgx]
  have hm : MeasurableSet {z : α × β | hf.mk f z ≤ hg.mk g z} :=
    measurableSet_le hf.stronglyMeasurable_mk.measurable hg.stronglyMeasurable_mk.measurable
  have hj := (Measure.ae_prod_iff_ae_ae hm).mpr ((Measure.ae_ae_comm hm).mpr hs)
  filter_upwards [hfe,hge,hj] with z hfz hgz hz
  rwa [hfz,hgz]

private theorem exists_replacement_with_raw_order
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b T : ℝ) (hbt : b < T) :
    let D := PParabolic.euclideanBall (n := n) (4*R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)
    let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
    ∀ (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
      ContinuousOn U (D ×ˢ Set.univ) →
      (∃ M : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → |U y| ≤ M) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ)) →
      (∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ U y) →
      MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y) →
      (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d) →
      ∃ v : PParabolic.FunctionSpaces.Evolution.HPath D b T,
        v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u ∧
        (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
          ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
            PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v z d ∧
            PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d) ∧
        ∃ V : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior v t : PParabolic.Space n → ℝ)) ∧
          (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
            0 ≤ V (y.1,y.2.val) ∧ V (y.1,y.2.val) ≤ U y) := by
  dsimp only
  intro u U f hcont hbound hshare hnonneg hf hf0 henergy
  obtain ⟨v,hinit,hlat,henergyV,V,G,hweak,hshareV,horder⟩ :=
    exists_replacement_with_raw_sections n hn p hp2 R hR b T hbt
      u U f hcont hbound hshare hnonneg hf hf0 henergy
  let D := PParabolic.euclideanBall (n := n) (4*R)
  have ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall (4*R)
  have hmem : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, y ∈ D ×ˢ univ := by
    apply (Measure.ae_prod_iff_ae_ae (ho.measurableSet.prod MeasurableSet.univ)).mpr
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact Eventually.of_forall fun _ => ⟨hx,mem_univ _⟩
  have hU : AEStronglyMeasurable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have hm := hcont.aestronglyMeasurable (μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
      (ho.measurableSet.prod MeasurableSet.univ)
    rwa [Measure.restrict_eq_self_of_ae_mem hmem] at hm
  have hV : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => V (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have hm := hweak.toHasLocalEnergy.value_aestronglyMeasurable
    rw [←PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T] at hm
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp hm
  have hlo := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun _ => 0) (fun y => V (y.1,y.2.val)) aestronglyMeasurable_const hV
    (horder.mono fun _ ht => ht.mono fun _ hx => hx.1)
  have hhi := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    (fun y => V (y.1,y.2.val)) U hV hU
    (horder.mono fun _ ht => ht.mono fun _ hx => hx.2)
  exact ⟨v,hinit,hlat,henergyV,V,G,hweak,hshareV,hlo.and hhi⟩
private lemma essSup_timeMeasure (b T : ℝ) (F : ℝ → ℝ) :
    essSup F (volume.restrict (Ioo b T)) =
      essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => F t.val) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  simp only [essSup, Filter.limsup, Filter.limsSup, Filter.eventually_map]
  congr 1
  ext a
  exact PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.symm

/-- The original mass controls the same raw homogeneous replacement representatives. -/
lemma _root_.PParabolic.Regularity.Internal.Necessity.raw_replacement_mass_bound (n : ℕ) (p : PParabolic.Exponent) (R b T : ℝ) (hbt : b < T)
    (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
    (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hcont : ContinuousOn U ((PParabolic.euclideanBall (n := n) (4*R)) ×ˢ univ))
    (hbound : ∃ M : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T,
      y.1 ∈ PParabolic.euclideanBall (4*R) → |U y| ≤ M)
    (hweak : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p (PParabolic.euclideanBall (4*R)) b T V G)
    (horder : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure (PParabolic.euclideanBall (4*R)) b T,
      0 ≤ V (y.1,y.2.val) ∧ V (y.1,y.2.val) ≤ U y) :
    essSup (fun t : ℝ => ∫ x in PParabolic.euclideanBall (4*R), V (x,t)) (volume.restrict (Ioo b T)) ≤
      essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (4*R)))
        (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := by
  let D := PParabolic.euclideanBall (n := n) (4*R)
  have ho : IsOpen D := PParabolic.Analysis.isOpen_euclideanBall (4*R)
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) :=
    isFiniteMeasure_restrict.mpr (PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)).measure_lt_top.ne
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := inferInstanceAs
    (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure D).prod (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)))
  let : NeZero (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) := ⟨by
    intro h
    have he : PParabolic.FunctionSpaces.Evolution.timeMeasure b T univ = 0 := by rw [h]; simp only [Measure.coe_zero, Pi.zero_apply]
    rw [PParabolic.FunctionSpaces.Internal.Evolution.timeMeasure_univ, Real.volume_Ioo] at he
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hbt)).ne' he⟩
  have hmem : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, y ∈ D ×ˢ univ := by
    apply (Measure.ae_prod_iff_ae_ae (ho.measurableSet.prod MeasurableSet.univ)).mpr
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact Eventually.of_forall fun _ => ⟨hx,mem_univ _⟩
  have hU : AEStronglyMeasurable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have hm := hcont.aestronglyMeasurable (μ := PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T)
      (ho.measurableSet.prod MeasurableSet.univ)
    rwa [Measure.restrict_eq_self_of_ae_mem hmem] at hm
  have hV : AEStronglyMeasurable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => V (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
    have hm := hweak.toHasLocalEnergy.value_aestronglyMeasurable
    rw [←PParabolic.Equation.Internal.LocalEnergy.Weak.map_spaceTimeMeasure D b T] at hm
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.measurableEmbedding_includeTime (n := n) b T).aestronglyMeasurable_map_iff.mp hm
  obtain ⟨M,hM⟩ := hbound
  have hUb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ‖U y‖ ≤ M := by
    filter_upwards [hmem] with y hy
    exact hM y hy.1
  have hVb : ∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, ‖V (y.1,y.2.val)‖ ≤ M := by
    filter_upwards [horder,hUb] with y hy hUy
    rw [Real.norm_of_nonneg hy.1]
    exact hy.2.trans ((le_abs_self _).trans hUy)
  have hUi : Integrable U (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (MemLp.of_bound (p := 1) hU M hUb).integrable (by norm_num)
  have hVi : Integrable (fun y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T => V (y.1,y.2.val))
      (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) :=
    (MemLp.of_bound (p := 1) hV M hVb).integrable (by norm_num)
  have hsec := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae horder)
  have hsecU := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hUb)
  have hcmp : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (∫ x, V (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D := by
    filter_upwards [hsec,hVi.prod_left_ae,hUi.prod_left_ae] with t ht hVit hUit
    exact integral_mono_ae hVit hUit (ht.mono fun _ hx => hx.2)
  have hlo : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, 0 ≤ ∫ x, V (x,t.val) ∂PParabolic.FunctionSpaces.spatialMeasure D :=
    hsec.mono fun _ ht => integral_nonneg_of_ae (ht.mono fun _ hx => hx.1)
  have hup : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D) ≤ (PParabolic.FunctionSpaces.spatialMeasure D).real univ*M := by
    filter_upwards [hsecU,hUi.prod_left_ae] with t ht hUit
    have hm := integral_mono_ae hUit (integrable_const M)
      (ht.mono fun _ hx => (le_abs_self _).trans hx)
    simpa only [integral_const, smul_eq_mul] using hm
  rw [Wiener.Necessity.essSup_timeMeasure]
  exact essSup_mono_ae hcmp (isCoboundedUnder_le_of_eventually_le _ hlo) ⟨_,hup⟩
private theorem exists_replacement_with_mass_order
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp2 : 2 < p.val)
    (R : ℝ) (hR : 0 < R) (b T : ℝ) (hbt : b < T) :
    let D := PParabolic.euclideanBall (n := n) (4*R)
    let ho := PParabolic.Analysis.isOpen_euclideanBall (n := n) (4*R)
    let hb := PParabolic.Analysis.isBounded_euclideanBall (n := n) (4*R)
    let hp := PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp2
    ∀ (u : PParabolic.FunctionSpaces.Evolution.HPath D b T) (U : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ)
      (f : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T → ℝ),
      ContinuousOn U (D ×ˢ Set.univ) →
      (∃ M : ℝ, ∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → |U y| ≤ M) →
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => U (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (PParabolic.FunctionSpaces.Evolution.HPath.interior u t : PParabolic.Space n → ℝ)) →
      (∀ y : PParabolic.Space n × PParabolic.FunctionSpaces.Evolution.Time b T, y.1 ∈ D → 0 ≤ U y) →
      MemLp f ⊤ (PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) →
      (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T, 0 ≤ f y) →
      (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
        ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
          PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp u z d ∧
          PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp f z d) →
      ∃ v : PParabolic.FunctionSpaces.Evolution.HPath D b T,
        v (PParabolic.FunctionSpaces.Evolution.initialTime hbt) = u (PParabolic.FunctionSpaces.Evolution.initialTime hbt) ∧
        PParabolic.FunctionSpaces.Internal.Legacy.Evolution.HasLateralAgreement hn p ho hb hp v u ∧
        (∃ z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho,
          ∃ d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb,
            PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp v z d ∧
            PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d) ∧
        ∃ V : PParabolic.Space n × ℝ → ℝ, ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
          PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G ∧
          (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
            (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
              (PParabolic.FunctionSpaces.Evolution.HPath.interior v t : PParabolic.Space n → ℝ)) ∧
          (∀ᵐ y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T,
            0 ≤ V (y.1,y.2.val) ∧ V (y.1,y.2.val) ≤ U y) ∧
          essSup (fun t : ℝ => ∫ x in D, V (x,t)) (volume.restrict (Ioo b T)) ≤
            essSup (fun t : PParabolic.FunctionSpaces.Evolution.Time b T => ∫ x, U (x,t) ∂PParabolic.FunctionSpaces.spatialMeasure D)
              (PParabolic.FunctionSpaces.Evolution.timeMeasure b T) + (∫ y, f y ∂PParabolic.FunctionSpaces.Evolution.spaceTimeMeasure D b T) := by
  dsimp only
  intro u U f hcont hbound hshare hnonneg hf hf0 henergy
  obtain ⟨v,hinit,hlat,henergyV,V,G,hweak,hshareV,horder⟩ :=
    exists_replacement_with_raw_order n hn p hp2 R hR b T hbt
      u U f hcont hbound hshare hnonneg hf hf0 henergy
  have hmass := PParabolic.Regularity.Internal.Necessity.raw_replacement_mass_bound n p R b T hbt U V G hcont hbound hweak horder
  refine ⟨v,hinit,hlat,henergyV,V,G,hweak,hshareV,horder,?_⟩
  exact hmass.trans (le_add_of_nonneg_right (integral_nonneg_of_ae hf0))
/-- The precise time exponents in the homogeneous weighted-energy and Holder calculation. -/
lemma _root_.PParabolic.Regularity.Internal.Necessity.homogeneous_flux_exponents (n : ℕ) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    let lambda := (n : ℝ)*(p.val-2)+p.val
    let beta := (p.val-2)/(2*(p.val-1))
    let gamma := 1/(2*(p.val-1))
    0 < lambda ∧ 0 < gamma-(n:ℝ)*beta/lambda ∧
      gamma-(n:ℝ)*beta/lambda = p.val/(2*(p.val-1)*lambda) ∧
      (1-beta)*(p.val-1) = p.val/2 ∧ gamma*(p.val-1) = 1/2 ∧
      (1+p.val*beta/lambda)*((p.val-1)/p.val) +
        (1+p.val*(p.val-2)/(2*lambda))/p.val = 1+(p.val-2)/lambda ∧
      (gamma-(n:ℝ)*beta/lambda)*((p.val-1)/p.val) +
        (p.val/(2*lambda))/p.val = 1/lambda := by
  let lambda := (n : ℝ)*(p.val-2)+p.val
  have hp1 : 0 < p.val-1 := by linarith
  have hl : 0 < lambda := add_pos_of_nonneg_of_pos
    (mul_nonneg (Nat.cast_nonneg n) (by linarith)) p.pos
  have he : 1/(2*(p.val-1)) - (n:ℝ)*((p.val-2)/(2*(p.val-1)))/lambda =
      p.val/(2*(p.val-1)*lambda) := by
    field_simp [hp1.ne',hl.ne']
    dsimp [lambda]
    ring
  refine ⟨hl,?_,he,?_,?_,?_,?_⟩
  · rw [he]
    exact div_pos p.pos (mul_pos (mul_pos (by norm_num) hp1) hl)
  · field_simp [hp1.ne']
    ring
  · field_simp [hp1.ne']
  · field_simp [hp1.ne',hl.ne',p.pos.ne']
    ring
  · rw [he]
    dsimp only [lambda] at hl ⊢
    field_simp [hp1.ne',hl.ne',p.pos.ne']
    ring
/-- Holder combines the two source homogeneous-flux monomials with no scale-dependent loss. -/
lemma _root_.PParabolic.Regularity.Internal.Necessity.homogeneous_flux_holder_monomials (n : ℕ) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (T S : ℝ) (hT : 0 < T) (hS : 0 < S) :
    let lambda := (n : ℝ)*(p.val-2)+p.val
    let beta := (p.val-2)/(2*(p.val-1))
    let gamma := 1/(2*(p.val-1))
    (S^(1+p.val*beta/lambda)*T^(gamma-(n:ℝ)*beta/lambda))^((p.val-1)/p.val) *
      (S^(1+p.val*(p.val-2)/(2*lambda))*T^(p.val/(2*lambda)))^(1/p.val) =
      T^(1/lambda)*S^(1+(p.val-2)/lambda) := by
  dsimp only
  obtain ⟨_,_,_,_,_,hsexp,htexp⟩ := PParabolic.Regularity.Internal.Necessity.homogeneous_flux_exponents n p hp
  rw [Real.mul_rpow (Real.rpow_nonneg hS.le _) (Real.rpow_nonneg hT.le _),
    Real.mul_rpow (Real.rpow_nonneg hS.le _) (Real.rpow_nonneg hT.le _)]
  simp only [← Real.rpow_mul hS.le, ← Real.rpow_mul hT.le]
  have hs : (1+p.val*((p.val-2)/(2*(p.val-1)))/((n:ℝ)*(p.val-2)+p.val))*((p.val-1)/p.val) +
      (1+p.val*(p.val-2)/(2*((n:ℝ)*(p.val-2)+p.val)))*(1/p.val) =
        1+(p.val-2)/((n:ℝ)*(p.val-2)+p.val) := by simpa only [div_eq_mul_inv,one_mul] using hsexp
  have ht : (1/(2*(p.val-1))-(n:ℝ)*((p.val-2)/(2*(p.val-1)))/((n:ℝ)*(p.val-2)+p.val))*((p.val-1)/p.val) +
      (p.val/(2*((n:ℝ)*(p.val-2)+p.val)))*(1/p.val) =
        1/((n:ℝ)*(p.val-2)+p.val) := by simpa only [div_eq_mul_inv,one_mul] using htexp
  rw [← hs,← ht,Real.rpow_add hS,Real.rpow_add hT]
  ring

/-- The positive source time exponent gives its exact integral at the lower endpoint. -/
private lemma homogeneous_flux_time_integral (T a : ℝ) (hT : 0 < T) (ha : 0 < a) :
    (∫ t in Ioo 0 T, t^(a-1)) = T^a/a := by
  have h := integral_rpow (a := (0 : ℝ)) (b := T)
    (r := a-1) (Or.inl (by linarith : -1 < a-1))
  rw [intervalIntegral.integral_of_le hT.le,integral_Ioc_eq_integral_Ioo] at h
  simpa only [sub_add_cancel,Real.zero_rpow ha.ne',sub_zero] using h

/-- A full homogeneous energy witness supplies a raw representative retaining GLOBAL energy. -/
theorem _root_.PParabolic.Regularity.Internal.Necessity.exists_raw_homogeneous_with_full_energy {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) {b T : ℝ} (hbt : b < T)
    (P : PParabolic.FunctionSpaces.Evolution.HPath D b T) (z : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.Sobolev p ho)
    (d : PParabolic.FunctionSpaces.Evolution.Time b T → PParabolic.FunctionSpaces.Evolution.DirichletDual hn p ho hb)
    (hE : PParabolic.FunctionSpaces.Internal.Legacy.Evolution.IsFullEnergyWitness hn p ho hb hp P z d)
    (heq : PParabolic.Equation.Internal.Legacy.Replacement.SatisfiesForcedEquation hn p ho hb hp (fun _ => 0) z d) :
    ∃ (V : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T V G ∧
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D b T V G ∧
      (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
        (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n)) := by
  obtain ⟨V,G,hraw,hs⟩ := PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.exists_raw_energy_of_profile ho hb z hE.1
  have hshare : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P.interior t : PParabolic.Space n → ℝ) ∧
      (fun x => G (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] ((z t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) := by
    filter_upwards [hs,hE.2.2.1] with t ht hPt
    exact ⟨ht.1.trans hPt,ht.2⟩
  refine ⟨V,G,hraw,⟨(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := hraw)),?_⟩,hshare⟩
  intro phi
  exact PParabolic.Regularity.Internal.LocalEnergy.Upper.Energy.fullEnergy_joint_equation hn p ho hb hp hbt P z d
    hE heq V G hraw hshare phi
end Wiener.Necessity
