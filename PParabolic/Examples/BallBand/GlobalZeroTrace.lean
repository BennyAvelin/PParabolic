/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Examples.BallBand.EnergyBound
public import PParabolic.FunctionSpaces.Sobolev.Dirichlet.DirichletBanach
public import PParabolic.Equation.Weak.Basic.Profiles
namespace Wiener
end Wiener
namespace Wiener.Examples
end Wiener.Examples
namespace Wiener.Examples.BallBand
end Wiener.Examples.BallBand

public section
noncomputable section
open Set MeasureTheory Filter Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
namespace Wiener.Examples.BallBand

private theorem coherent_value_glue {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [Countable ι] (μ : Measure α)
    (C : ι → Set α) (hC : ∀ i, MeasurableSet (C i)) (f : ι → α → E)
    (hf : ∀ i, AEStronglyMeasurable (f i) (μ.restrict (C i)))
    (heq : ∀ i j, f i =ᵐ[μ.restrict (C i ∩ C j)] f j) :
    ∃ G : α → E, AEStronglyMeasurable G (μ.restrict (⋃ i, C i)) ∧
      ∀ i, G =ᵐ[μ.restrict (C i)] f i := by
  classical
  let G : α → E := fun y => if h : ∃ i, y ∈ C i then f h.choose y else 0
  have hG (j : ι) : G =ᵐ[μ.restrict (C j)] f j := by
    have hall : ∀ᵐ y ∂μ, ∀ i, y ∈ C j ∩ C i → f j y = f i y :=
      ae_all_iff.mpr (fun i => (ae_restrict_iff' ((hC j).inter (hC i))).mp (heq j i))
    apply (ae_restrict_iff' (hC j)).mpr
    filter_upwards [hall] with y hy hyj
    have hx : ∃ i, y ∈ C i := ⟨j, hyj⟩
    simp only [G, dif_pos hx]
    exact (hy hx.choose ⟨hyj, hx.choose_spec⟩).symm
  refine ⟨G, aestronglyMeasurable_iUnion_iff.mpr (fun i => (hf i).congr (hG i).symm), hG⟩


/-- Global integrable gradient and consistent finite-horizon zero traces give
one genuine global Bochner zero-trace profile. The source-space norm equivalence
uses Poincare on the bounded domain.
-/
theorem _root_.PParabolic.Examples.Internal.Examples.BallBand.ballBand_global_zero_trace
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (b c : ℝ) (_hbc : b < c)
    (u : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hE : ∀ T : ℝ, c < T → PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b T u H)
    (hHint : Integrable (fun z => ‖H z‖ ^ p.val) (volume.restrict (D ×ˢ Ioi b)))
    (htrace : ∀ T : ℝ, c < T → ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p ho,
      MemLp z p.q (volume.restrict (Ioo b T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo b T),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t)) :
    ∃ z : ℝ → PParabolic.FunctionSpaces.ZeroTraceClass p ho,
      MemLp z p.q (volume.restrict (Ioi b)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi b),
        ((z t).val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => u (x,t) := by
  classical
  let instSpatialFinite : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let top : ℕ → ℝ := fun j => c+(j:ℝ)+1
  have ht (j : ℕ) : c < top j := by dsimp [top]; have := Nat.cast_nonneg (α := ℝ) j; linarith
  let I : ℕ → Set ℝ := fun j => Ioo b (top j)
  have hcover : (⋃ j, I j) = Ioi b := by
    ext t
    simp only [mem_iUnion, I, mem_Ioo, mem_Ioi]
    constructor
    · rintro ⟨j,hb,_hT⟩; exact hb
    · intro hb
      obtain ⟨j,hj⟩ := exists_nat_gt (t-c)
      exact ⟨j,hb,by dsimp [top]; linarith⟩
  choose z hz hzvalue using fun j => htrace (top j) (ht j)
  choose W hW hWsections using fun j => (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := (hE (top j) (ht j))) ho hb)
  have hzgrad (j : ℕ) : ∀ᵐ t ∂volume.restrict (I j),
      ((z j t).val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => H (x,t) := by
    filter_upwards [hzvalue j,hWsections j] with t hzt hWt
    have heq : PParabolic.FunctionSpaces.ZeroTraceClass.toSobolev p ho (z j t) = W j t :=
      PParabolic.Sobolev.value_injective p ho (Lp.ext (hzt.trans hWt.1.symm))
    have heqG : (z j t).val.snd = (W j t).val.snd := congrArg (fun w : PParabolic.Sobolev p ho => w.val.snd) heq
    rw [heqG]
    exact hWt.2
  let e : PParabolic.FunctionSpaces.DirichletSpace hn p ho hb ≃L[ℝ] PParabolic.FunctionSpaces.ZeroTraceClass p ho := PParabolic.FunctionSpaces.DirichletSpace.classContinuousLinearEquiv
  let Z : ℕ → ℝ → PParabolic.FunctionSpaces.DirichletSpace hn p ho hb := fun j t => e.symm (z j t)
  have hZ (j : ℕ) : MemLp (Z j) p.q (volume.restrict (I j)) :=
    (hz j).continuousLinearMap_comp e.symm.toContinuousLinearMap
  have hZclass (j : ℕ) (t : ℝ) : (Z j t).toClass = z j t := by
    exact PParabolic.FunctionSpaces.DirichletSpace.toClass_fromClass (z j t)
  have hpair (i j : ℕ) : Z i =ᵐ[volume.restrict (I i ∩ I j)] Z j := by
    filter_upwards [(hzvalue i).filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl)),
      (hzvalue j).filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))] with t hit hjt
    apply PParabolic.FunctionSpaces.DirichletSpace.scalarLp_injective
    change (Z i t).toClass.val.fst = (Z j t).toClass.val.fst
    rw [hZclass,hZclass]
    exact Lp.ext (hit.trans hjt.symm)
  obtain ⟨V,hVm,hVeq⟩ := Wiener.Examples.BallBand.coherent_value_glue volume I (fun _ => measurableSet_Ioo) Z
    (fun j => (hZ j).aestronglyMeasurable) hpair
  rw [hcover] at hVm
  have hVsections : ∀ᵐ t ∂volume.restrict (Ioi b),
      ((V t).scalarLp : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => u (x,t)) ∧
      ((V t).gradientLp : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun x => H (x,t)) := by
    rw [← hcover]
    apply (ae_restrict_iUnion_iff I _).mpr
    intro j
    filter_upwards [hVeq j,hzvalue j,hzgrad j] with t hV hvalue hgrad
    rw [hV]
    change ((Z j t).toClass.val.fst : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _ ∧
      ((Z j t).toClass.val.snd : PParabolic.Space n → PParabolic.HilbertVec n) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] _
    rw [hZclass]
    exact ⟨hvalue,hgrad⟩
  have hHprod : Integrable (fun z => ‖H z‖ ^ p.val)
      ((PParabolic.FunctionSpaces.spatialMeasure D).prod (volume.restrict (Ioi b))) := by
    rwa [Measure.volume_eq_prod,← Measure.prod_restrict] at hHint
  have hnorm : (fun t => ‖V t‖ ^ p.val) =ᵐ[volume.restrict (Ioi b)]
      (fun t => ∫ x, ‖H (x,t)‖ ^ p.val ∂PParabolic.FunctionSpaces.spatialMeasure D) := by
    filter_upwards [hVsections] with t ht
    rw [PParabolic.FunctionSpaces.DirichletSpace.norm_eq_gradient,PParabolic.Analysis.Internal.lp_norm_rpow_integral p]
    exact integral_congr_ae (ht.2.mono fun x hx => congrArg (fun v : PParabolic.HilbertVec n => ‖v‖ ^ p.val) hx)
  have hnormint : Integrable (fun t => ‖V t‖ ^ p.val) (volume.restrict (Ioi b)) :=
    hHprod.integral_prod_right.congr hnorm.symm
  have hV : MemLp V p.q (volume.restrict (Ioi b)) := by
    apply (integrable_norm_rpow_iff hVm (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal p.pos.le] using hnormint
  refine ⟨fun t => e (V t),hV.continuousLinearMap_comp e.toContinuousLinearMap,?_⟩
  filter_upwards [hVsections] with t ht
  exact ht.1

/-- Equality of measurable raw fields follows from their spatial sections.
-/
theorem _root_.PParabolic.Examples.BallBand.ballBand_eq_on_cylinder_of_sections {n : ℕ}
    (D : Set (PParabolic.Space n)) (b T : ℝ) (v w : PParabolic.Space n × ℝ → ℝ)
    (hv : AEStronglyMeasurable v (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hw : AEStronglyMeasurable w (volume.restrict (PParabolic.spaceTimeCylinder D b T)))
    (hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T, (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
      (fun x => w (x,t.val))) :
    v =ᵐ[volume.restrict (PParabolic.spaceTimeCylinder D b T)] w := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D b T = volume.restrict (PParabolic.spaceTimeCylinder D b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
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
  have hlo := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    _ _ hvm hwm (hs.mono fun _ ht => ht.mono fun _ hx => hx.le)
  have hhi := PParabolic.Regularity.Internal.Necessity.ae_prod_le_of_ae_sections (PParabolic.FunctionSpaces.spatialMeasure D) (PParabolic.FunctionSpaces.Evolution.timeMeasure b T)
    _ _ hwm hvm (hs.mono fun _ ht => ht.mono fun _ hx => hx.ge)
  rw [← hμ]
  apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spaceTimeMeasure_iff.mp
  filter_upwards [hlo,hhi] with z hlo hhi
  exact le_antisymm hlo hhi

end Wiener.Examples.BallBand
