/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.FunctionSpaces.Sobolev.ZeroTraceClosure
public import PParabolic.FunctionSpaces.Sobolev.BoundaryTrace.SmoothDensity.Localization
public import PParabolic.FunctionSpaces.Sobolev.Restriction.ZeroExtension
public import PParabolic.FunctionSpaces.Sobolev.Truncation.LocalCompactSupport
public import PParabolic.FunctionSpaces.Sobolev.CompactSobolevLocality
public import PParabolic.Equation.Weak.TruncatedEnergy
public import PParabolic.Equation.Weak.WeakTruncation
public import PParabolic.Equation.Weak.Affine.AddConstant
public import PParabolic.Equation.Operator.Euler.FluxCalculus
public import PParabolic.Equation.Weak.PrimitiveDifference.Restoration
public import PParabolic.FunctionSpaces.Sobolev.LipschitzSobolevComposition
import Mathlib.Topology.Piecewise
public import PParabolic.Analysis.LipschitzBoundary
public import PParabolic.Equation.Weak.RawCoherentAdapters
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.HasEnergyOn
end Wiener.LocalEnergy.Weak.HasEnergyOn
namespace Wiener.LocalEnergy.Weak.HasLocalEnergy
end Wiener.LocalEnergy.Weak.HasLocalEnergy
namespace Wiener.LocalEnergy.Weak.IsLocalWeakSubsolution
end Wiener.LocalEnergy.Weak.IsLocalWeakSubsolution
namespace Wiener.LocalEnergy.Weak.IsWeakSolutionOn
end Wiener.LocalEnergy.Weak.IsWeakSolutionOn
namespace Wiener.LocalEnergy.Weak.IsWeakSubsolutionOn
end Wiener.LocalEnergy.Weak.IsWeakSubsolutionOn

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak

/-- Local positive-part spatial chain rule with the strict source mask. -/
private theorem weakGradient_positive_part {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (w : PParabolic.FunctionSpaces.W1pFunction D p.q) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => max (w x) 0)
      (fun x i => if 0 < w x then w.grad x i else 0) := by
  let F := fun r : ℝ => max r 0
  have hF : LipschitzWith 1 F := LipschitzWith.id.max_const 0
  have hder (r : ℝ) (hr : r ≠ 0) : deriv F r = if 0 < r then 1 else 0 := by
    by_cases hp : 0 < r
    · have he : F =ᶠ[𝓝 r] (fun t => t) := by
        filter_upwards [Ioi_mem_nhds hp] with t ht
        exact max_eq_left ht.le
      rw [((hasDerivAt_id r).congr_of_eventuallyEq he).deriv,if_pos hp]
    · have hn : r < 0 := lt_of_le_of_ne (le_of_not_gt hp) hr
      have he : F =ᶠ[𝓝 r] (fun _ => (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hn] with t ht
        exact max_eq_right ht.le
      rw [((hasDerivAt_const r 0).congr_of_eventuallyEq he).deriv,if_neg hp]
  have hw := PParabolic.FunctionSpaces.Internal.lipschitz_weakGradient D hD hb p w F 1 hF
  apply (PParabolic.FunctionSpaces.HasWeakGradientOn.Internal.congr_ae (hu := hw) EventuallyEq.rfl)
  intro i
  have hz := PParabolic.FunctionSpaces.Internal.sobolev_gradient_zero_on_null_preimage D hD hb p w {0} (measure_singleton _)
  filter_upwards [hz] with x hx
  by_cases h0 : w x = 0
  · have hg := hx (by simpa only [mem_singleton_iff] using h0)
    have hi : w.grad x i = 0 := congrFun hg i
    rw [hi,mul_zero]
    split_ifs <;> rfl
  · rw [hder (w x) h0]
    split_ifs <;> simp only [one_mul,zero_mul]

/-- The spatial Sobolev maximum has the source's actual branch gradient. -/
private theorem weakGradient_max {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (u v : PParabolic.FunctionSpaces.W1pFunction D p.q) :
    PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => max (u x) (v x))
      (fun x i => if v x < u x then u.grad x i else v.grad x i) := by
  have hneg : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => -v x) (fun x i => -v.grad x i) := by
    simpa only [neg_one_smul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1 : ℝ) v.hasWeakGradient
  have hsub : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u x-v x)
      (fun x i => u.grad x i-v.grad x i) := by
    simpa only [sub_eq_add_neg,Pi.neg_apply] using PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p
      u.memLp v.memLp.neg u.gradMemLp (fun i => (v.gradMemLp i).neg)
      u.hasWeakGradient hneg
  let w : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => u x-v x
      grad := fun x i => u.grad x i-v.grad x i
      memLp := u.memLp.sub v.memLp
      gradMemLp := fun i => (u.gradMemLp i).sub (v.gradMemLp i)
      hasWeakGradient := hsub }
  have hpos := weakGradient_positive_part p D hD hb w
  have hpm : MemLp (fun x => max (w x) 0) p.q (volume.restrict D) :=
    (LipschitzWith.id.max_const (0 : ℝ)).comp_memLp (max_self 0) w.memLp
  have hm : NullMeasurableSet {x | 0 < w x} (volume.restrict D) :=
    nullMeasurableSet_lt aemeasurable_const w.memLp.aestronglyMeasurable.aemeasurable
  have hgm (i : Fin n) : MemLp
      (fun x => if 0 < w x then w.grad x i else 0) p.q (volume.restrict D) := by
    apply (w.gradMemLp i).norm.mono'
    · exact (w.gradMemLp i).aestronglyMeasurable.indicator₀ hm
    · filter_upwards with x
      split_ifs
      · exact le_rfl
      · simpa only [norm_zero] using norm_nonneg (w.grad x i)
  have hadd := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p v.memLp hpm v.gradMemLp hgm v.hasWeakGradient hpos
  have heval : (fun x => v x+max (w x) 0) = (fun x => max (u x) (v x)) := by
    funext x
    dsimp only [w]
    rcases le_total (u x) (v x) with hle | hle
    · rw [max_eq_right (sub_nonpos.mpr hle),add_zero,max_eq_right hle]
    · rw [max_eq_left (sub_nonneg.mpr hle),max_eq_left hle]
      ring
  have hegrad : (fun x i => v.grad x i+(if 0 < w x then w.grad x i else 0)) =
      (fun x i => if v x < u x then u.grad x i else v.grad x i) := by
    funext x i
    change v.grad x i+(if 0 < u x-v x then u.grad x i-v.grad x i else 0) = _
    simp only [sub_pos]
    split_ifs <;> ring
  rw [heval,hegrad] at hadd
  exact hadd

/-- Raw local energy of the maximum is produced from the two original energy states. -/
private theorem hasEnergyOn_max {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} {u v : PParabolic.Space n × ℝ → ℝ} {Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v Gv) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (fun z => max (u z) (v z))
      (fun z => if v z < u z then Gu z else Gv z) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hval : MemLp (fun z => max (u z) (v z)) p.q μ := by
    have hp := (LipschitzWith.id.max_const (0 : ℝ)).comp_memLp
      (max_self 0) (hu.value_memLp.sub hv.value_memLp)
    have he : (fun z => v z+max (u z-v z) 0) = (fun z => max (u z) (v z)) := by
      funext z
      by_cases hh : u z ≤ v z
      · rw [max_eq_right (sub_nonpos.mpr hh),add_zero,max_eq_right hh]
      · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hh)),max_eq_left (le_of_not_ge hh)]
        ring
    exact he ▸ hv.value_memLp.add hp
  have hm : NullMeasurableSet {z | v z < u z} μ :=
    nullMeasurableSet_lt hv.value_memLp.aestronglyMeasurable.aemeasurable hu.value_memLp.aestronglyMeasurable.aemeasurable
  have hgm : AEStronglyMeasurable (fun z => if v z < u z then Gu z else Gv z) μ := by
    apply (hv.gradient_memLp.aestronglyMeasurable.add ((hu.gradient_memLp.aestronglyMeasurable.sub hv.gradient_memLp.aestronglyMeasurable).indicator₀ hm)).congr
    filter_upwards with z
    change Gv z+({z | v z < u z}.indicator (Gu-Gv)) z = _
    by_cases hh : v z < u z
    · rw [Set.indicator_of_mem (s := {z | v z < u z}) hh, if_pos hh]
      change Gv z+(Gu z-Gv z) = Gu z
      abel
    · rw [Set.indicator_of_notMem (s := {z | v z < u z}) hh, if_neg hh,add_zero]
  have hgrad : MemLp (fun z => if v z < u z then Gu z else Gv z) p.q μ := by
    apply (hu.gradient_memLp.norm.add hv.gradient_memLp.norm).mono' hgm
    filter_upwards with z
    split_ifs
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  refine ⟨hval,hgrad,?_⟩
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hu.value_memLp,PParabolic.Analysis.Internal.ae_memLp_sections p hv.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hu.gradient_memLp,PParabolic.Analysis.Internal.ae_memLp_sections p hv.gradient_memLp,
    hu.weakGradient,hv.weakGradient] with t hut hvt hGut hGvt hwt hwvt
  let wu : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => u (x,t)
      grad := fun x i => Gu (x,t) i
      memLp := hut
      gradMemLp := fun i => hGut.eval_piLp i
      hasWeakGradient := hwt }
  let wv : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => v (x,t)
      grad := fun x i => Gv (x,t) i
      memLp := hvt
      gradMemLp := fun i => hGvt.eval_piLp i
      hasWeakGradient := hwvt }
  have hw := weakGradient_max p D hD hb wu wv
  have he : (fun x i => if v (x,t) < u (x,t) then Gu (x,t) i else Gv (x,t) i) =
      (fun x i => (if v (x,t) < u (x,t) then Gu (x,t) else Gv (x,t)) i) := by
    funext x i
    split_ifs <;> rfl
  change PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => max (u (x,t)) (v (x,t)))
    (fun x i => if v (x,t) < u (x,t) then Gu (x,t) i else Gv (x,t) i) at hw
  rw [he] at hw
  exact hw

/-- Original local subsolution data produce both energy carriers of their actual maximum. -/
private theorem weak_subsolution_max_energy_carriers {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (u v : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSubsolution p U u) (hv : PParabolic.IsWeakSubsolution p U v) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p U (fun z => max (u z) (v z)) ∧
      ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
        PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U (fun z => max (u z) (v z)) G := by
  obtain ⟨Gu,hGu,_hueq⟩ := hu.2
  obtain ⟨Gv,hGv,_hveq⟩ := hv.2
  let G := fun z => if v z < u z then Gu z else Gv z
  have hm : NullMeasurableSet {z | v z < u z} (volume.restrict U) :=
    nullMeasurableSet_lt hv.1.1.aemeasurable hu.1.1.aemeasurable
  have hGm : AEStronglyMeasurable G (volume.restrict U) := by
    apply (hGv.1.add ((hGu.1.sub hGv.1).indicator₀ hm)).congr
    filter_upwards with z
    change Gv z+({z | v z < u z}.indicator (Gu-Gv)) z = _
    by_cases hh : v z < u z
    · rw [Set.indicator_of_mem (s := {z | v z < u z}) hh]
      change Gv z+(Gu z-Gv z) = if v z < u z then Gu z else Gv z
      rw [if_pos hh]
      abel
    · rw [Set.indicator_of_notMem (s := {z | v z < u z}) hh,add_zero]
      change Gv z = if v z < u z then Gu z else Gv z
      rw [if_neg hh]
  have henergy (D : Set (PParabolic.Space n)) (ho : IsOpen D) (a b : ℝ) (hab : a < b)
      (hc : IsCompact (closure (PParabolic.spaceTimeCylinder D a b))) (hsub : closure (PParabolic.spaceTimeCylinder D a b) ⊆ U) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (fun z => max (u z) (v z)) G := by
    exact hasEnergyOn_max ho (PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hab hc)
      (hGu.2 D ho a b hab hc hsub) (hGv.2 D ho a b hab hc hsub)
  refine ⟨⟨continuous_max.comp_aestronglyMeasurable (hu.1.1.prodMk hv.1.1),?_⟩,
    G,hGm,henergy⟩
  intro D ho a b hab hc hsub
  obtain ⟨z,hz,hzu⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := (henergy D ho a b hab hc hsub)) ho
    (PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hab hc))
  exact ⟨z,hz,hzu.mono (fun _ h => h.1)⟩

/-- The finite maximum of the actual continuous functions is continuous. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.continuousOn_finite_max {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : Set (PParabolic.Space n × ℝ)) (v : ι → PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ i, ContinuousOn (v i) S) :
    ContinuousOn (fun z => Finset.univ.sup' Finset.univ_nonempty (fun i => v i z)) S :=
  ContinuousOn.finset_sup'_apply Finset.univ_nonempty (fun i _ => hv i)

/-- The interface and bottom order imply continuity of the literal paste, including its top. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.continuous_box_max_paste_geometry {n : ℕ}
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ)
    (lo hi : PParabolic.Space n) (hsub : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆ D)
    (v q : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hqC : ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b))
    (hbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q z ≤ v z) :
    let P := fun z : PParabolic.Space n × ℝ =>
      @ite ℝ (z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc a b)
        (Classical.propDecidable _) (max (v z) (q z)) (v z)
    ContinuousOn P (closure D ×ˢ Icc a b) ∧
      (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), P z = v z) := by
  classical
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  let C := closure D ×ˢ Icc a b
  let S := E ×ˢ Ioi a
  have hE : IsOpen E := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hS : IsOpen S := hE.prod isOpen_Ioi
  have hcl : closure S = closure E ×ˢ Ici a := by
    rw [closure_prod_eq, closure_Ioi]
  have hleft : ContinuousOn (fun z => max (v z) (q z)) (C ∩ closure S) := by
    apply (hvC.mono inter_subset_left).sup'
    apply hqC.mono
    intro z hz
    exact ⟨(hcl ▸ hz.2).1,hz.1.2⟩
  have hinterface : ∀ z ∈ C ∩ frontier S, max (v z) (q z) = v z := by
    intro z hz
    have hzc : z ∈ closure E ×ˢ Ici a := hcl ▸ frontier_subset_closure hz.2
    have hznot : z ∉ S := by
      rw [hS.frontier_eq] at hz
      exact hz.2.2
    apply max_eq_left
    apply hbd
    by_cases hx : z.1 ∈ E
    · have ht : z.2 = a := by
        have hh : ¬a < z.2 := fun hh => hznot ⟨hx,hh⟩
        exact le_antisymm (le_of_not_gt hh) hzc.2
      exact Or.inl ⟨hzc.1,ht⟩
    · apply Or.inr
      exact ⟨by rw [hE.frontier_eq]; exact ⟨hzc.1,hx⟩,hz.1.2⟩
  have hcont : ContinuousOn
      (fun z => if z ∈ S then max (v z) (q z) else v z) C :=
    hleft.if hinterface (hvC.mono inter_subset_left)
  constructor
  · apply hcont.congr
    intro z hz
    have he : (z.1 ∈ E ∧ z.2 ∈ Ioc a b) ↔ z ∈ S := by
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hz.2.2⟩⟩
    dsimp only
    by_cases hs : z ∈ S
    · have ha : z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc a b := he.mpr hs
      simp only [if_pos hs,if_pos ha]
    · have ha : ¬(z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc a b) :=
        fun ha => hs (he.mp ha)
      simp only [if_neg hs,if_neg ha]
  · intro z hz
    have hnot : ¬(z.1 ∈ E ∧ z.2 ∈ Ioc a b) := by
      intro hh
      rcases hz with hz | hz
      · have ht : z.2 = a := hz.2
        exact (lt_irrefl a) (ht ▸ hh.2.1)
      · have hxnot : z.1 ∉ D := by
          rw [hD.frontier_eq] at hz
          exact hz.1.2
        exact hxnot (hsub hh.1)
    exact if_neg hnot

/-- Linear raw energy of the actual two-state difference. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} {u v : PParabolic.Space n × ℝ → ℝ} {Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v Gv) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (fun z => u z-v z) (fun z => Gu z-Gv z) := by
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  refine ⟨hu.value_memLp.sub hv.value_memLp,hu.gradient_memLp.sub hv.gradient_memLp,?_⟩
  filter_upwards [PParabolic.Analysis.Internal.ae_memLp_sections p hu.value_memLp,PParabolic.Analysis.Internal.ae_memLp_sections p hv.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hu.gradient_memLp,PParabolic.Analysis.Internal.ae_memLp_sections p hv.gradient_memLp,
    hu.weakGradient,hv.weakGradient] with t hut hvt hGut hGvt hwt hwvt
  have hn : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => -v (x,t)) (fun x i => -Gv (x,t) i) := by
    simpa only [neg_one_smul] using PParabolic.FunctionSpaces.Internal.weakGradient_smul (-1 : ℝ) hwvt
  simpa only [sub_eq_add_neg,Pi.neg_apply,PiLp.add_apply,PiLp.neg_apply] using
    PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p hut hvt.neg
      (fun i => hGut.eval_piLp i) (fun i => (hGvt.eval_piLp i).neg) hwt hn

/-- Real scalar multiplication preserves both raw energy fields and the actual gradient. -/
private theorem hasEnergyOn_smul {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {Gu : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (c : ℝ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (fun z => c*u z) (fun z => c • Gu z) := by
  refine ⟨hu.value_memLp.const_mul c,hu.gradient_memLp.const_smul c,?_⟩
  filter_upwards [hu.weakGradient] with t ht
  simpa only [smul_eq_mul,PiLp.smul_apply] using PParabolic.FunctionSpaces.Internal.weakGradient_smul c ht

/-- The original open-domain predicate supplies the full raw source on an inner closed cylinder. -/
private theorem exists_inner_full_subsolution {n : ℕ} (p : PParabolic.Exponent)
    (Ω : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSubsolution p Ω u)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hc : IsCompact (closure D))
    (a b : ℝ) (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ Ω) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G ∧ PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b u G := by
  obtain ⟨G,hG,hineq⟩ := hu.2
  have hcl : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hab.ne]
  have hE := hG.2 D hD a b hab (hcl.symm ▸ hc.prod isCompact_Icc) (hcl ▸ hQ)
  refine ⟨G,hE,(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := hE)),?_⟩
  intro φ hφ
  have hs : PParabolic.spaceTimeCylinder D a b ⊆ Ω := fun z hz => hQ ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  let ψ : PParabolic.Analysis.smoothTestSubmodule Ω := ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hs⟩
  have hi := hineq ψ hφ
  have heq : (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val (fun hh => hz (ψ.property.2.2 hh))
  change (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) ≤ 0 at hi
  rw [heq] at hi
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p u G φ.property.2.2,← Measure.volume_eq_prod]
  exact hi

/-- The literal capped difference produces both complementary bounded test states
and their actual energy gradients, before either source PDE is tested. -/
private theorem complementary_averaged_difference_states {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b h ε : ℝ} {u v : PParabolic.Space n × ℝ → ℝ} {Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v Gv)
    (hh : 0 < h) (hε : 0 < ε) :
    let d := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b (fun z => v z-u z)
    let H := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b (fun z => Gv z-Gu z)
    let θ := fun z => ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (0-d z)
    let Gθ := fun z => ε⁻¹ • (if -ε < d z ∧ d z < 0 then -H z else 0)
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (b-h) θ Gθ ∧
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (b-h) (fun z => 1-θ z) (fun z => -Gθ z) ∧
      ∀ z, 0 ≤ θ z ∧ θ z ≤ 1 := by
  dsimp only
  let d := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b (fun z => v z-u z)
  let H := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b (fun z => Gv z-Gu z)
  let θ := fun z => ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (0-d z)
  let Gθ := fun z => ε⁻¹ • (if -ε < d z ∧ d z < 0 then -H z else 0)
  have hdiff := PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub hD hb hv hu
  have havg := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averaged_hasEnergyOn hb hdiff hh a (b-h)
  have hcap := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_lower (h := havg) hD hb 0 ε hε))
  have hθ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a (b-h) θ Gθ := by
    simpa only [θ,Gθ,d,H,zero_sub] using hasEnergyOn_smul hcap ε⁻¹
  have hcom := PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub hD hb (PParabolic.Equation.Internal.Comparison.constant_energy p hb a (b-h) 1) hθ
  refine ⟨hθ,?_,?_⟩
  · simpa only [θ,Gθ,d,H,zero_sub] using hcom
  · intro z
    have hc0 : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (0-d z) :=
      le_min hε.le (le_max_right _ _)
    have hcε : PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (0-d z) ≤ ε := min_le_left _ _
    refine ⟨mul_nonneg (inv_pos.mpr hε).le hc0,?_⟩
    change ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (0-d z) ≤ 1
    calc
      _ ≤ ε⁻¹*ε := mul_le_mul_of_nonneg_left hcε (inv_pos.mpr hε).le
      _ = 1 := inv_mul_cancel₀ hε.ne'

/-- The two ORIGINAL source inequalities admit the complementary tests constructed
from their averaged difference; no nonlinear admissibility or testing identity is assumed. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.paired_forward_max_tests {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b h ε : ℝ} {u v : PParabolic.Space n × ℝ → ℝ} {Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (Hu : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b u Gu) (Hv : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b v Gv)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v Gv)
    (hh : 0 < h) (hε : 0 < ε)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a (b-h)) (hη01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) :
    let d := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b (fun z => v z-u z)
    let H := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b (fun z => Gv z-Gu z)
    let θ := fun z => ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (0-d z)
    let Gθ := fun z => ε⁻¹ • (if -ε < d z ∧ d z < 0 then -H z else 0)
    let f₁ := fun z => η z*θ z
    let g₁ := fun z => η z • Gθ z+θ z • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
    let f₂ := fun z => η z*(1-θ z)
    let g₂ := fun z => η z • (-Gθ z)+(1-θ z) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η z
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let Q₁ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u)
    let Q₂ := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v)
    let F₁ := fun i z => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun y => PParabolic.Equation.pFlux p (Gu y) i) (z.1,t)) z.2
    let F₂ := fun i z => PParabolic.Analysis.Internal.movingTimeAverage h
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun y => PParabolic.Equation.pFlux p (Gv y) i) (z.1,t)) z.2
    (Integrable (fun z => Q₁ z*f₁ z) μ ∧
      (∀ i, Integrable (fun z => F₁ i z*g₁ z i) μ) ∧
      (∫ z, Q₁ z*f₁ z+∑ i, F₁ i z*g₁ z i ∂μ) ≤ 0) ∧
    (Integrable (fun z => Q₂ z*f₂ z) μ ∧
      (∀ i, Integrable (fun z => F₂ i z*g₂ z i) μ) ∧
      (∫ z, Q₂ z*f₂ z+∑ i, F₂ i z*g₂ z i ∂μ) ≤ 0) := by
  dsimp only
  let d := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue h a b (fun z => v z-u z)
  let H := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient h a b (fun z => Gv z-Gu z)
  let θ := fun z => ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (0-d z)
  let Gθ := fun z => ε⁻¹ • (if -ε < d z ∧ d z < 0 then -H z else 0)
  obtain ⟨hθ,hcom,hθ01⟩ := Wiener.LocalEnergy.Weak.complementary_averaged_difference_states hD hb hu hv hh hε
  have hbθ : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b-h), ‖θ z‖ ≤ 1 := by
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (hθ01 z).1]
    exact (hθ01 z).2
  have hbcom : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a (b-h), ‖1-θ z‖ ≤ 1 := by
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hθ01 z).2)]
    exact sub_le_self 1 (hθ01 z).1
  have hid : ∀ r : ℝ, |deriv (id : ℝ → ℝ) r| ≤ (1:ℝ) := by
    intro r
    simp only [deriv_id,abs_one,le_refl]
  have hdata₁ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_memLp hD hb hθ 1 hbθ η hη hcη hsη id contDiff_id hid
  have hdata₂ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_memLp hD hb hcom 1 hbcom η hη hcη hsη id contDiff_id hid
  have hw₁ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_spatialDistribution hD hb hθ 1 hbθ η hη hcη hsη id contDiff_id hid
  have hw₂ := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearTest_spatialDistribution hD hb hcom 1 hbcom η hη hcη hsη id contDiff_id hid
  have hf₁0 (z : PParabolic.Space n × ℝ) : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue η id θ z :=
    mul_nonneg (hη01 z).1 (hθ01 z).1
  have hf₂0 (z : PParabolic.Space n × ℝ) : 0 ≤ PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue η id (fun z => 1-θ z) z :=
    mul_nonneg (hη01 z).1 (sub_nonneg.mpr (hθ01 z).2)
  have hf₁B (z : PParabolic.Space n × ℝ) : ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue η id θ z‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hf₁0 z)]
    exact (mul_le_of_le_one_left (hθ01 z).1 (hη01 z).2).trans (hθ01 z).2
  have hf₂B (z : PParabolic.Space n × ℝ) : ‖PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue η id (fun z => 1-θ z) z‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hf₂0 z)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr (hθ01 z).2) (hη01 z).2).trans
      (sub_le_self 1 (hθ01 z).1)
  have hres₁ := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.source_forward_bounded_test_nonpos Hu hD hb hu hh
    (tsupport η) hcη hsη _ _ (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_support η id θ)
    hdata₁.1.aestronglyMeasurable 1 hf₁B hf₁0 hdata₁.2 hw₁
  have hres₂ := PParabolic.Equation.Internal.LocalEnergy.Weak.Testing.source_forward_bounded_test_nonpos Hv hD hb hv hh
    (tsupport η) hcη hsη _ _ (PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue_support η id (fun z => 1-θ z))
    hdata₂.1.aestronglyMeasurable 1 hf₂B hf₂0 hdata₂.2 hw₂
  simpa only [PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearValue,PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.nonlinearGradient,
    id_eq,deriv_id,mul_one,θ,Gθ,d,H] using And.intro hres₁ hres₂

/-- Strong passage of an ORIGINAL source flux against the cap of a DIFFERENT
energy state. In particular the test state may be the difference of two solutions. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.cross_capped_spatial_flux_limit {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} {u w : PParabolic.Space n × ℝ → ℝ} {Gu Gw : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (hw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b w Gw)
    (k M : ℝ) (hM : 0 < M) (η : PParabolic.Space n × ℝ → ℝ)
    (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b)
    (s : ℕ → ℝ) (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-w y)
    let H := fun y => if k-M < w y ∧ w y < k then -Gw y else 0
    let g := fun y => η y • H y+W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
    let Ws := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b w y)
    let Hs := fun j y => if k-M < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b w y ∧
      PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b w y < k
        then -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b Gw y else 0
    let gs := fun j y => η y • Hs j y+Ws j y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
    let Fs := fun j (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (Gu z) i) (y.1,t)) y.2
    (∀ j, Integrable (fun y => ∑ i, Fs j i y*gs j y i) ((volume.restrict D).prod volume)) ∧
    Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (Gu y)) (g y)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Tendsto (fun j => ∫ y, ∑ i, Fs j i y*gs j y i ∂(volume.restrict D).prod volume)
      atTop (𝓝 (∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gu y)) (g y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) := by
  dsimp only
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-w y)
  let H := fun y => if k-M < w y ∧ w y < k then -Gw y else 0
  let g := fun y => η y • H y+W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
  let Ws := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b w y)
  let Hs := fun j y => if k-M < PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b w y ∧
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b w y < k
      then -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b Gw y else 0
  let gs := fun j y => η y • Hs j y+Ws j y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
  let Fs := fun j (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (Gu z) i) (y.1,t)) y.2
  obtain ⟨hgm,hgsm,hgt⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_test_gradient_tendsto (hE := hw) hD hb k M hM η hη hcη hs hst)
  have hFt := ((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.actual_averages_tendsto (hE := hu) hs hst)).2.2
  have hF : MemLp (fun y => PParabolic.Equation.pFlux p (Gu y)) p.dual.q μ := PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp
  have hFs (j : ℕ) (i : Fin n) : MemLp (Fs j i) p.dual.q μ := by
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D) p.dual
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hF.eval_piLp i)) (hs j)).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hsi (j : ℕ) (i : Fin n) : Integrable (fun y => Fs j i y*gs j y i) μ :=
    (hFs j i).integrable_mul ((hgsm j).eval_piLp i)
  have hi (i : Fin n) : Integrable (fun y => PParabolic.Equation.pFlux p (Gu y) i*g y i) μ :=
    (hF.eval_piLp i).integrable_mul (hgm.eval_piLp i)
  have ht (i : Fin n) : Tendsto (fun j => ∫ y, Fs j i y*gs j y i ∂μ) atTop
      (𝓝 (∫ y, PParabolic.Equation.pFlux p (Gu y) i*g y i ∂μ)) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_mul_of_strong_pair p (hF.eval_piLp i) (hgm.eval_piLp i)
      (fun j => hFs j i) (fun j => (hgsm j).eval_piLp i) (hFt i)
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.tendsto_eLpNorm_of_norm_le_mul hgt (C := 1)
    intro j
    filter_upwards with y
    change ‖(gs j y-g y) i‖ ≤ 1*‖gs j y-g y‖
    simpa only [one_mul] using PiLp.norm_apply_le (gs j y-g y) i
    exact fun j => (((hgsm j).sub hgm).eval_piLp i).aestronglyMeasurable
  have hinner (y : PParabolic.Space n × ℝ) : (∑ i, PParabolic.Equation.pFlux p (Gu y) i*g y i) =
      inner ℝ (PParabolic.Equation.pFlux p (Gu y)) (g y) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply,conj_trivial]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have htransport (j : ℕ) := PParabolic.Equation.Internal.LocalEnergy.Weak.cutoff_spatial_pairing_transport D a b η (Ws j) (Hs j) (Fs j) hsη
  refine ⟨fun j => (htransport j).1.mp
    (integrable_finsetSum Finset.univ (fun i _ => hsi j i)),?_,?_⟩
  · exact (integrable_finsetSum Finset.univ (fun i _ => hi i)).congr (Eventually.of_forall hinner)
  · have hsum := tendsto_finsetSum Finset.univ (fun i _ => ht i)
    have heq (j : ℕ) : (∑ i, ∫ y, Fs j i y*gs j y i ∂μ) =
        ∫ y, ∑ i, Fs j i y*gs j y i ∂(volume.restrict D).prod volume := by
      rw [(htransport j).2,integral_finsetSum _ (fun i _ => hsi j i)]
    have heq₀ : (∑ i, ∫ y, PParabolic.Equation.pFlux p (Gu y) i*g y i ∂μ) =
        ∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gu y)) (g y) ∂μ := by
      rw [← integral_finsetSum _ (fun i _ => hi i)]
      exact integral_congr_ae (Eventually.of_forall hinner)
    simpa only [heq,heq₀] using hsum

/-- The cap primitive's h-limit depends only on raw energy, so it applies to
the actual two-solution difference without a supersolution premise for that difference. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.capped_difference_time_limit {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hb : Bornology.IsBounded D) {a b : ℝ} (hab : a < b)
    {w : PParabolic.Space n × ℝ → ℝ} {Gw : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b w Gw) (k M : ℝ) (hM : 0 ≤ M)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b)
    (s : ℕ → ℝ) (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let T := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient (s j)
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b w) y *
        PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart M (k-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b w y)*η y
    (∀ j, Integrable (T j) ((volume.restrict D).prod volume)) ∧
      Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-w y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)
        (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
      Tendsto (fun j => ∫ y, T j y ∂(volume.restrict D).prod volume) atTop
        (𝓝 (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy M (k-w y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) := by
  have hi (j : ℕ) := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integral_capped_steklov_time_compact (hE := hw) hb hab (s j) (hs j) k M hM η hη hcη hsη)
  obtain ⟨hlimi,_happroxi,hlim⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.capped_primitive_time_pairing_tendsto (hE := hw) hb k M hM η hη hcη hs hst)
  exact ⟨fun j => (hi j).1,hlimi,by simpa only [(hi _).2] using hlim⟩

/-- Forward quotients respect the actual zero-extended source difference, everywhere. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.forwardDifferenceQuotient_source_sub {n : ℕ} (a b h : ℝ)
    (u v : PParabolic.Space n × ℝ → ℝ) (y : PParabolic.Space n × ℝ) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => v z-u z)) y =
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v) y-
      PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient h (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u) y := by
  unfold PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient
  by_cases hy : y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo a b
  · by_cases hyt : (y.1,y.2+h) ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo a b
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,indicator_of_mem hy,indicator_of_mem hyt]
      ring
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,indicator_of_mem hy,indicator_of_notMem hyt]
      ring
  · by_cases hyt : (y.1,y.2+h) ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo a b
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,indicator_of_notMem hy,indicator_of_mem hyt]
      ring
    · simp only [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,indicator_of_notMem hy,indicator_of_notMem hyt]
      ring

/-- The weighted TWO-source temporal term converges to the convex max primitive.
All integrability and the exact difference quotient relation are derived from raw energy. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.paired_max_time_limit {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) {u v : PParabolic.Space n × ℝ → ℝ} {Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v Gv)
    (ε : ℝ) (hε : 0 < ε) (η : PParabolic.Space n × ℝ → ℝ)
    (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η) (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b)
    (s : ℕ → ℝ) (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let μ := (volume.restrict D).prod (volume : Measure ℝ)
    let Q₁ := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient (s j) (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u)
    let Q₂ := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient (s j) (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v)
    let θ := fun j y => ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε
      (0-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b (fun z => v z-u z) y)
    let T := fun j y => Q₁ j y*(η y*θ j y)+Q₂ j y*(η y*(1-θ j y))
    (∀ j, Integrable (T j) μ) ∧
      Tendsto (fun j => ∫ y, T j y ∂μ) atTop
        (𝓝 (-(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ)-
          ε⁻¹*(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (0-(v y-u y))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b))) := by
  dsimp only
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := inferInstanceAs
    (IsFiniteMeasure ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  have hv₁ : MemLp v 1 (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    memLp_one_iff_integrable.mpr (hv.value_memLp.integrable p.q_one_lt.le)
  have hf : MemLp (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v) 1 μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp v hv₁
  have hlinear := (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.tendsto_integral_forwardDifference hf hη hcη).comp
    (show Tendsto s atTop (𝓝[>] (0:ℝ)) from tendsto_nhdsWithin_iff.mpr ⟨hst,Eventually.of_forall hs⟩)
  have hdiff := PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub hD hb hv hu
  obtain ⟨hcapi,_hEi,hcapt⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.capped_difference_time_limit hb hab hdiff 0 ε hε.le η hη hcη hsη s hs hst
  let Qu := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient (s j) (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u)
  let Qv := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient (s j) (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v)
  let Qd := fun j => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient (s j)
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => v z-u z))
  let cap := fun j y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (0-PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b (fun z => v z-u z) y)
  let T := fun j y => Qu j y*(η y*(ε⁻¹*cap j y))+Qv j y*(η y*(1-ε⁻¹*cap j y))
  have hli (j : ℕ) : Integrable (fun y => Qv j y*η y) μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.PrimitiveDifference.forwardPairing_eq_backward hf hη hcη (s j)).1
  have he (j : ℕ) (y : PParabolic.Space n × ℝ) : T j y =
      Qv j y*η y-ε⁻¹*(Qd j y*cap j y*η y) := by
    dsimp only [T,Qd]
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.forwardDifferenceQuotient_source_sub]
    change Qu j y*(η y*(ε⁻¹*cap j y))+Qv j y*(η y*(1-ε⁻¹*cap j y)) =
      Qv j y*η y-ε⁻¹*((Qv j y-Qu j y)*cap j y*η y)
    ring
  have hint (j : ℕ) : Integrable (T j) μ :=
    ((hli j).sub ((hcapi j).const_mul ε⁻¹)).congr (Eventually.of_forall (fun y => (he j y).symm))
  have hEq (j : ℕ) : (∫ y, T j y ∂μ) =
      (∫ y, Qv j y*η y ∂μ)-ε⁻¹*(∫ y, Qd j y*cap j y*η y ∂μ) := by
    rw [integral_congr_ae (Eventually.of_forall (he j)),integral_sub (hli j) ((hcapi j).const_mul ε⁻¹),integral_const_mul]
  refine ⟨hint,?_⟩
  have ht := hlinear.sub (hcapt.const_mul ε⁻¹)
  apply ht.congr'
  exact Eventually.of_forall (fun j => (hEq j).symm)

/-- The normalized convex primitive approximates the actual positive part uniformly. -/
private theorem normalized_max_primitive_error {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    0 ≤ max r 0-ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε r ∧
      max r 0-ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε r ≤ ε := by
  have hJ0 : 0 ≤ ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε r :=
    mul_nonneg (inv_pos.mpr hε).le (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hε.le r)
  have hJle : ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε r ≤ max r 0 := by
    calc
      _ ≤ ε⁻¹*(ε*max r 0) := mul_le_mul_of_nonneg_left
        (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_le_linear hε.le r) (inv_pos.mpr hε).le
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hε.ne',one_mul]
  refine ⟨sub_nonneg.mpr hJle,?_⟩
  by_cases hr : r ≤ ε
  · exact (sub_le_self _ hJ0).trans (max_le hr hε.le)
  · have hεr : ε ≤ r := (le_of_not_ge hr)
    rw [max_eq_left (hε.le.trans hεr),PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_eq_linear hε.le hεr]
    have he : r-ε⁻¹*(ε*r-ε^2/2) = ε/2 := by
      field_simp
      ring
    rw [he]
    exact half_le_self hε.le

/-- Cap removal for the temporal max primitive, with its actual positive-part limit. -/
private theorem normalized_max_primitive_tendsto (r : ℝ) (ε : ℕ → ℝ)
    (hε : ∀ j, 0 < ε j) (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun j => (ε j)⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (ε j) r) atTop (𝓝 (max r 0)) := by
  apply (tendsto_iff_norm_sub_tendsto_zero).mpr
  apply squeeze_zero (fun j => norm_nonneg _) _ ht
  intro j
  obtain ⟨hl,hu⟩ := normalized_max_primitive_error (hε j) r
  rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg hl]
  exact hu

/-- The paired source flux splits into the weighted flux and the exact cross term. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.paired_max_flux_split {n : ℕ} (p : PParabolic.Exponent) (η θ a : ℝ)
    (Gu Gv B : PParabolic.HilbertVec n) :
    inner ℝ (PParabolic.Equation.pFlux p Gu) ((η*a) • (Gu-Gv)+θ • B)+
      inner ℝ (PParabolic.Equation.pFlux p Gv) (-(η*a) • (Gu-Gv)+(1-θ) • B) =
    inner ℝ (θ • PParabolic.Equation.pFlux p Gu+(1-θ) • PParabolic.Equation.pFlux p Gv) B+
      (η*a)*inner ℝ (PParabolic.Equation.pFlux p Gu-PParabolic.Equation.pFlux p Gv) (Gu-Gv) := by
  simp only [inner_add_right,inner_smul_right,inner_add_left,inner_smul_left,
    inner_sub_left,conj_trivial]
  ring

/-- Only the ORIGINAL (unaveraged) gradients give the favourable cross-term sign. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.paired_max_flux_favourable {n : ℕ} (p : PParabolic.Exponent) (η θ a : ℝ)
    (hη : 0 ≤ η) (ha : 0 ≤ a) (Gu Gv B : PParabolic.HilbertVec n) :
    inner ℝ (θ • PParabolic.Equation.pFlux p Gu+(1-θ) • PParabolic.Equation.pFlux p Gv) B ≤
      inner ℝ (PParabolic.Equation.pFlux p Gu) ((η*a) • (Gu-Gv)+θ • B)+
        inner ℝ (PParabolic.Equation.pFlux p Gv) (-(η*a) • (Gu-Gv)+(1-θ) • B) := by
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.paired_max_flux_split]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hη ha) (PParabolic.Equation.Internal.pFlux_monotone p Gu Gv))

/-- The original averaged flux converges against a fixed compact C1 gradient. -/
private theorem source_spatial_flux_limit {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n} (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b)
    (s : ℕ → ℝ) (hs : ∀ j, 0 < s j) (hst : Tendsto s atTop (𝓝 0)) :
    let F := fun j (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
    (∀ j, Integrable (fun y => ∑ i, F j i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y i)
      ((volume.restrict D).prod volume)) ∧
    Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Tendsto (fun j => ∫ y, ∑ i, F j i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y i ∂(volume.restrict D).prod volume)
      atTop (𝓝 (∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) := by
  dsimp only
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let F := fun j (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
      (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (G z) i) (y.1,t)) y.2
  have hg : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η) p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    exact ((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcη.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i,0)) |>.mono_measure (by
        change PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b ≤ volume
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
        exact Measure.restrict_le_self)
  have hF : MemLp (fun y => PParabolic.Equation.pFlux p (G y)) p.dual.q μ := PParabolic.Equation.Internal.memLp_pFlux p hu.gradient_memLp
  have hFs (j : ℕ) (i : Fin n) : MemLp (F j i) p.dual.q μ :=
    (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.memLp_spatialMovingTimeAverage (volume.restrict D) p.dual
      (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension_memLp _ (hF.eval_piLp i)) (hs j)).mono_measure
        (Measure.prod_mono le_rfl Measure.restrict_le_self)
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hi (i : Fin n) : Integrable (fun y => PParabolic.Equation.pFlux p (G y) i*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y i) μ :=
    (hF.eval_piLp i).integrable_mul (hg.eval_piLp i)
  have hsi (j : ℕ) (i : Fin n) : Integrable (fun y => F j i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y i) μ :=
    (hFs j i).integrable_mul (hg.eval_piLp i)
  have ht (i : Fin n) : Tendsto (fun j => ∫ y, F j i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y i ∂μ) atTop
      (𝓝 (∫ y, PParabolic.Equation.pFlux p (G y) i*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y i ∂μ)) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.tendsto_integral_mul_of_strong_pair p (hF.eval_piLp i) (hg.eval_piLp i)
      (fun j => hFs j i) (fun _ => hg.eval_piLp i) (((PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.actual_averages_tendsto (hE := hu) hs hst)).2.2 i)
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)) using 1
    simp
  have he (y : PParabolic.Space n × ℝ) : (∑ i, PParabolic.Equation.pFlux p (G y) i*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y i) =
      inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply,conj_trivial]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have htr (j : ℕ) := PParabolic.Equation.Internal.LocalEnergy.Weak.cutoff_spatial_pairing_transport D a b η (fun _ => 1) (fun _ => 0) (F j) hsη
  simp only [smul_zero,zero_add,one_smul] at htr
  refine ⟨fun j => (htr j).1.mp (integrable_finsetSum _ (fun i _ => hsi j i)),
    (integrable_finsetSum _ (fun i _ => hi i)).congr (Eventually.of_forall he),?_⟩
  have hseq (j : ℕ) : (∑ i, ∫ y, F j i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y i ∂μ) =
      ∫ y, ∑ i, F j i y*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y i ∂(volume.restrict D).prod volume := by
    rw [(htr j).2]
    exact (integral_finsetSum _ (fun i _ => hsi j i)).symm
  have hlim : (∑ i, ∫ y, PParabolic.Equation.pFlux p (G y) i*PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y i ∂μ) =
      ∫ y, inner ℝ (PParabolic.Equation.pFlux p (G y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂μ := by
    rw [← integral_finsetSum _ (fun i _ => hi i)]
    exact integral_congr_ae (Eventually.of_forall he)
  simpa only [hseq,hlim] using tendsto_finsetSum Finset.univ (fun i _ => ht i)

/-- The two original regularized residuals yield one integrated fixed-cap
inequality after time regularization is removed. No paired inequality is assumed. -/
private theorem paired_max_fixed_cap_distribution {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) {u v : PParabolic.Space n × ℝ → ℝ} {Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (Hu : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b u Gu) (Hv : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b v Gv)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v Gv)
    (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hcb : c < b)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (0-(v y-u y))
    let H := fun y => if -ε < v y-u y ∧ v y-u y < 0 then -(Gv y-Gu y) else 0
    let g := fun y => η y • H y+W y • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
    Integrable (fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (0-(v y-u y))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)
      (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (Gu y)) (g y)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (Gv y)) (g y)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    -(∫ y, v y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)-
      ε⁻¹*(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (0-(v y-u y))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+
      (∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)+
      ε⁻¹*((∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gu y)) (g y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)-
        (∫ y, inner ℝ (PParabolic.Equation.pFlux p (Gv y)) (g y) ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)) ≤ 0 := by
  dsimp only
  let s : ℕ → ℝ := fun j => (((j+1:ℕ):ℝ))⁻¹
  have hs (j : ℕ) : 0 < s j := inv_pos.mpr (by positivity)
  have hst : Tendsto s atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hsηb : tsupport η ⊆ PParabolic.spaceTimeCylinder D a b := by
    intro y hy
    obtain ⟨hyD,hya,hyc⟩ := hsη hy
    exact ⟨hyD,hya,hyc.trans hcb⟩
  have hw := PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub hD hb hv hu
  obtain ⟨hcu,hcu₀,hcut⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.cross_capped_spatial_flux_limit hD hb hu hw 0 ε hε η hη hcη hsηb s hs hst
  obtain ⟨hcv,hcv₀,hcvt⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.cross_capped_spatial_flux_limit hD hb hv hw 0 ε hε η hη hcη hsηb s hs hst
  obtain ⟨hsv,hsv₀,hsvt⟩ := source_spatial_flux_limit hv η hη hcη hsηb s hs hst
  obtain ⟨hti,htt⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.paired_max_time_limit hD hb hab hu hv ε hε η hη hcη hsηb s hs hst
  have hEi := (PParabolic.Equation.Internal.LocalEnergy.Weak.capped_difference_time_limit hb hab hw 0 ε hε.le η hη hcη hsηb s hs hst).2.1
  have htime := PParabolic.Equation.Internal.LocalEnergy.Weak.cutoff_scalar_pairing_transport D a b (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) v
    ((tsupport_fderiv_apply_subset (f := η) ℝ (0,1)).trans hsηb)
  have htimeeq : (∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y
      ∂(volume.restrict D).prod volume) = ∫ y, v y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b := by
    rw [← htime.2]
    apply integral_congr_ae
    filter_upwards with y
    by_cases ht : y.2 ∈ Ioo a b
    · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension,indicator_of_mem (show y ∈ (univ : Set (PParabolic.Space n)) ×ˢ Ioo a b from ⟨mem_univ _,ht⟩)]
    · have hηz : PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y = 0 := image_eq_zero_of_notMem_tsupport
        (fun hy => ht (((tsupport_fderiv_apply_subset (f := η) ℝ (0,1)).trans hsηb hy).2))
      rw [hηz,mul_zero,mul_zero]
  rw [htimeeq] at htt
  refine ⟨hEi,by simpa only [sub_zero,zero_sub] using hcu₀,
    by simpa only [sub_zero,zero_sub] using hcv₀,hsv₀,?_⟩
  simp only [show (0:ℝ)-ε = -ε from zero_sub ε] at hcu hcv hcut hcvt
  have htotal := (htt.add hsvt).add ((hcut.sub hcvt).const_mul ε⁻¹)
  apply le_of_tendsto htotal
  filter_upwards [hst.eventually (gt_mem_nhds (sub_pos.mpr hcb))] with j hj
  have hsηj : tsupport η ⊆ PParabolic.spaceTimeCylinder D a (b-s j) := by
    intro y hy
    obtain ⟨hyD,hya,hyc⟩ := hsη hy
    exact ⟨hyD,hya,by linarith only [hyc,hj]⟩
  obtain ⟨h₁,h₂⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.paired_forward_max_tests hD hb Hu Hv hu hv (hs j) hε η hη hcη hsηj hη01
  let μ := (volume.restrict D).prod (volume : Measure ℝ)
  let d := PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedValue (s j) a b (fun z => v z-u z)
  let H := fun y => if -ε < d y ∧ d y < 0 then
    -PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.averagedGradient (s j) a b (fun z => Gv z-Gu z) y else 0
  let W := fun y => PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (0-d y)
  let θ := fun y => ε⁻¹*W y
  let B := PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η
  let Fu := fun (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (Gu z) i) (y.1,t)) y.2
  let Fv := fun (i : Fin n) (y : PParabolic.Space n × ℝ) => PParabolic.Analysis.Internal.movingTimeAverage (s j)
    (fun t => PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b (fun z => PParabolic.Equation.pFlux p (Gv z) i) (y.1,t)) y.2
  let Qu := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient (s j) (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b u)
  let Qv := PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.forwardDifferenceQuotient (s j) (PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.sourceTimeExtension a b v)
  let S₁ := fun y => ∑ i, Fu i y*(η y • (ε⁻¹ • H y)+θ y • B y) i
  let S₂ := fun y => ∑ i, Fv i y*(η y • (-(ε⁻¹ • H y))+(1-θ y) • B y) i
  let T := fun y => Qu y*(η y*θ y)+Qv y*(η y*(1-θ y))
  let C₁ := fun y => ∑ i, Fu i y*(η y • H y+W y • B y) i
  let C₂ := fun y => ∑ i, Fv i y*(η y • H y+W y • B y) i
  let V := fun y => ∑ i, Fv i y*B y i
  have he (y : PParabolic.Space n × ℝ) :
      (Qu y*(η y*θ y)+S₁ y)+(Qv y*(η y*(1-θ y))+S₂ y) =
      T y+V y+ε⁻¹*(C₁ y-C₂ y) := by
    dsimp only [S₁,S₂,T,V,C₁,C₂]
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    have heS : (∑ i, Fu i y*(η y • (ε⁻¹ • H y)+θ y • B y) i)+
        (∑ i, Fv i y*(η y • (-(ε⁻¹ • H y))+(1-θ y) • B y) i) =
        (∑ i, Fv i y*B y i)+(∑ i, ε⁻¹*(Fu i y*(η y • H y+W y • B y) i-
          Fv i y*(η y • H y+W y • B y) i)) := by
      rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [PiLp.add_apply,PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul,θ]
      ring
    linarith only [heS]
  have hi₁ : Integrable (fun y => Qu y*(η y*θ y)+S₁ y) μ :=
    h₁.1.add (integrable_finsetSum _ (fun i _ => h₁.2.1 i))
  have hi₂ : Integrable (fun y => Qv y*(η y*(1-θ y))+S₂ y) μ :=
    h₂.1.add (integrable_finsetSum _ (fun i _ => h₂.2.1 i))
  have hi := add_le_add h₁.2.2 h₂.2.2
  change (∫ y, Qu y*(η y*θ y)+S₁ y ∂μ)+(∫ y, Qv y*(η y*(1-θ y))+S₂ y ∂μ) ≤ 0+0 at hi
  have hTi : Integrable T μ := hti j
  have hVi : Integrable V μ := hsv j
  have hCi₁ : Integrable C₁ μ := hcu j
  have hCi₂ : Integrable C₂ μ := hcv j
  rw [← integral_add hi₁ hi₂,integral_congr_ae (Eventually.of_forall he),
    integral_add (f := fun y => T y+V y) (g := fun y => ε⁻¹*(C₁ y-C₂ y))
      (hTi.add hVi) ((hCi₁.sub hCi₂).const_mul ε⁻¹),
    integral_add hTi hVi,integral_const_mul,
    integral_sub (f := C₁) (g := C₂) hCi₁ hCi₂] at hi
  simpa only [T,V,C₁,C₂,μ,Qu,Qv,Fu,Fv,H,W,θ,B,d,zero_add,zero_sub] using hi

/-- The literal normalized cap takes values in the unit interval. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.normalized_cap_bounds {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    0 ≤ ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε r ∧ ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε r ≤ 1 := by
  refine ⟨mul_nonneg (inv_pos.mpr hε).le (le_min hε.le (le_max_right _ _)),?_⟩
  calc
    _ ≤ ε⁻¹*ε := mul_le_mul_of_nonneg_left (min_le_left _ _) (inv_pos.mpr hε).le
    _ = 1 := inv_mul_cancel₀ hε.ne'

/-- At fixed epsilon the exact cap-gradient pair dominates the weighted original flux. -/
private theorem paired_max_cap_flux_favourable {n : ℕ} (p : PParabolic.Exponent)
    {ε : ℝ} (hε : 0 < ε) (r η : ℝ) (hη : 0 ≤ η) (Gu Gv B : PParabolic.HilbertVec n) :
    let W := PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (0-r)
    let H := if -ε < r ∧ r < 0 then -(Gv-Gu) else 0
    inner ℝ ((ε⁻¹*W) • PParabolic.Equation.pFlux p Gu+(1-ε⁻¹*W) • PParabolic.Equation.pFlux p Gv) B ≤
      inner ℝ (PParabolic.Equation.pFlux p Gv) B+
        ε⁻¹*(inner ℝ (PParabolic.Equation.pFlux p Gu) (η • H+W • B)-inner ℝ (PParabolic.Equation.pFlux p Gv) (η • H+W • B)) := by
  dsimp only
  by_cases hr : -ε < r ∧ r < 0
  · rw [if_pos hr,neg_sub]
    have hm := mul_nonneg (mul_nonneg hη (inv_pos.mpr hε).le) (PParabolic.Equation.Internal.pFlux_monotone p Gu Gv)
    simp only [inner_add_left,inner_smul_left,inner_add_right,inner_smul_right,
      inner_sub_right,inner_sub_left,conj_trivial] at *
    nlinarith only [hm]
  · rw [if_neg hr,smul_zero,zero_add]
    simp only [inner_add_left,inner_smul_left,inner_smul_right,conj_trivial]
    exact le_of_eq (by ring)

/-- The single fixed-epsilon distribution inequality for the convex maximum.
Both source PDEs, all nonlinear tests, both h-limits and the favourable sign
are consumed here; none is an additional assumption. -/
private theorem paired_max_fixed_epsilon_distribution {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) {u v : PParabolic.Space n × ℝ → ℝ} {Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (Hu : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b u Gu) (Hv : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b v Gv)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v Gv)
    (ε : ℝ) (hε : 0 < ε) (c : ℝ) (hcb : c < b)
    (η : PParabolic.Space n × ℝ → ℝ) (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    let J := fun y => v y+ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-v y)
    let θ := fun y => ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-v y)
    let F := fun y => inner ℝ (θ y • PParabolic.Equation.pFlux p (Gu y)+(1-θ y) • PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
    Integrable (fun y => J y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    Integrable F (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    (∫ y, -(J y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)+F y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ 0 := by
  dsimp only
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let θ := fun y => ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-v y)
  let F := fun y => inner ℝ (θ y • PParabolic.Equation.pFlux p (Gu y)+(1-θ y) • PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
  let g := fun y => η y • (if -ε < v y-u y ∧ v y-u y < 0 then -(Gv y-Gu y) else 0)+
    PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-v y) • PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y
  let Cu := fun y => inner ℝ (PParabolic.Equation.pFlux p (Gu y)) (g y)
  let Cv := fun y => inner ℝ (PParabolic.Equation.pFlux p (Gv y)) (g y)
  let V := fun y => inner ℝ (PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
  have hneg (y : PParabolic.Space n × ℝ) : 0-(v y-u y) = u y-v y := by ring
  obtain ⟨hEi,hCu,hCv,hV,hres⟩ := paired_max_fixed_cap_distribution hD hb hab Hu Hv hu hv ε hε c hcb η hη hcη hsη hη01
  simp only [hneg] at hEi hCu hCv hres
  have hdt : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) p.dual.q μ :=
    ((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcη.fderiv_apply ℝ (0,1))
  have hB : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η) p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    exact ((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcη.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i,0))
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hvdt : Integrable (fun y => v y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) μ := hv.value_memLp.integrable_mul hdt
  have hU : Integrable (fun y => inner ℝ (PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)) μ :=
    PParabolic.Equation.Internal.integrable_pFlux_inner p hu.gradient_memLp hB
  have hθ : MemLp θ ∞ μ := by
    apply memLp_top_of_bound
      (((PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart_lipschitz ε).continuous.comp_aestronglyMeasurable
        (hu.value_memLp.aestronglyMeasurable.sub hv.value_memLp.aestronglyMeasurable)).const_mul ε⁻¹) 1
    filter_upwards with y
    rw [Real.norm_eq_abs,abs_of_nonneg (PParabolic.Equation.Internal.LocalEnergy.Weak.normalized_cap_bounds hε _).1]
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.normalized_cap_bounds hε _).2
  have hcom : MemLp (fun y => 1-θ y) ∞ μ := by
    apply memLp_top_of_bound (aestronglyMeasurable_const.sub hθ.aestronglyMeasurable) 1
    filter_upwards with y
    change ‖1-ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε (u y-v y)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (PParabolic.Equation.Internal.LocalEnergy.Weak.normalized_cap_bounds hε _).2)]
    exact sub_le_self 1 (PParabolic.Equation.Internal.LocalEnergy.Weak.normalized_cap_bounds hε _).1
  have hFi : Integrable F μ := by
    apply ((hU.mul_of_top_right hθ).add (hV.mul_of_top_right hcom)).congr
    filter_upwards with y
    change θ y*inner ℝ (PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)+
      (1-θ y)*inner ℝ (PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y) = F y
    dsimp only [F]
    simp only [inner_add_left,inner_smul_left,conj_trivial]
  have hJ : Integrable (fun y => (v y+ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-v y))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) μ := by
    apply (hvdt.add (hEi.const_mul ε⁻¹)).congr
    filter_upwards with y
    change v y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y+ε⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) = _
    ring
  have hflux : (∫ y, F y ∂μ) ≤ (∫ y, V y ∂μ)+ε⁻¹*((∫ y, Cu y ∂μ)-(∫ y, Cv y ∂μ)) := by
    rw [← integral_sub hCu hCv,← integral_const_mul,
      ← integral_add (f := V) (g := fun y => ε⁻¹*(Cu y-Cv y)) hV ((hCu.sub hCv).const_mul ε⁻¹)]
    apply integral_mono_ae hFi (hV.add ((hCu.sub hCv).const_mul ε⁻¹))
    filter_upwards with y
    change F y ≤ V y+ε⁻¹*(Cu y-Cv y)
    dsimp only [F,θ,V,Cu,Cv,g]
    simpa only [hneg] using paired_max_cap_flux_favourable p hε (v y-u y) (η y) (hη01 y).1 (Gu y) (Gv y) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
  have hJeq : (∫ y, (v y+ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-v y))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ) =
      (∫ y, v y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ)+ε⁻¹*(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ) := by
    calc
      _ = ∫ y, v y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y+ε⁻¹*(PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y) ∂μ := by
        apply integral_congr_ae
        filter_upwards with y
        ring
      _ = _ := by rw [integral_add hvdt (hEi.const_mul ε⁻¹),integral_const_mul]
  refine ⟨hJ,hFi,?_⟩
  change (∫ y, -((v y+ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-v y))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)+F y ∂μ) ≤ 0
  rw [integral_add (f := fun y => -((v y+ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-v y))*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y))
    (g := F) hJ.neg hFi,integral_neg,hJeq]
  change -(∫ y, v y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ)-ε⁻¹*(∫ y, PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u y-v y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y ∂μ)+
    (∫ y, V y ∂μ)+ε⁻¹*((∫ y, Cu y ∂μ)-(∫ y, Cv y ∂μ)) ≤ 0 at hres
  linarith only [hres,hflux]

/-- The normalized cap converges to the strict positive-side indicator. -/
private theorem normalized_cap_tendsto (r : ℝ) (ε : ℕ → ℝ)
    (hε : ∀ j, 0 < ε j) (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun j => (ε j)⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (ε j) r) atTop
      (𝓝 (if 0 < r then 1 else 0)) := by
  by_cases hr : 0 < r
  · rw [if_pos hr]
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (gt_mem_nhds hr)] with j hj
    rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_eq_left hr.le,min_eq_left hj.le,inv_mul_cancel₀ (hε j).ne']
  · rw [if_neg hr]
    have he (j : ℕ) : (ε j)⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (ε j) r = 0 := by
      rw [PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart,max_eq_right (le_of_not_gt hr),min_eq_right (hε j).le,mul_zero]
    simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))

/-- Uniform source-value domination of the convex max primitive. -/
private theorem convex_max_primitive_norm_bound {ε : ℝ} (hε : 0 < ε) (u v : ℝ) :
    ‖v+ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u-v)‖ ≤ ‖v‖+‖u-v‖ := by
  have h0 : 0 ≤ ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u-v) :=
    mul_nonneg (inv_pos.mpr hε).le (PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy_nonneg hε.le _)
  have hb := (normalized_max_primitive_error hε (u-v)).1
  have hm : max (u-v) 0 ≤ ‖u-v‖ := by
    rw [Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  calc
    _ ≤ ‖v‖+‖ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u-v)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [Real.norm_eq_abs (ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy ε (u-v)),abs_of_nonneg h0]
      exact add_le_add le_rfl ((sub_nonneg.mp hb).trans hm)

/-- Bounded convex flux weights have an integrable original-flux envelope. -/
private theorem convex_max_flux_norm_bound {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (r : ℝ) (A C B : PParabolic.HilbertVec n) :
    let θ := ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε r
    ‖inner ℝ (θ • A+(1-θ) • C) B‖ ≤ ‖inner ℝ A B‖+‖inner ℝ C B‖ := by
  dsimp only
  obtain ⟨h0,h1⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.normalized_cap_bounds hε r
  rw [inner_add_left,inner_smul_left,inner_smul_left]
  calc
    _ ≤ ‖(ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε r)*inner ℝ A B‖+
      ‖(1-ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε r)*inner ℝ C B‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul (ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε r),norm_mul (1-ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε r),
        Real.norm_eq_abs (ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε r),abs_of_nonneg h0,
        Real.norm_eq_abs (1-ε⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart ε r),abs_of_nonneg (sub_nonneg.mpr h1)]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) h1)
        (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 h0))

/-- Epsilon removal identifies the actual strict branch gradient in the
maximum's distributional inequality, directly from the two original PDEs. -/
private theorem paired_max_distribution {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) {u v : PParabolic.Space n × ℝ → ℝ} {Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (Hu : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b u Gu) (Hv : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b v Gv)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v Gv)
    (c : ℝ) (hcb : c < b) (η : PParabolic.Space n × ℝ → ℝ)
    (hη : ContDiff ℝ 1 η) (hcη : HasCompactSupport η)
    (hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c) (hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => max (u y) (v y))
      (fun y => if v y < u y then Gu y else Gv y) η) (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => max (u y) (v y))
      (fun y => if v y < u y then Gu y else Gv y) η y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ 0 := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict D).prod (volume.restrict (Ioo a b))))
  let ε : ℕ → ℝ := fun j => (((j+1:ℕ):ℝ))⁻¹
  have hε (j : ℕ) : 0 < ε j := inv_pos.mpr (by positivity)
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let θ := fun j y => (ε j)⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositivePart (ε j) (u y-v y)
  let J := fun j y => v y+(ε j)⁻¹*PParabolic.Equation.Internal.LocalEnergy.Weak.cappedPositiveEnergy (ε j) (u y-v y)
  let F := fun j y => inner ℝ (θ j y • PParabolic.Equation.pFlux p (Gu y)+(1-θ j y) • PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
  let L := fun j y => -(J j y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)+F j y
  have hdata (j : ℕ) := paired_max_fixed_epsilon_distribution hD hb hab Hu Hv hu hv (ε j) (hε j) c hcb η hη hcη hsη hη01
  have hi (j : ℕ) : Integrable (L j) μ := (hdata j).1.neg.add (hdata j).2.1
  have hdη : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η) p.dual.q μ :=
    ((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcη.fderiv_apply ℝ (0,1))
  have hB : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η) p.q μ := by
    apply MemLp.of_eval_piLp
    intro i
    exact ((hη.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcη.fderiv_apply ℝ (PParabolic.FunctionSpaces.Internal.basisVec i,0))
  let Pu := fun y => inner ℝ (PParabolic.Equation.pFlux p (Gu y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
  let Pv := fun y => inner ℝ (PParabolic.Equation.pFlux p (Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y)
  have hPu : Integrable Pu μ := PParabolic.Equation.Internal.integrable_pFlux_inner p hu.gradient_memLp hB
  have hPv : Integrable Pv μ := PParabolic.Equation.Internal.integrable_pFlux_inner p hv.gradient_memLp hB
  let bound := fun y => (‖v y‖+‖u y-v y‖)*‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y‖+‖Pu y‖+‖Pv y‖
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  have hbi : Integrable bound μ :=
    (((hv.value_memLp.norm.add (hu.value_memLp.sub hv.value_memLp).norm).integrable_mul hdη.norm).add hPu.norm).add hPv.norm
  have hbL (j : ℕ) : ∀ᵐ y ∂μ, ‖L j y‖ ≤ bound y := by
    filter_upwards with y
    calc
      _ ≤ ‖-(J j y*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)‖+‖F j y‖ := norm_add_le _ _
      _ ≤ (‖v y‖+‖u y-v y‖)*‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y‖+(‖Pu y‖+‖Pv y‖) := by
        rw [norm_neg,norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (convex_max_primitive_norm_bound (hε j) _ _) (norm_nonneg _))
          (convex_max_flux_norm_bound (hε j) _ _ _ _)
      _ = _ := by dsimp only [bound]; ring
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun j => L j y) atTop
      (𝓝 (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => max (u y) (v y))
        (fun y => if v y < u y then Gu y else Gv y) η y)) := by
    filter_upwards with y
    have he : v y+max (u y-v y) 0 = max (u y) (v y) := by
      by_cases h : v y ≤ u y
      · rw [max_eq_left (sub_nonneg.mpr h),max_eq_left h]; ring
      · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge h)),max_eq_right (le_of_not_ge h),add_zero]
    have hJ : Tendsto (fun j => J j y) atTop (𝓝 (max (u y) (v y))) := by
      simpa only [he] using (normalized_max_primitive_tendsto (u y-v y) ε hε ht).const_add (v y)
    have hθ := normalized_cap_tendsto (u y-v y) ε hε ht
    have hF := (hθ.mul_const (Pu y)).add (((show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub hθ).mul_const (Pv y))
    have hFeq (j : ℕ) : F j y = θ j y*Pu y+(1-θ j y)*Pv y := by
      dsimp only [F,Pu,Pv]
      simp only [inner_add_left,inner_smul_left,conj_trivial]
    change Tendsto (fun j => θ j y*Pu y+(1-θ j y)*Pv y) atTop
      (𝓝 ((if 0 < u y-v y then 1 else 0)*Pu y+(1-(if 0 < u y-v y then 1 else 0))*Pv y)) at hF
    simp only [← hFeq] at hF
    have hFt : Tendsto (fun j => F j y) atTop
        (𝓝 (inner ℝ (PParabolic.Equation.pFlux p (if v y < u y then Gu y else Gv y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient η y))) := by
      by_cases hy : v y < u y
      · simpa [sub_pos,hy,Pu] using hF
      · simpa [sub_pos,hy,Pv] using hF
    have htotal := (hJ.mul_const (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative η y)).neg.add hFt
    simpa only [L,PParabolic.Equation.LocalEnergy.Weak.weakIntegrand,neg_mul] using htotal
  have htL := tendsto_integral_of_dominated_convergence bound (fun j => (hi j).1) hbi hbL hlim
  refine ⟨?_,le_of_tendsto htL (Eventually.of_forall fun j => (hdata j).2.2)⟩
  have hm := hasEnergyOn_max hD hb hu hv
  exact (hm.value_memLp.neg.integrable_mul hdη).add (PParabolic.Equation.Internal.integrable_pFlux_inner p hm.gradient_memLp hB)

/-- Arbitrary nonnegative smooth tests of the actual pair maximum: the support
margin and unit test bound used in regularization are both produced internally. -/
private theorem paired_max_smooth_test {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) {u v : PParabolic.Space n × ℝ → ℝ} {Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (Hu : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b u Gu) (Hv : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b v Gv)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v Gv)
    (φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder D a b)) (hφ : ∀ y, 0 ≤ φ.val y) :
    (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => max (u y) (v y))
      (fun y => if v y < u y then Gu y else Gv y) φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ 0 := by
  have hφ1 : ContDiff ℝ 1 φ.val := φ.property.1.of_le (by simp)
  obtain ⟨V,_,_,hVD,α,c,hα,_,hcb,hs⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder hD hab φ.property.2.1 φ.property.2.2
  obtain ⟨B,hB⟩ := φ.property.1.continuous.norm.bddAbove_range_of_hasCompactSupport
    φ.property.2.1.norm
  have hB0 : 0 ≤ B := (norm_nonneg (φ.val 0)).trans (hB (mem_range_self 0))
  have hN : 0 < B+1 := by linarith only [hB0]
  let η : PParabolic.Space n × ℝ → ℝ := (B+1)⁻¹ • φ.val
  have hη : ContDiff ℝ 1 η := by
    simpa only [η,Pi.smul_def] using hφ1.const_smul ((B+1)⁻¹)
  have hcη : HasCompactSupport η := φ.property.2.1.smul_left
  have hsηφ : tsupport η ⊆ tsupport φ.val :=
    tsupport_smul_subset_right (fun _ => (B+1)⁻¹) φ.val
  have hsη : tsupport η ⊆ PParabolic.spaceTimeCylinder D a c := by
    intro y hy
    have hh := hs (hsηφ hy)
    exact ⟨hVD (subset_closure hh.1),hα.trans hh.2.1,hh.2.2⟩
  have hη01 : ∀ y, 0 ≤ η y ∧ η y ≤ 1 := by
    intro y
    change 0 ≤ (B+1)⁻¹*φ.val y ∧ (B+1)⁻¹*φ.val y ≤ 1
    refine ⟨mul_nonneg (inv_pos.mpr hN).le (hφ y),?_⟩
    have hy : φ.val y ≤ B+1 := (show φ.val y ≤ ‖φ.val y‖ by rw [Real.norm_eq_abs]; exact le_abs_self _).trans
      ((hB (mem_range_self y)).trans (by linarith))
    simpa only [inv_mul_cancel₀ hN.ne'] using mul_le_mul_of_nonneg_left hy (inv_pos.mpr hN).le
  have hpos := (paired_max_distribution hD hb hab Hu Hv hu hv c hcb η hη hcη hsη hη01).2
  change (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => max (u y) (v y))
    (fun y => if v y < u y then Gu y else Gv y) ((B+1)⁻¹ • φ.val) y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤ 0 at hpos
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_const_smul_test p _ _ hφ1,integral_const_mul] at hpos
  exact nonpos_of_mul_nonpos_right hpos (inv_pos.mpr hN)

/-- The maximum of two original local subsolutions with full raw energy is a
local subsolution, with its literal branch gradient. -/
private theorem IsLocalWeakSubsolution.max_of_full_energy {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {a b : ℝ} (hab : a < b) {u v : PParabolic.Space n × ℝ → ℝ} {Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (Hu : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b u Gu) (Hv : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b v Gv)
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v Gv) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b (fun y => max (u y) (v y))
      (fun y => if v y < u y then Gu y else Gv y) := by
  exact ⟨(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := (hasEnergyOn_max hD hb hu hv))),
    paired_max_smooth_test hD hb hab Hu Hv hu hv⟩

/-- Restriction of the original coherent subsolution to an inner cylinder,
retaining the SAME original gradient. -/
theorem _root_.PParabolic.IsWeakSubsolution.Internal.local_with_original_gradient {n : ℕ} {p : PParabolic.Exponent}
    {Ω : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hG : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p Ω u G)
    (hi : ∀ φ : PParabolic.Analysis.smoothTestSubmodule Ω, (∀ y, 0 ≤ φ.val y) →
      (∫ y in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) ≤ 0)
    {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hc : IsCompact (closure D))
    {a b : ℝ} (hab : a < b) (hQ : closure D ×ˢ Icc a b ⊆ Ω) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u G ∧ PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b u G := by
  have hcl : closure (PParabolic.spaceTimeCylinder D a b) = closure D ×ˢ Icc a b := by
    rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hab.ne]
  have hE := hG.2 D hD a b hab (hcl.symm ▸ hc.prod isCompact_Icc) (hcl ▸ hQ)
  refine ⟨hE,(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := hE)),?_⟩
  intro φ hφ
  have hs : PParabolic.spaceTimeCylinder D a b ⊆ Ω := fun z hz => hQ ⟨subset_closure hz.1,hz.2.1.le,hz.2.2.le⟩
  let ψ : PParabolic.Analysis.smoothTestSubmodule Ω := ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hs⟩
  have hineq := hi ψ hφ
  have heq : (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) = ∫ z, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val (fun hh => hz (ψ.property.2.2 hh))
  change (∫ z in Ω, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val z) ≤ 0 at hineq
  rw [heq] at hineq
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p u G φ.property.2.2,← Measure.volume_eq_prod]
  exact hineq

/-- On an arbitrary open spatial cylinder the original two subsolutions produce
their actual weak maximum; no boundedness or continuity premise is added. -/
theorem _root_.PParabolic.IsWeakSubsolution.Internal.max_on_cylinder {n : ℕ} (p : PParabolic.Exponent)
    {D : Set (PParabolic.Space n)} {a b : ℝ} (hD : IsOpen D) (hab : a < b)
    {u v : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) u)
    (hv : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) v) :
    PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) (fun y => max (u y) (v y)) := by
  obtain ⟨Gu,hGu,hui⟩ := hu.2
  obtain ⟨Gv,hGv,hvi⟩ := hv.2
  let G := fun y => if v y < u y then Gu y else Gv y
  have hlocal := (Wiener.LocalEnergy.Weak.weak_subsolution_max_energy_carriers p (PParabolic.spaceTimeCylinder D a b) u v hu hv).1
  have hm : NullMeasurableSet {z | v z < u z} (volume.restrict (PParabolic.spaceTimeCylinder D a b)) :=
    nullMeasurableSet_lt hv.1.1.aemeasurable hu.1.1.aemeasurable
  have hGm : AEStronglyMeasurable G (volume.restrict (PParabolic.spaceTimeCylinder D a b)) := by
    apply (hGv.1.add ((hGu.1.sub hGv.1).indicator₀ hm)).congr
    filter_upwards with z
    change Gv z+({z | v z < u z}.indicator (Gu-Gv)) z = _
    by_cases hh : v z < u z
    · rw [Set.indicator_of_mem (s := {z | v z < u z}) hh]
      change Gv z+(Gu z-Gv z) = if v z < u z then Gu z else Gv z
      rw [if_pos hh]
      abel
    · rw [Set.indicator_of_notMem (s := {z | v z < u z}) hh,add_zero]
      change Gv z = if v z < u z then Gu z else Gv z
      rw [if_neg hh]
  have henergy (V : Set (PParabolic.Space n)) (hV : IsOpen V) (α β : ℝ) (hαβ : α < β)
      (hc : IsCompact (closure (PParabolic.spaceTimeCylinder V α β))) (hs : closure (PParabolic.spaceTimeCylinder V α β) ⊆ PParabolic.spaceTimeCylinder D a b) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p V α β (fun z => max (u z) (v z)) G :=
    Wiener.LocalEnergy.Weak.hasEnergyOn_max hV (PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hαβ hc)
      (hGu.2 V hV α β hαβ hc hs) (hGv.2 V hV α β hαβ hc hs)
  refine ⟨hlocal,G,⟨hGm,henergy⟩,?_⟩
  intro φ hφ
  obtain ⟨V,hV,hcV,hVD,α,β,hα,hαβ,hβ,hsφ⟩ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder hD hab φ.property.2.1 φ.property.2.2
  have hQ : closure V ×ˢ Icc α β ⊆ PParabolic.spaceTimeCylinder D a b := by
    rintro y ⟨hyV,hyt⟩
    exact ⟨hVD hyV,hα.trans_le hyt.1,hyt.2.trans_lt hβ⟩
  obtain ⟨hEu,Hu⟩ := PParabolic.IsWeakSubsolution.Internal.local_with_original_gradient hGu hui hV hcV hαβ hQ
  obtain ⟨hEv,Hv⟩ := PParabolic.IsWeakSubsolution.Internal.local_with_original_gradient hGv hvi hV hcV hαβ hQ
  let ψ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder V α β) := ⟨φ.val,φ.property.1,φ.property.2.1,hsφ⟩
  have hsign := Wiener.LocalEnergy.Weak.paired_max_smooth_test hV (hcV.isBounded.subset subset_closure) hαβ Hu Hv hEu hEv ψ hφ
  have hfull : (∫ y in PParabolic.spaceTimeCylinder D a b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => max (u y) (v y)) G φ.val y) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun y => max (u y) (v y)) G φ.val y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p _ _ φ.val (fun hh => hy (φ.property.2.2 hh))
  rw [hfull]
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p _ _ ψ.property.2.2,← Measure.volume_eq_prod] at hsign
  exact hsign

/-- Finite induction consumes the proved two-subsolution theorem. -/
theorem _root_.PParabolic.IsWeakSubsolution.Internal.finset_max_on_cylinder {n : ℕ} (p : PParabolic.Exponent)
    {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {D : Set (PParabolic.Space n)} {a b : ℝ} (hD : IsOpen D) (hab : a < b)
    (v : ι → PParabolic.Space n × ℝ → ℝ)
    (hv : ∀ i ∈ s, PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) (v i)) :
    PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) (fun y => s.sup' hs (fun i => v i y)) := by
  have hi : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) (s.sup' hs v) := by
    apply Finset.sup'_induction hs v
      (p := fun w => PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) w)
    · intro u hu w hw
      exact PParabolic.IsWeakSubsolution.Internal.max_on_cylinder p hD hab hu hw
    · exact hv
  have he : s.sup' hs v = (fun y => s.sup' hs (fun i => v i y)) := by
    funext y
    exact Finset.sup'_apply hs v y
  rw [he] at hi
  exact hi

/-- Two-subsolution argument followed by finite induction, on the original open cylinder. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.finite_max_continuous_weak_subsolutions {n : ℕ} (p : PParabolic.Exponent)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : Set (PParabolic.Space n)) (a b : ℝ) (hD : IsOpen D) (hab : a < b)
    (v : ι → PParabolic.Space n × ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (v i) (D ×ˢ Ioo a b))
    (hv : ∀ i, PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) (v i)) :
    ContinuousOn (fun z => Finset.univ.sup' Finset.univ_nonempty (fun i => v i z))
      (D ×ˢ Ioo a b) ∧
    PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b)
      (fun z => Finset.univ.sup' Finset.univ_nonempty (fun i => v i z)) := by
  refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.continuousOn_finite_max _ v hc, ?_⟩
  exact PParabolic.IsWeakSubsolution.Internal.finset_max_on_cylinder p Finset.univ Finset.univ_nonempty hD hab v (fun i _ => hv i)

/-- Continuous boundary nonpositivity puts each strictly positive spatial
superlevel in an actual compact subset of the original open domain. -/
private theorem positive_superlevel_compact_interior {n : ℕ} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (w : PParabolic.Space n → ℝ)
    (hc : ContinuousOn w (closure D)) (hbd : ∀ x ∈ frontier D, w x ≤ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    IsCompact (closure D ∩ w ⁻¹' Ici δ) ∧ (closure D ∩ w ⁻¹' Ici δ) ⊆ D := by
  refine ⟨hb.isCompact_closure.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici) inter_subset_left,?_⟩
  rintro x ⟨hx,hδx⟩
  by_contra hn
  have hle := hbd x (by rw [hD.frontier_eq]; exact ⟨hx,hn⟩)
  exact (not_le.mpr hδ) (le_trans (show δ ≤ w x from hδx) hle)

/-- The positive part of a genuine full Sobolev field with continuous
nonpositive boundary values has genuine zero trace. The supported approximants
are constructed from positive levels; no zero-trace assertion is an input. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.exists_w10p_positivePart_of_continuous_boundary_nonpos {n : ℕ}
    (p : PParabolic.Exponent) {D : Set (PParabolic.Space n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (w : PParabolic.FunctionSpaces.W1pFunction D p.q) (hc : ContinuousOn w.toFun (closure D))
    (hbd : ∀ x ∈ frontier D, w x ≤ 0) :
    ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      z.toW1pFunction.toFun = (fun x => max (w x) 0) ∧
      z.toW1pFunction.grad = (fun x i => if 0 < w x then w.grad x i else 0) := by
  let μ := volume.restrict D
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let δ : ℕ → ℝ := fun j => (((j+1:ℕ):ℝ))⁻¹
  have hδ (j : ℕ) : 0 < δ j := inv_pos.mpr (by positivity)
  have htδ : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hshift (j : ℕ) : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => w x-δ j) w.grad := by
    have hs := PParabolic.FunctionSpaces.Internal.weakGradient_add_of_memLp hD p w.memLp
      (show MemLp (fun _ => -δ j) p.q μ from memLp_const _)
      w.gradMemLp (fun _ => MemLp.zero) w.hasWeakGradient (PParabolic.Equation.Internal.LocalEnergy.Weak.weakGradient_const D (-δ j))
    simpa only [sub_eq_add_neg,Pi.zero_apply,add_zero] using hs
  let ws : ℕ → PParabolic.FunctionSpaces.W1pFunction D p.q := fun j =>
    { toFun := fun x => w x-δ j
      grad := w.grad
      memLp := w.memLp.sub (memLp_const _)
      gradMemLp := w.gradMemLp
      hasWeakGradient := hshift j }
  have hpval (j : ℕ) : MemLp (fun x => max (w x-δ j) 0) p.q μ :=
    (LipschitzWith.id.max_const (0:ℝ)).comp_memLp (max_self 0) (ws j).memLp
  have hpgrad (j : ℕ) (i : Fin n) : MemLp (fun x => if δ j < w x then w.grad x i else 0) p.q μ :=
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient w.memLp.aestronglyMeasurable (w.gradMemLp i) (δ j)
  let ps : ℕ → PParabolic.FunctionSpaces.W1pFunction D p.q := fun j =>
    { toFun := fun x => max (w x-δ j) 0
      grad := fun x i => if δ j < w x then w.grad x i else 0
      memLp := hpval j
      gradMemLp := hpgrad j
      hasWeakGradient := by
        simpa only [ws,sub_pos] using Wiener.LocalEnergy.Weak.weakGradient_positive_part p D hD hb (ws j) }
  have hex (j : ℕ) : ∃ z : PParabolic.FunctionSpaces.W10pFunction D p.q,
      z.toW1pFunction.toFun =ᵐ[μ] (ps j).toFun ∧
      ∀ i, (fun x => z.grad x i) =ᵐ[μ] (fun x => (ps j).grad x i) := by
    obtain ⟨hK,hKD⟩ := Wiener.LocalEnergy.Weak.positive_superlevel_compact_interior hD hb w hc hbd (hδ j)
    apply PParabolic.FunctionSpaces.Internal.Replacement.Order.exists_w10p_of_local_compactSupport p hD hK hKD (ps j)
    intro x hx hxK
    have hn : ¬δ j ≤ w x := fun hh => hxK ⟨subset_closure hx,hh⟩
    exact max_eq_right (sub_nonpos.mpr (le_of_lt (lt_of_not_ge hn)))
  choose zs hzs hzsg using hex
  have hval : MemLp (fun x => max (w x) 0) p.q μ :=
    (LipschitzWith.id.max_const (0:ℝ)).comp_memLp (max_self 0) w.memLp
  have hgrad (i : Fin n) : MemLp (fun x => if 0 < w x then w.grad x i else 0) p.q μ :=
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient w.memLp.aestronglyMeasurable (w.gradMemLp i) 0
  have hvlim : Tendsto (fun j => eLpNorm (fun x => max (w x-δ j) 0-max (w x) 0) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun j => (hpval j).aestronglyMeasurable) hval w.memLp
    · intro j
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
      exact max_le ((sub_le_self _ (hδ j).le).trans (le_abs_self _)) (abs_nonneg _)
    · filter_upwards with x
      simpa only [sub_zero] using (tendsto_const_nhds.sub htδ).max tendsto_const_nhds
  have hglim (i : Fin n) : Tendsto (fun j => eLpNorm
      (fun x => (if δ j < w x then w.grad x i else 0)-(if 0 < w x then w.grad x i else 0)) p.q μ) atTop (𝓝 0) := by
    apply PParabolic.FunctionSpaces.Internal.SobolevTruncation.tendsto_eLpNorm_sub_zero_of_tendsto_ae_of_dominated
      (ENNReal.ofReal_pos.mpr p.pos).ne' ENNReal.ofReal_ne_top
      (fun j => (hpgrad j i).aestronglyMeasurable) (hgrad i) (w.gradMemLp i)
    · intro j
      filter_upwards with x
      split_ifs <;> simp only [norm_zero,norm_nonneg,le_refl]
    · filter_upwards with x
      by_cases hx : 0 < w x
      · rw [if_pos hx]
        apply tendsto_const_nhds.congr'
        filter_upwards [htδ.eventually (gt_mem_nhds hx)] with j hj
        exact (if_pos hj).symm
      · rw [if_neg hx]
        apply tendsto_const_nhds.congr'
        filter_upwards with j
        exact (if_neg (not_lt.mpr ((le_of_not_gt hx).trans (hδ j).le))).symm
  apply PParabolic.FunctionSpaces.Internal.exists_w10p_of_eLpNorm_tendsto p hval hgrad zs
  · apply hvlim.congr'
    filter_upwards with j
    apply eLpNorm_congr_ae
    filter_upwards [hzs j] with x hx
    exact congrArg (fun r : ℝ => r-max (w x) 0) hx.symm
  · intro i
    apply (hglim i).congr'
    filter_upwards with j
    apply eLpNorm_congr_ae
    filter_upwards [hzsg j i] with x hx
    exact congrArg (fun r : ℝ => r-(if 0 < w x then w.grad x i else 0)) hx.symm

/-- Literal spatial zero extension preserves joint Lq membership. -/
private theorem memLp_spatial_zeroExtension {n : ℕ} {X : Type*} [NormedAddCommGroup X]
    {D E : Set (PParabolic.Space n)} (hE : MeasurableSet E) (hED : E ⊆ D)
    {a b : ℝ} {q : ℝ≥0∞} {f : PParabolic.Space n × ℝ → X}
    (hf : MemLp f q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b)) :
    MemLp (fun y : PParabolic.Space n × ℝ => E.indicator (fun x => f (x,y.2)) y.1) q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) := by
  have hm : (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b).restrict (E ×ˢ (univ : Set ℝ)) = PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b := by
    change (((volume : Measure (PParabolic.Space n)).restrict D).prod
      ((volume : Measure ℝ).restrict (Ioo a b))).restrict (E ×ˢ univ) = _
    rw [← Measure.prod_restrict,Measure.restrict_restrict_of_subset hED,Measure.restrict_univ]
    rfl
  have hi : MemLp ((E ×ˢ (univ : Set ℝ)).indicator f) q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) :=
    (memLp_indicator_iff_restrict (hE.prod MeasurableSet.univ).nullMeasurableSet).2 (hm ▸ hf)
  apply hi.ae_eq
  filter_upwards with y
  by_cases hy : y.1 ∈ E
  · rw [indicator_of_mem (show y ∈ E ×ˢ (univ : Set ℝ) from ⟨hy,mem_univ _⟩),indicator_of_mem hy]
  · rw [indicator_of_notMem (show y ∉ E ×ˢ (univ : Set ℝ) from fun h => hy h.1),indicator_of_notMem hy]

/-- The original full raw Sobolev field and its continuous nonpositive lateral
values produce the true zero-extended positive-part energy and strict gradient. -/
private theorem HasEnergyOn.positivePart_zeroExtension {n : ℕ} {p : PParabolic.Exponent}
    {E D : Set (PParabolic.Space n)} (hE : IsOpen E) (hbE : Bornology.IsBounded E) (hED : E ⊆ D)
    {a b : ℝ} {w : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b w G)
    (hc : ContinuousOn w (closure E ×ˢ Icc a b))
    (hbd : ∀ y ∈ frontier E ×ˢ Icc a b, w y ≤ 0) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b
      (fun y => E.indicator (fun x => max (w (x,y.2)) 0) y.1)
      (fun y => E.indicator (fun x => if 0 < w (x,y.2) then G (x,y.2) else 0) y.1) := by
  let : IsFiniteMeasure (volume.restrict E) := isFiniteMeasure_restrict.mpr hbE.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hm : MemLp (fun y => max (w y) 0) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b) :=
    (LipschitzWith.id.max_const (0:ℝ)).comp_memLp (max_self 0) hw.value_memLp
  have hg : MemLp (fun y => if 0 < w y then G y else 0) p.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b) :=
    PParabolic.FunctionSpaces.Internal.SobolevTruncation.memLp_levelGradient hw.value_memLp.aestronglyMeasurable hw.gradient_memLp 0
  refine ⟨memLp_spatial_zeroExtension hE.measurableSet hED hm,
    memLp_spatial_zeroExtension hE.measurableSet hED hg,?_⟩
  filter_upwards [hw.weakGradient,PParabolic.Analysis.Internal.ae_memLp_sections p hw.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hw.gradient_memLp,ae_restrict_mem measurableSet_Ioo] with t ht hwt hGt htt
  let wt : PParabolic.FunctionSpaces.W1pFunction E p.q :=
    { toFun := fun x => w (x,t)
      grad := fun x i => G (x,t) i
      memLp := hwt
      gradMemLp := fun i => hGt.eval_piLp i
      hasWeakGradient := ht }
  have hct : ContinuousOn wt.toFun (closure E) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun x hx => ⟨hx,htt.1.le,htt.2.le⟩)
  obtain ⟨z,hzv,hzg⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_w10p_positivePart_of_continuous_boundary_nonpos p hE hbE wt hct
    (fun x hx => hbd (x,t) ⟨hx,htt.1.le,htt.2.le⟩)
  have hext := (PParabolic.FunctionSpaces.DirichletSpace.zeroExtensionWitness (hoU := hE) hED z).hasWeakGradient
  change PParabolic.FunctionSpaces.HasWeakGradientOn D (E.indicator z.toFun)
    (fun x i => E.indicator (fun y => z.grad y i) x) at hext
  rw [hzv,hzg] at hext
  have heq : (fun x i => E.indicator (fun y => if 0 < wt y then wt.grad y i else 0) x) =
      (fun x i => (E.indicator (fun y => if 0 < w (y,t) then G (y,t) else 0) x) i) := by
    funext x i
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      split_ifs <;> rfl
    · rw [indicator_of_notMem hx,indicator_of_notMem hx]
      rfl
  rw [heq] at hext
  exact hext

/-- Smooth spatial multiplication preserves full raw energy, including its
actual product gradient; the cutoff may cross the spatial boundary. -/
private theorem HasEnergyOn.spatial_mul {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) {a b : ℝ}
    {w : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hw : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b w G)
    (χ : PParabolic.Space n → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hcχ : HasCompactSupport χ) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (fun y => χ y.1*w y)
      (fun y => χ y.1 • G y+w y • PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1) := by
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo a b)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have hχm : MemLp (fun y : PParabolic.Space n × ℝ => χ y.1) ∞ μ :=
    ((hχ.continuous.memLp_of_hasCompactSupport hcχ : MemLp χ ∞ volume).restrict D).comp_fst _
  have hχG : MemLp (fun y : PParabolic.Space n × ℝ => PParabolic.FunctionSpaces.smoothSpatialGradient χ y.1) ∞ μ :=
    ((PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.continuous_spatialGradient (hχ.of_le (by simp))).memLp_of_hasCompactSupport
      (PParabolic.FunctionSpaces.Internal.LocalEnergy.Spatial.hasCompactSupport_spatialGradient hcχ) : MemLp (PParabolic.FunctionSpaces.smoothSpatialGradient χ) ∞ volume).restrict D |>.comp_fst _
  refine ⟨hχm.fun_mul hw.value_memLp,(hχm.smul hw.gradient_memLp).add (hw.value_memLp.smul hχG),?_⟩
  filter_upwards [hw.weakGradient,PParabolic.Analysis.Internal.ae_memLp_sections p hw.value_memLp,
    PParabolic.Analysis.Internal.ae_memLp_sections p hw.gradient_memLp] with t ht hwt hGt
  let wt : PParabolic.FunctionSpaces.W1pFunction D p.q :=
    { toFun := fun x => w (x,t)
      grad := fun x i => G (x,t) i
      memLp := hwt
      gradMemLp := fun i => hGt.eval_piLp i
      hasWeakGradient := ht }
  exact PParabolic.FunctionSpaces.Internal.BoundaryTrace.weakGradient_compactSmooth_mul p hD wt hχ

/-- Addition preserves both raw energy fields and their literal spatial sum. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_raw {n : ℕ} {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) {a b : ℝ}
    {u v : PParabolic.Space n × ℝ → ℝ} {Gu Gv : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hu : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b u Gu) (hv : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v Gv) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b (fun y => u y+v y) (fun y => Gu y+Gv y) := by
  simpa only [sub_neg_eq_add] using PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub hD hb hu (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.neg_value_gradient (h := hv))

/-- Local source energy and a full active-box field yield the actual pasted
maximum energy on an arbitrary inner cylinder, with its strict branch gradient.
The spatial cutoff and the positive-part zero extension are produced internally. -/
private theorem HasLocalEnergy.max_paste_inner_energy {n : ℕ} {p : PParabolic.Exponent}
    {D E : Set (PParabolic.Space n)} (hD : IsOpen D) (hE : IsOpen E) (hbE : Bornology.IsBounded E)
    {a b : ℝ} {v q : PParabolic.Space n × ℝ → ℝ} {Gv Gq : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D a b v Gv) (hq : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b q Gq)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b)) (hqC : ContinuousOn q (closure E ×ˢ Icc a b))
    (hbd : ∀ y ∈ frontier E ×ˢ Icc a b, q y ≤ v y)
    (V : Set (PParabolic.Space n)) (hV : IsOpen V) (hcV : IsCompact (closure V)) (hVD : closure V ⊆ D)
    (α β : ℝ) (haα : a < α) (hαβ : α < β) (hβb : β < b) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p V α β (fun y => @ite ℝ (y.1 ∈ E) (Classical.propDecidable _) (max (v y) (q y)) (v y))
      (fun y => @ite (PParabolic.HilbertVec n) (y.1 ∈ E ∧ v y < q y) (Classical.propDecidable _) (Gq y) (Gv y)) := by
  classical
  obtain ⟨W,hW,hVW,hWD,hcW⟩ := exists_open_between_and_isCompact_closure hcV hD hVD
  obtain ⟨χ,hχ,hcχ,hsχ,hχ01,hχone⟩ := PParabolic.Analysis.Internal.exists_smooth_compact_cutoff hcV hW hVW
  let F := E ∩ W
  have hF : IsOpen F := hE.inter hW
  have hbF : Bornology.IsBounded F := hbE.subset inter_subset_left
  have hvW := hv.localEnergy W hW hcW hWD α β haα hαβ hβb
  have htime : Ioo α β ⊆ Ioo a b := fun _ ht => ⟨haα.trans ht.1,ht.2.trans hβb⟩
  have hqF := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hq) (inter_subset_left : F ⊆ E) htime)
  have hvF := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := hvW) (inter_subset_right : F ⊆ W) (Subset.rfl : Ioo α β ⊆ Ioo α β))
  have hdiff := PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub hF hbF hqF hvF
  have hcut := (Wiener.LocalEnergy.Weak.HasEnergyOn.spatial_mul (hw := hdiff) hF hbF χ hχ hcχ)
  have hclE : closure F ⊆ closure E := closure_mono inter_subset_left
  have hclW : closure F ⊆ closure W := closure_mono inter_subset_right
  have hclD : closure F ⊆ closure D := hclW.trans (hWD.trans subset_closure)
  have hcqF : ContinuousOn q (closure F ×ˢ Icc α β) := hqC.mono (fun _ h =>
    ⟨hclE h.1,haα.le.trans h.2.1,h.2.2.trans hβb.le⟩)
  have hcvF : ContinuousOn v (closure F ×ˢ Icc α β) := hvC.mono (fun _ h =>
    ⟨hclD h.1,haα.le.trans h.2.1,h.2.2.trans hβb.le⟩)
  have hcprod : ContinuousOn (fun y : PParabolic.Space n × ℝ => χ y.1*(q y-v y)) (closure F ×ˢ Icc α β) :=
    (hχ.continuous.comp continuous_fst).continuousOn.mul (hcqF.sub hcvF)
  have hbprod : ∀ y ∈ frontier F ×ˢ Icc α β, χ y.1*(q y-v y) ≤ 0 := by
    rintro y ⟨hyF,hyt⟩
    by_cases hyW : y.1 ∈ W
    · have hnF : y.1 ∉ F := by rw [hF.frontier_eq] at hyF; exact hyF.2
      have hnE : y.1 ∉ E := fun hyE => hnF ⟨hyE,hyW⟩
      have hyE : y.1 ∈ frontier E := by
        rw [hE.frontier_eq]
        exact ⟨hclE (frontier_subset_closure hyF),hnE⟩
      exact mul_nonpos_of_nonneg_of_nonpos (hχ01 y.1).1
        (sub_nonpos.mpr (hbd y ⟨hyE,haα.le.trans hyt.1,hyt.2.trans hβb.le⟩))
    · have hχ0 : χ y.1 = 0 := image_eq_zero_of_notMem_tsupport (fun hx => hyW (hsχ hx))
      rw [hχ0,zero_mul]
  have hz := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.restrict (h := ((Wiener.LocalEnergy.Weak.HasEnergyOn.positivePart_zeroExtension (hw := hcut) hF hbF (subset_univ F) hcprod hbprod)))
    (subset_univ V) (Subset.rfl : Ioo α β ⊆ Ioo α β))
  have hvV := hv.localEnergy V hV hcV hVD α β haα hαβ hβb
  have hsum := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.add_raw (hu := hvV) hV (hcV.isBounded.subset subset_closure) hz)
  have hχV (x : PParabolic.Space n) (hx : x ∈ V) : χ x = 1 :=
    subset_of_mem_nhdsSet hχone (subset_closure hx)
  have hχGV (x : PParabolic.Space n) (hx : x ∈ V) : PParabolic.FunctionSpaces.smoothSpatialGradient χ x = 0 := by
    have he : χ =ᶠ[𝓝 x] (fun _ => (1:ℝ)) :=
      eventually_nhdsSet_iff_forall.1 hχone x (subset_closure hx)
    apply PiLp.ext
    intro i
    change fderiv ℝ χ x (PParabolic.FunctionSpaces.Internal.basisVec i) = 0
    rw [he.fderiv_eq,fderiv_const_apply]
    rfl
  have hVM : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β, y.1 ∈ V := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hV.measurableSet.prod measurableSet_Ioo)] with y hy
    exact hy.1
  apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hsum))
  · filter_upwards [hVM] with y hyV
    have hyW : y.1 ∈ W := hVW (subset_closure hyV)
    change v y+(F.indicator (fun x => max (χ x*(q (x,y.2)-v (x,y.2))) 0) y.1) = _
    by_cases hyE : y.1 ∈ E
    · rw [indicator_of_mem (show y.1 ∈ F from ⟨hyE,hyW⟩),if_pos hyE,hχV _ hyV,one_mul]
      by_cases hyq : v y ≤ q y
      · rw [max_eq_left (sub_nonneg.mpr hyq),max_eq_right hyq]; ring
      · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hyq)),max_eq_left (le_of_not_ge hyq),add_zero]
    · rw [indicator_of_notMem (show y.1 ∉ F from fun h => hyE h.1),if_neg hyE,add_zero]
  · filter_upwards [hVM] with y hyV
    have hyW : y.1 ∈ W := hVW (subset_closure hyV)
    change Gv y+(F.indicator (fun x => if 0 < χ x*(q (x,y.2)-v (x,y.2)) then
      χ x • (Gq (x,y.2)-Gv (x,y.2))+(q (x,y.2)-v (x,y.2)) • PParabolic.FunctionSpaces.smoothSpatialGradient χ x else 0) y.1) = _
    by_cases hyE : y.1 ∈ E
    · rw [indicator_of_mem (show y.1 ∈ F from ⟨hyE,hyW⟩),hχV _ hyV,hχGV _ hyV,one_mul,one_smul,smul_zero,add_zero]
      simp only [sub_pos]
      by_cases hyq : v y < q y
      · rw [if_pos hyq,if_pos ⟨hyE,hyq⟩]
        abel
      · rw [if_neg hyq,if_neg (fun h => hyq h.2),add_zero]
    · rw [indicator_of_notMem (show y.1 ∉ F from fun h => hyE h.1),if_neg (fun h => hyE h.1),add_zero]

/-- Every literal raw field has energy on the empty spatial set. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_empty {n : ℕ} (p : PParabolic.Exponent) (a b : ℝ)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p ∅ a b u G := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (∅ : Set (PParabolic.Space n)) a b = 0 := by
    simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.restrict_empty,Measure.zero_prod]
  refine ⟨by rw [hμ]; exact memLp_measure_zero,by rw [hμ]; exact memLp_measure_zero,?_⟩
  filter_upwards with t
  intro i φ _ _ _
  simp only [Measure.restrict_empty,integral_zero_measure,neg_zero]

/-- Original literal local energy on a cylinder supplies the full open-domain
Bochner and coherent-gradient carriers, including empty inner spatial sets. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy.open_carriers {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D a b u G) :
    PParabolic.Equation.Internal.SobolevFoundations.HasLocalBochnerSobolev p (PParabolic.spaceTimeCylinder D a b) u ∧
      PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) u G := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  have hfull (V : Set (PParabolic.Space n)) (hV : IsOpen V) (α β : ℝ) (hαβ : α < β)
      (hc : IsCompact (closure (PParabolic.spaceTimeCylinder V α β))) (hsub : closure (PParabolic.spaceTimeCylinder V α β) ⊆ PParabolic.spaceTimeCylinder D a b) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p V α β u G := by
    by_cases hne : V.Nonempty
    · obtain ⟨x,hx⟩ := hne
      have hcl : closure (PParabolic.spaceTimeCylinder V α β) = closure V ×ˢ Icc α β := by
        rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hαβ.ne]
      have hcV : IsCompact (closure V) := by
        rw [hcl] at hc
        have heq : Prod.fst '' (closure V ×ˢ Icc α β) = closure V := by
          ext y
          constructor
          · rintro ⟨z,hz,rfl⟩
            exact hz.1
          · intro hy
            exact ⟨(y,α),⟨hy,le_rfl,hαβ.le⟩,rfl⟩
        rw [← heq]
        exact hc.image continuous_fst
      have hVD : closure V ⊆ D := by
        intro y hy
        exact (hsub (hcl.symm ▸ (show (y,α) ∈ closure V ×ˢ Icc α β from ⟨hy,le_rfl,hαβ.le⟩))).1
      have htime : a < α ∧ β < b :=
        ⟨(hsub (hcl.symm ▸ (show (x,α) ∈ closure V ×ˢ Icc α β from ⟨subset_closure hx,le_rfl,hαβ.le⟩))).2.1,
          (hsub (hcl.symm ▸ (show (x,β) ∈ closure V ×ˢ Icc α β from ⟨subset_closure hx,hαβ.le,le_rfl⟩))).2.2⟩
      exact h.localEnergy V hV hcV hVD α β htime.1 hαβ htime.2
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_empty p α β u G
  refine ⟨⟨hμ ▸ h.value_aestronglyMeasurable,?_⟩,hμ ▸ h.gradient_aestronglyMeasurable,hfull⟩
  intro V hV α β hαβ hc hsub
  obtain ⟨z,hz,hshare⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := (hfull V hV α β hαβ hc hsub)) hV
    (PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hαβ hc))
  exact ⟨z,hz,hshare.mono (fun _ ht => ht.1)⟩

/-- The original open-cylinder subsolution supplies its actual raw local data. -/
theorem _root_.PParabolic.IsWeakSubsolution.Internal.exists_local_cylinder {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) u) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n, PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (PParabolic.spaceTimeCylinder D a b) u G ∧
      PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b u G := by
  obtain ⟨G,hG,hi⟩ := hu.2
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  refine ⟨G,hG,⟨hμ.symm ▸ hu.1.1,hμ.symm ▸ hG.1,?_⟩,?_⟩
  · intro V hV hcV hVD α β haα hαβ hβb
    have hcl : closure (PParabolic.spaceTimeCylinder V α β) = closure V ×ˢ Icc α β := by
      rw [PParabolic.spaceTimeCylinder,closure_prod_eq,closure_Ioo hαβ.ne]
    apply hG.2 V hV α β hαβ (hcl.symm ▸ hcV.prod isCompact_Icc)
    rw [hcl]
    rintro y ⟨hyV,hyt⟩
    exact ⟨hVD hyV,haα.trans_le hyt.1,hyt.2.trans_lt hβb⟩
  · intro φ hφ
    rw [hμ]
    exact hi φ hφ

/-- The source's local-energy subsolution and full active-box data supply the
literal pasted value and branch-gradient local-energy carrier on the whole cylinder. -/
private theorem HasLocalEnergy.max_paste {n : ℕ} {p : PParabolic.Exponent}
    {D E : Set (PParabolic.Space n)} (hD : IsOpen D) (hE : IsOpen E) (hbE : Bornology.IsBounded E) (hED : E ⊆ D)
    {a b : ℝ} {v q : PParabolic.Space n × ℝ → ℝ} {Gv Gq : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hv : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D a b v Gv) (hq : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b q Gq)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b)) (hqC : ContinuousOn q (closure E ×ˢ Icc a b))
    (hbd : ∀ y ∈ frontier E ×ˢ Icc a b, q y ≤ v y) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D a b
      (fun y => @ite ℝ (y.1 ∈ E) (Classical.propDecidable _) (max (v y) (q y)) (v y))
      (fun y => @ite (PParabolic.HilbertVec n) (y.1 ∈ E ∧ v y < q y) (Classical.propDecidable _) (Gq y) (Gv y)) := by
  classical
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b
  let q0 := fun y : PParabolic.Space n × ℝ => E.indicator (fun x => q (x,y.2)) y.1
  let Gq0 := fun y : PParabolic.Space n × ℝ => E.indicator (fun x => Gq (x,y.2)) y.1
  have hq0 : AEStronglyMeasurable q0 μ := (memLp_spatial_zeroExtension hE.measurableSet hED hq.value_memLp).aestronglyMeasurable
  have hGq0 : AEStronglyMeasurable Gq0 μ := (memLp_spatial_zeroExtension hE.measurableSet hED hq.gradient_memLp).aestronglyMeasurable
  let S := {y : PParabolic.Space n × ℝ | y.1 ∈ E}
  have hS : MeasurableSet S := hE.measurableSet.preimage measurable_fst
  have hve : AEStronglyMeasurable (S.indicator v) μ := hv.value_aestronglyMeasurable.indicator hS
  have hval : AEStronglyMeasurable (fun y => v y+max (q0 y-S.indicator v y) 0) μ :=
    hv.value_aestronglyMeasurable.add ((LipschitzWith.id.max_const (0:ℝ)).continuous.comp_aestronglyMeasurable (hq0.sub hve))
  let T := {y : PParabolic.Space n × ℝ | y.1 ∈ E ∧ v y < q0 y}
  have hT : NullMeasurableSet T μ := hS.nullMeasurableSet.inter
    (nullMeasurableSet_lt hv.value_aestronglyMeasurable.aemeasurable hq0.aemeasurable)
  have hgrad : AEStronglyMeasurable (fun y => Gv y+T.indicator (fun z => Gq0 z-Gv z) y) μ :=
    hv.gradient_aestronglyMeasurable.add ((hGq0.sub hv.gradient_aestronglyMeasurable).indicator₀ hT)
  refine ⟨hval.congr ?_,hgrad.congr ?_,?_⟩
  · filter_upwards with y
    by_cases hy : y.1 ∈ E
    · have hyS : y ∈ S := hy
      simp only [q0,indicator_of_mem hy,indicator_of_mem hyS,if_pos hy]
      by_cases hle : v y ≤ q y
      · rw [max_eq_left (sub_nonneg.mpr hle),max_eq_right hle]; ring
      · rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hle)),max_eq_left (le_of_not_ge hle),add_zero]
    · have hyS : y ∉ S := hy
      simp only [q0,indicator_of_notMem hy,indicator_of_notMem hyS,sub_self,max_self,add_zero,if_neg hy]
  · filter_upwards with y
    by_cases hy : y.1 ∈ E ∧ v y < q y
    · have hyq : q0 y = q y := indicator_of_mem hy.1 _
      have hyT : y ∈ T := ⟨hy.1,hyq.symm ▸ hy.2⟩
      rw [indicator_of_mem hyT,if_pos hy]
      change Gv y+(Gq0 y-Gv y) = Gq y
      rw [show Gq0 y = Gq y from indicator_of_mem hy.1 _]
      abel
    · have hyT : y ∉ T := by
        intro h
        exact hy ⟨h.1,by simpa only [q0,indicator_of_mem h.1] using h.2⟩
      rw [indicator_of_notMem hyT,if_neg hy,add_zero]
  · exact (Wiener.LocalEnergy.Weak.HasLocalEnergy.max_paste_inner_energy (hv := hv) hD hE hbE hq hvC hqC hbd)

/-- The original weak inequality is independent of which coherent physical
Sobolev gradient represents the SAME source. -/
private theorem IsWeakSubsolutionOn.test_with_coherent_gradient {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSubsolution p U u) {H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hH : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p U u H)
    (φ : PParabolic.Analysis.smoothTestSubmodule U) (hφ : ∀ y, 0 ≤ φ.val y) :
    Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val) (volume.restrict U) ∧
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y) ≤ 0 := by
  obtain ⟨K,_hKm,_hKE,_hKi,huniq⟩ := PParabolic.Equation.Internal.SobolevFoundations.local_sobolev_coherent_gradient p hU u hu.1
  obtain ⟨G,hG,hi⟩ := hu.2
  have hHK := (huniq H hH.1 hH.2).2 φ.val φ.property.1 φ.property.2.1 φ.property.2.2
  have hGK := (huniq G hG.1 hG.2).2 φ.val φ.property.1 φ.property.2.1 φ.property.2.2
  refine ⟨hHK.1,?_⟩
  rw [← hHK.2.2,hGK.2.2]
  exact hi φ hφ

/-- A finite open cover glues the original local weak inequalities. The common
raw local-energy carrier is used to identify all physical gradients; no weak
inequality for the pasted function is assumed. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy.subsolution_of_finite_open_cover {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {P : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hP : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D a b P G)
    {ι : Type*} [Fintype ι] (V : ι → Set (PParabolic.Space n × ℝ))
    (ho : ∀ i, IsOpen (V i))
    (hsub : ∀ i, V i ⊆ PParabolic.spaceTimeCylinder D a b) (hcover : PParabolic.spaceTimeCylinder D a b ⊆ ⋃ i, V i)
    (f : ι → PParabolic.Space n × ℝ → ℝ) (hf : ∀ i, PParabolic.IsWeakSubsolution p (V i) (f i))
    (heq : ∀ i, EqOn P (f i) (V i)) :
    PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) P := by
  obtain ⟨hPB,hPG⟩ := hP.open_carriers
  refine ⟨hPB,G,hPG,?_⟩
  intro φ hφ
  obtain ⟨R,_hR,hKR⟩ := φ.property.2.1.isBounded.exists_pos_norm_lt
  let W := fun i => V i ∩ Metric.ball (0 : PParabolic.Space n × ℝ) R
  have hWcover : tsupport φ.val ⊆ ⋃ i, W i := by
    intro y hy
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover (φ.property.2.2 hy))
    exact mem_iUnion.mpr ⟨i,hi,by rw [Metric.mem_ball,dist_zero_right]; exact hKR y hy⟩
  obtain ⟨χ,hχ,hcχ,hsχ,hχ0,hχ1⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_joint_finite_smooth_partition φ.property.2.1 W
    (fun i => (ho i).inter Metric.isOpen_ball)
    (fun _ => Metric.isBounded_ball.subset inter_subset_right) hWcover
  let ψ := fun i y => χ i y*φ.val y
  have hψ (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (ψ i) := (hχ i).mul φ.property.1
  have hcψ (i : ι) : HasCompactSupport (ψ i) := (hcχ i).mul_right
  have hsψ (i : ι) : tsupport (ψ i) ⊆ V i := tsupport_mul_subset_left.trans ((hsχ i).trans inter_subset_left)
  have hψ0 (i : ι) (y : PParabolic.Space n × ℝ) : 0 ≤ ψ i y := mul_nonneg (hχ0 i y) (hφ y)
  have hsum : (∑ i, ψ i) = φ.val := by
    funext y
    simp only [Finset.sum_apply,ψ]
    rw [← Finset.sum_mul]
    by_cases hy : y ∈ tsupport φ.val
    · rw [hχ1 y hy,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy,mul_zero]
  have hcoh (i : ι) : PParabolic.Equation.LocalEnergy.Weak.HasCoherentSpatialGradient p (V i) (f i) G := by
    refine ⟨hPG.1.mono_measure (Measure.restrict_mono (hsub i) le_rfl),?_⟩
    intro W hW α β hαβ hcW hWV
    have hE := hPG.2 W hW α β hαβ hcW (hWV.trans (hsub i))
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := hE) _ EventuallyEq.rfl)
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure W α β = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder W α β) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    rw [hμ]
    filter_upwards [ae_restrict_mem (hW.measurableSet.prod measurableSet_Ioo)] with y hy
    exact heq i (hWV (subset_closure hy))
  have hpart (i : ι) : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G (ψ i)) volume ∧
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G (ψ i) y) ≤ 0 := by
    let Ψ : PParabolic.Analysis.smoothTestSubmodule (V i) := ⟨ψ i,hψ i,hcψ i,hsψ i⟩
    obtain ⟨hi,hsign⟩ := (Wiener.LocalEnergy.Weak.IsWeakSubsolutionOn.test_with_coherent_gradient (hu := (hf i)) (ho i) (hcoh i) Ψ (hψ0 i))
    have he (y : PParabolic.Space n × ℝ) : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G (ψ i) y = PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (f i) G (ψ i) y := by
      by_cases hy : y ∈ V i
      · dsimp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
        rw [heq i hy]
      · rw [PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P G (ψ i) (fun hh => hy (hsψ i hh)),
          PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p (f i) G (ψ i) (fun hh => hy (hsψ i hh))]
    have hsI : Function.support (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (f i) G (ψ i)) ⊆ V i := by
      intro y hy
      by_contra hn
      exact hy (PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p (f i) G (ψ i) (fun hh => hn (hsψ i hh)))
    have hiG := (integrableOn_iff_integrable_of_support_subset hsI).mp hi
    refine ⟨hiG.congr (Eventually.of_forall fun y => (he y).symm),?_⟩
    rw [integral_congr_ae (Eventually.of_forall he)]
    have htransport : (∫ y in V i, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (f i) G (ψ i) y) =
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (f i) G (ψ i) y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p (f i) G (ψ i) (fun hh => hy (hsψ i hh))
    rw [htransport] at hsign
    exact hsign
  have hglobal : (∫ y in PParabolic.spaceTimeCylinder D a b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val y) =
      ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p P G φ.val (fun hh => hy (φ.property.2.2 hh))
  rw [hglobal,← hsum,PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_sum_test p P G ψ (fun i => (hψ i).of_le (by simp)),
    integral_finsetSum _ (fun i _ => (hpart i).1)]
  exact Finset.sum_nonpos (fun i _ => (hpart i).2)

/-- Literal local weak data imply the original open-cylinder predicate. -/
theorem _root_.PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.toOpenDomain {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p D a b u G) : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) u := by
  obtain ⟨hB,hG⟩ := h.toHasLocalEnergy.open_carriers
  refine ⟨hB,G,hG,?_⟩
  intro φ hφ
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  rw [← hμ]
  exact h.inequality φ hφ

/-- Restriction preserves the original arbitrary-open-domain subsolution. -/
theorem _root_.PParabolic.IsWeakSubsolution.Internal.mono_source {n : ℕ} {p : PParabolic.Exponent}
    {U V : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSubsolution p U u) (hVU : V ⊆ U) : PParabolic.IsWeakSubsolution p V u := by
  obtain ⟨G,hG,hi⟩ := hu.2
  refine ⟨⟨hu.1.1.mono_measure (Measure.restrict_mono hVU le_rfl),?_⟩,
    G,⟨hG.1.mono_measure (Measure.restrict_mono hVU le_rfl),?_⟩,?_⟩
  · intro D hD a b hab hc hs
    exact hu.1.2 D hD a b hab hc (hs.trans hVU)
  · intro D hD a b hab hc hs
    exact hG.2 D hD a b hab hc (hs.trans hVU)
  · intro φ hφ
    let ψ : PParabolic.Analysis.smoothTestSubmodule U := ⟨φ.val,φ.property.1,φ.property.2.1,φ.property.2.2.trans hVU⟩
    have htr (S : Set (PParabolic.Space n × ℝ)) (hs : tsupport φ.val ⊆ S) :
        (∫ y in S, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y) = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u G φ.val (fun hh => hy (hs hh))
    rw [htr V φ.property.2.2,← htr U ψ.property.2.2]
    exact hi ψ hφ

/-- The original solution's supplied full raw gradient is also a legitimate
local weak subsolution gradient; source uniqueness proves the identification. -/
theorem _root_.PParabolic.IsWeakSolution.Internal.local_subsolution_with_full_gradient {n : ℕ} {p : PParabolic.Exponent}
    {E : Set (PParabolic.Space n)} (hE : IsOpen E) {a b : ℝ}
    {q : PParabolic.Space n × ℝ → ℝ} {Gq : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hq : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder E a b) q) (hEq : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b q Gq) :
    PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution p E a b q Gq := by
  obtain ⟨G,hG,heq⟩ := hq.2
  have hsub : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder E a b) q :=
    ⟨hq.1,G,hG,fun φ _ => le_of_eq (heq φ)⟩
  have hGq := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := hEq)).open_carriers.2
  refine ⟨(PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.toLocalEnergy (h := hEq)),?_⟩
  intro φ hφ
  have hi := ((Wiener.LocalEnergy.Weak.IsWeakSubsolutionOn.test_with_coherent_gradient (hu := hsub) (hE.prod isOpen_Ioo) hGq φ hφ)).2
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure E a b = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder E a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    rfl
  rw [hμ]
  exact hi

/-- A positive gap in the original continuous boundary order confines all
possible activity to a closed compact set strictly inside the active spatial set. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.paste_positive_gap_compact {n : ℕ} {D E : Set (PParabolic.Space n)}
    (hE : IsOpen E) (hbE : Bornology.IsBounded E) (hED : E ⊆ D)
    (a b : ℝ) (v q : PParabolic.Space n × ℝ → ℝ)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b)) (hqC : ContinuousOn q (closure E ×ˢ Icc a b))
    (hbd : ∀ y ∈ frontier E ×ˢ Icc a b, q y ≤ v y) {δ : ℝ} (hδ : 0 < δ) :
    let K := (closure E ×ˢ Icc a b) ∩ (fun y => q y-v y) ⁻¹' Ici δ
    IsCompact K ∧ K ⊆ E ×ˢ (univ : Set ℝ) := by
  have hC : IsCompact (closure E ×ˢ Icc a b) := hbE.isCompact_closure.prod isCompact_Icc
  have hvCE := hvC.mono (prod_mono (closure_mono hED) (Subset.rfl : Icc a b ⊆ Icc a b))
  refine ⟨hC.of_isClosed_subset ((hqC.sub hvCE).preimage_isClosed_of_isClosed hC.isClosed isClosed_Ici)
    inter_subset_left,?_⟩
  rintro y ⟨hy,hδy⟩
  refine ⟨?_,mem_univ _⟩
  by_contra hn
  have hfront : y.1 ∈ frontier E := by rw [hE.frontier_eq]; exact ⟨hy.1,hn⟩
  have hle := hbd y ⟨hfront,hy.2⟩
  exact (not_le.mpr hδ) ((show δ ≤ q y-v y from hδy).trans (sub_nonpos.mpr hle))

/-- A strict downward shift yields an actual global pasted weak subsolution.
Its two open patches, compact activity set, local energy and gradient identities
are all derived from the original data. -/
private theorem shifted_box_max_paste_subsolution {n : ℕ} (p : PParabolic.Exponent)
    {D E : Set (PParabolic.Space n)} (hD : IsOpen D) (hE : IsOpen E) (hbE : Bornology.IsBounded E) (hED : E ⊆ D)
    {a b : ℝ} (hab : a < b) (v q : PParabolic.Space n × ℝ → ℝ) (Gq : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b)) (hqC : ContinuousOn q (closure E ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) v)
    (hq : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder E a b) q) (hEq : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b q Gq)
    (hbd : ∀ y ∈ frontier E ×ˢ Icc a b, q y ≤ v y)
    (δ : ℝ) (hδ : 0 < δ) :
    PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b)
      (fun y => @ite ℝ (y.1 ∈ E) (Classical.propDecidable _) (max (v y) (q y-δ)) (v y)) := by
  classical
  obtain ⟨Gv,_hGv,Hv⟩ := (PParabolic.IsWeakSubsolution.Internal.exists_local_cylinder (hu := hv))
  have Hq := (PParabolic.IsWeakSolution.Internal.local_subsolution_with_full_gradient (hq := hq) hE hEq)
  have Hqδ := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.add_const (h := Hq) (-δ))
  have hEqδ : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b (fun y => q y-δ) Gq := by
    simpa only [sub_zero] using PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub hE hbE hEq (PParabolic.Equation.Internal.Comparison.constant_energy p hbE a b δ)
  have hqδ : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder E a b) (fun y => q y-δ) := by
    simpa only [sub_eq_add_neg] using (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSubsolution.Internal.toOpenDomain (h := Hqδ))
  have hqδC : ContinuousOn (fun y => q y-δ) (closure E ×ˢ Icc a b) := hqC.sub continuousOn_const
  have hbdδ : ∀ y ∈ frontier E ×ˢ Icc a b, q y-δ ≤ v y := fun y hy =>
    (sub_le_self _ hδ.le).trans (hbd y hy)
  have hraw := (Wiener.LocalEnergy.Weak.HasLocalEnergy.max_paste (hv := Hv.toHasLocalEnergy) hD hE hbE hED hEqδ hvC hqδC hbdδ)
  let P := fun y : PParabolic.Space n × ℝ => if y.1 ∈ E then max (v y) (q y-δ) else v y
  let K := (closure E ×ˢ Icc a b) ∩ (fun y => q y-v y) ⁻¹' Ici δ
  obtain ⟨hK,hKE⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.paste_positive_gap_compact hE hbE hED a b v q hvC hqC hbd hδ
  let V : Bool → Set (PParabolic.Space n × ℝ) := fun i => if i then PParabolic.spaceTimeCylinder E a b else PParabolic.spaceTimeCylinder D a b \ K
  have ho : ∀ i, IsOpen (V i) := by
    intro i
    cases i
    · exact (hD.prod isOpen_Ioo).sdiff hK.isClosed
    · exact hE.prod isOpen_Ioo
  have hs : ∀ i, V i ⊆ PParabolic.spaceTimeCylinder D a b := by
    intro i
    cases i
    · exact sdiff_subset
    · exact prod_mono hED (Subset.rfl : Ioo a b ⊆ Ioo a b)
  have hcover : PParabolic.spaceTimeCylinder D a b ⊆ ⋃ i, V i := by
    intro y hy
    by_cases hyE : y.1 ∈ E
    · exact mem_iUnion.mpr ⟨true,hyE,hy.2⟩
    · exact mem_iUnion.mpr ⟨false,hy,fun hk => hyE (hKE hk).1⟩
  let f := fun i : Bool => if i then (fun y => max (v y) (q y-δ)) else v
  have hf : ∀ i, PParabolic.IsWeakSubsolution p (V i) (f i) := by
    intro i
    cases i
    · exact (PParabolic.IsWeakSubsolution.Internal.mono_source (hu := hv) sdiff_subset)
    · exact PParabolic.IsWeakSubsolution.Internal.max_on_cylinder p hE hab
        ((PParabolic.IsWeakSubsolution.Internal.mono_source (hu := hv) (prod_mono hED (Subset.rfl : Ioo a b ⊆ Ioo a b)))) hqδ
  have heq : ∀ i, EqOn P (f i) (V i) := by
    intro i y hy
    cases i
    · change y ∈ PParabolic.spaceTimeCylinder D a b \ K at hy
      change P y = v y
      by_cases hyE : y.1 ∈ E
      · have hn : ¬δ ≤ q y-v y := fun hh => hy.2 ⟨⟨subset_closure hyE,hy.1.2.1.le,hy.1.2.2.le⟩,hh⟩
        dsimp only [P]
        rw [if_pos hyE,max_eq_left (by linarith only [lt_of_not_ge hn])]
      · exact if_neg hyE
    · exact if_pos hy.1
  exact hraw.subsolution_of_finite_open_cover V ho hs hcover f hf heq

/-- A downward-shifted maximum is dominated by the original two source values. -/
private theorem shifted_max_norm_le (v q δ : ℝ) (hδ : 0 ≤ δ) :
    ‖max v (q-δ)‖ ≤ ‖v‖+‖q‖ := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · have hn : -(‖v‖+‖q‖) ≤ v := by
      rw [Real.norm_eq_abs,Real.norm_eq_abs]
      linarith only [neg_abs_le v,abs_nonneg q]
    exact hn.trans (le_max_left _ _)
  · exact max_le ((le_abs_self v).trans (le_add_of_nonneg_right (abs_nonneg q)))
      ((sub_le_self q hδ).trans ((le_abs_self q).trans (le_add_of_nonneg_left (abs_nonneg v))))

/-- Exact shift removal for the actual spatial paste. Both source-value and
ORIGINAL-flux envelopes are integrable on every compact test cylinder. -/
private theorem box_max_paste_subsolution {n : ℕ} (p : PParabolic.Exponent)
    {D E : Set (PParabolic.Space n)} (hD : IsOpen D) (hE : IsOpen E) (hbE : Bornology.IsBounded E) (hED : E ⊆ D)
    {a b : ℝ} (hab : a < b) (v q : PParabolic.Space n × ℝ → ℝ) (Gq : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b)) (hqC : ContinuousOn q (closure E ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b) v)
    (hq : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder E a b) q) (hEq : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b q Gq)
    (hbd : ∀ y ∈ frontier E ×ˢ Icc a b, q y ≤ v y) :
    PParabolic.IsWeakSubsolution p (PParabolic.spaceTimeCylinder D a b)
      (fun y => @ite ℝ (y.1 ∈ E) (Classical.propDecidable _) (max (v y) (q y)) (v y)) := by
  classical
  obtain ⟨Gv,_hGv,Hv⟩ := (PParabolic.IsWeakSubsolution.Internal.exists_local_cylinder (hu := hv))
  let P := fun y : PParabolic.Space n × ℝ => if y.1 ∈ E then max (v y) (q y) else v y
  let G := fun y : PParabolic.Space n × ℝ => @ite (PParabolic.HilbertVec n) (y.1 ∈ E ∧ v y < q y) (Classical.propDecidable _) (Gq y) (Gv y)
  have hPraw : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D a b P G := by
    simpa only [P,G] using (Wiener.LocalEnergy.Weak.HasLocalEnergy.max_paste (hv := Hv.toHasLocalEnergy) hD hE hbE hED hEq hvC hqC hbd)
  obtain ⟨hPB,hPG⟩ := hPraw.open_carriers
  refine ⟨hPB,G,hPG,?_⟩
  intro φ hφ
  obtain ⟨V,hV,hcV,hVD,α,β,haα,hαβ,hβb,hsφ⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.exists_enclosing_subcylinder hD hab φ.property.2.1 φ.property.2.2
  have hbV := hcV.isBounded.subset subset_closure
  have hvE := Hv.localEnergy V hV hcV hVD α β haα hαβ hβb
  let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure V α β
  let : IsFiniteMeasure (volume.restrict V) := isFiniteMeasure_restrict.mpr hbV.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo α β)) := isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure
    ((volume.restrict V).prod (volume.restrict (Ioo α β))))
  let δ : ℕ → ℝ := fun j => (((j+1:ℕ):ℝ))⁻¹
  have hδ (j : ℕ) : 0 < δ j := inv_pos.mpr (by positivity)
  have htδ : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  let Ps := fun j (y : PParabolic.Space n × ℝ) => if y.1 ∈ E then max (v y) (q y-δ j) else v y
  let Gs := fun j (y : PParabolic.Space n × ℝ) => @ite (PParabolic.HilbertVec n) (y.1 ∈ E ∧ v y < q y-δ j) (Classical.propDecidable _) (Gq y) (Gv y)
  have hqEs (j : ℕ) : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p E a b (fun y => q y-δ j) Gq := by
    simpa only [sub_zero] using PParabolic.Equation.Internal.LocalEnergy.Weak.hasEnergyOn_sub hE hbE hEq (PParabolic.Equation.Internal.Comparison.constant_energy p hbE a b (δ j))
  have hraws (j : ℕ) : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D a b (Ps j) (Gs j) := by
    simpa only [Ps,Gs] using (Wiener.LocalEnergy.Weak.HasLocalEnergy.max_paste (hv := Hv.toHasLocalEnergy) hD hE hbE hED (hqEs j) hvC (hqC.sub continuousOn_const)
      (fun y hy => (sub_le_self _ (hδ j).le).trans (hbd y hy)))
  have hφ1 : ContDiff ℝ 1 φ.val := φ.property.1.of_le (by simp)
  have his (j : ℕ) : Integrable (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Ps j) (Gs j) φ.val) μ :=
    (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.integrable_weakIntegrand_C1 (hE := ((hraws j).localEnergy V hV hcV hVD α β haα hαβ hβb)) hφ1 φ.property.2.1)
  have htransport (u : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :
      (∫ y in PParabolic.spaceTimeCylinder D a b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y) =
        ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y ∂μ := by
    have hΩ : (∫ y in PParabolic.spaceTimeCylinder D a b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y) = ∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u H φ.val y := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact PParabolic.Equation.Internal.LocalEnergy.Weak.weakIntegrand_eq_zero_of_notMem_tsupport p u H φ.val (fun hh => hy (φ.property.2.2 hh))
    rw [hΩ,PParabolic.Equation.Internal.LocalEnergy.Weak.integral_weakIntegrand_eq_integral p u H hsφ,← Measure.volume_eq_prod]
  have hsign (j : ℕ) : (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Ps j) (Gs j) φ.val y ∂μ) ≤ 0 := by
    have hs := shifted_box_max_paste_subsolution p hD hE hbE hED hab v q Gq hvC hqC hv hq hEq hbd (δ j) (hδ j)
    have hi := ((Wiener.LocalEnergy.Weak.IsWeakSubsolutionOn.test_with_coherent_gradient (hu := hs) (hD.prod isOpen_Ioo) (hraws j).open_carriers.2 φ hφ)).2
    change (∫ y in PParabolic.spaceTimeCylinder D a b, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Ps j) (Gs j) φ.val y) ≤ 0 at hi
    rw [htransport] at hi
    exact hi
  let q0 := fun y : PParabolic.Space n × ℝ => E.indicator (fun x => q (x,y.2)) y.1
  let Gq0 := fun y : PParabolic.Space n × ℝ => E.indicator (fun x => Gq (x,y.2)) y.1
  have htime : Ioo α β ⊆ Ioo a b := fun _ ht => ⟨haα.trans ht.1,ht.2.trans hβb⟩
  have hq0 : MemLp q0 p.q μ := (memLp_spatial_zeroExtension hE.measurableSet (subset_univ E) hEq.value_memLp).mono_measure
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ V) htime)
  have hGq0 : MemLp Gq0 p.q μ := (memLp_spatial_zeroExtension hE.measurableSet (subset_univ E) hEq.gradient_memLp).mono_measure
    (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure_mono (subset_univ V) htime)
  have hdφ : MemLp (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val) p.dual.q μ :=
    ((hφ1.continuous_fderiv (by norm_num)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (φ.property.2.1.fderiv_apply ℝ (0,1))
  have hDφ : MemLp (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val) p.q μ :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.Renormalized.memLp_testSpatialGradient_C1 hφ1 φ.property.2.1 p.q μ
  let bound := fun y => (‖v y‖+‖q0 y‖)*‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y‖+
    (‖PParabolic.Equation.pFlux p (Gv y)‖+‖PParabolic.Equation.pFlux p (Gq0 y)‖)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y‖
  let : ENNReal.HolderConjugate p.q p.dual.q := p.holder_conjugate
  let : ENNReal.HolderConjugate p.dual.q p.q := p.holder_conjugate.symm
  have hbi : Integrable bound μ :=
    ((hvE.value_memLp.norm.add hq0.norm).integrable_mul hdφ.norm).add
      (((show MemLp (fun y => PParabolic.Equation.pFlux p (Gv y)) p.dual.q μ from PParabolic.Equation.Internal.memLp_pFlux p hvE.gradient_memLp).norm.add
        (show MemLp (fun y => PParabolic.Equation.pFlux p (Gq0 y)) p.dual.q μ from PParabolic.Equation.Internal.memLp_pFlux p hGq0).norm).integrable_mul hDφ.norm)
  have hb (j : ℕ) : ∀ᵐ y ∂μ, ‖PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Ps j) (Gs j) φ.val y‖ ≤ bound y := by
    filter_upwards with y
    have hval : ‖Ps j y‖ ≤ ‖v y‖+‖q0 y‖ := by
      by_cases hy : y.1 ∈ E
      · simpa only [Ps,q0,if_pos hy,indicator_of_mem hy] using shifted_max_norm_le (v y) (q y) (δ j) (hδ j).le
      · simp only [Ps,q0,if_neg hy,indicator_of_notMem hy,norm_zero,add_zero,le_refl]
    have hflux : ‖PParabolic.Equation.pFlux p (Gs j y)‖ ≤ ‖PParabolic.Equation.pFlux p (Gv y)‖+‖PParabolic.Equation.pFlux p (Gq0 y)‖ := by
      by_cases hy : y.1 ∈ E ∧ v y < q y-δ j
      · rw [show Gs j y = Gq y from if_pos hy,show Gq0 y = Gq y from indicator_of_mem hy.1 _]
        exact le_add_of_nonneg_left (norm_nonneg _)
      · rw [show Gs j y = Gv y from if_neg hy]
        exact le_add_of_nonneg_right (norm_nonneg _)
    calc
      _ ≤ ‖-(Ps j y)*PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y‖+
        ‖inner ℝ (PParabolic.Equation.pFlux p (Gs j y)) (PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y)‖ := norm_add_le _ _
      _ ≤ (‖v y‖+‖q0 y‖)*‖PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y‖+
          (‖PParabolic.Equation.pFlux p (Gv y)‖+‖PParabolic.Equation.pFlux p (Gq0 y)‖)*‖PParabolic.Equation.LocalEnergy.Weak.testSpatialGradient φ.val y‖ := by
        rw [norm_mul,norm_neg]
        exact add_le_add (mul_le_mul_of_nonneg_right hval (norm_nonneg _))
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hflux (norm_nonneg _)))
      _ = _ := rfl
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun j => PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (Ps j) (Gs j) φ.val y) atTop
      (𝓝 (PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p P G φ.val y)) := by
    filter_upwards with y
    have hPt : Tendsto (fun j => Ps j y) atTop (𝓝 (P y)) := by
      by_cases hy : y.1 ∈ E
      · simpa only [Ps,P,if_pos hy,sub_zero] using
          (tendsto_const_nhds.max ((tendsto_const_nhds.sub htδ)))
      · simp only [Ps,P,if_neg hy]
        exact tendsto_const_nhds
    have hGt : Tendsto (fun j => Gs j y) atTop (𝓝 (G y)) := by
      by_cases hy : y.1 ∈ E ∧ v y < q y
      · dsimp only [G]
        rw [if_pos hy]
        apply tendsto_const_nhds.congr'
        filter_upwards [htδ.eventually (gt_mem_nhds (sub_pos.mpr hy.2))] with j hj
        exact (if_pos ⟨hy.1,by linarith only [hj]⟩).symm
      · dsimp only [G]
        rw [if_neg hy]
        apply tendsto_const_nhds.congr'
        filter_upwards with j
        exact (if_neg (fun hh => hy ⟨hh.1,hh.2.trans_le (sub_le_self _ (hδ j).le)⟩)).symm
    have hFt := ((PParabolic.Equation.Internal.continuous_pFlux p).tendsto (G y)).comp hGt
    exact (hPt.neg.mul_const (PParabolic.Equation.LocalEnergy.Weak.testTimeDerivative φ.val y)).add (hFt.inner tendsto_const_nhds)
  have ht := tendsto_integral_of_dominated_convergence bound (fun j => (his j).1) hbi hb hlim
  rw [htransport]
  exact le_of_tendsto ht (Eventually.of_forall hsign)

/-- Changing values only outside the source open set preserves its literal
local subsolution class and coherent physical gradient. -/
theorem _root_.PParabolic.IsWeakSubsolution.Internal.congr_source {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U) {u v : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSubsolution p U u) (heq : EqOn u v U) : PParabolic.IsWeakSubsolution p U v := by
  obtain ⟨G,hG,hi⟩ := hu.2
  have huv : u =ᵐ[volume.restrict U] v := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
    exact heq hy
  have hfull (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ) (hab : a < b)
      (hc : IsCompact (closure (PParabolic.spaceTimeCylinder D a b))) (hs : closure (PParabolic.spaceTimeCylinder D a b) ⊆ U) :
      PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b v G := by
    apply (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.congr_ae (h := (hG.2 D hD a b hab hc hs)) _ EventuallyEq.rfl)
    have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b = (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
      rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
      rfl
    rw [hμ]
    filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with y hy
    exact heq (hs (subset_closure hy))
  refine ⟨⟨hu.1.1.congr huv,?_⟩,G,⟨hG.1,hfull⟩,?_⟩
  · intro D hD a b hab hc hs
    obtain ⟨z,hz,hshare⟩ := (PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn.Internal.exists_profile (h := (hfull D hD a b hab hc hs)) hD
      (PParabolic.Equation.Internal.Comparison.spatial_bounded_of_compact_cylinder hab hc))
    exact ⟨z,hz,hshare.mono (fun _ h => h.1)⟩
  · intro φ hφ
    have he : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ.val =ᵐ[volume.restrict U] PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p v G φ.val := by
      filter_upwards [huv] with y hy
      dsimp only [PParabolic.Equation.LocalEnergy.Weak.weakIntegrand]
      rw [hy]
    rw [← integral_congr_ae he]
    exact hi φ hφ

/-- The active box paste includes its terminal slice; no global trace is assumed for v. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.continuous_weak_subsolution_box_paste {n : ℕ} (p : PParabolic.Exponent)
    (D : Set (PParabolic.Space n)) (hD : IsOpen D) (a b : ℝ) (hab : a < b)
    (lo hi : PParabolic.Space n) (_hbox : ∀ i, lo i < hi i)
    (hsub : PParabolic.Analysis.Comparison.spatialBox lo hi ⊆ D)
    (v q : PParabolic.Space n × ℝ → ℝ) (Gq : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hvC : ContinuousOn v (closure D ×ˢ Icc a b))
    (hqC : ContinuousOn q (closure (PParabolic.Analysis.Comparison.spatialBox lo hi) ×ˢ Icc a b))
    (hv : PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) v)
    (hq : PParabolic.IsWeakSolution p (PParabolic.Analysis.Comparison.comparisonBox lo hi a b) q)
    (hqE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Analysis.Comparison.spatialBox lo hi) a b q Gq)
    (hbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary lo hi a b, q z ≤ v z) :
    let P := fun z : PParabolic.Space n × ℝ =>
      @ite ℝ (z.1 ∈ PParabolic.Analysis.Comparison.spatialBox lo hi ∧ z.2 ∈ Ioc a b)
        (Classical.propDecidable _) (max (v z) (q z)) (v z)
    ContinuousOn P (closure D ×ˢ Icc a b) ∧
    PParabolic.IsWeakSubsolution p (D ×ˢ Ioo a b) P ∧
    (∀ z ∈ (closure D ×ˢ {a}) ∪ (frontier D ×ˢ Icc a b), P z = v z) := by
  classical
  obtain ⟨hcont,hboundary⟩ := PParabolic.Equation.Internal.LocalEnergy.Weak.continuous_box_max_paste_geometry D hD a b lo hi hsub v q hvC hqC hbd
  let E := PParabolic.Analysis.Comparison.spatialBox lo hi
  have hE : IsOpen E := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hbE : Bornology.IsBounded E := (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact lo hi).isBounded.subset subset_closure
  have hlat : ∀ y ∈ frontier E ×ˢ Icc a b, q y ≤ v y := fun y hy => hbd y (Or.inr hy)
  have hpaste := Wiener.LocalEnergy.Weak.box_max_paste_subsolution p hD hE hbE hsub hab v q Gq hvC hqC hv hq hqE hlat
  have hΩ : IsOpen (D ×ˢ Ioo a b) := hD.prod isOpen_Ioo
  refine ⟨hcont,(PParabolic.IsWeakSubsolution.Internal.congr_source (hu := hpaste) hΩ ?_),hboundary⟩
  intro y hy
  change (if y.1 ∈ E then max (v y) (q y) else v y) =
    (@ite ℝ (y.1 ∈ E ∧ y.2 ∈ Ioc a b) (Classical.propDecidable _) (max (v y) (q y)) (v y))
  by_cases hyE : y.1 ∈ E
  · rw [if_pos hyE,if_pos ⟨hyE,hy.2.1,hy.2.2.le⟩]
  · rw [if_neg hyE,if_neg (fun h => hyE h.1)]
end Wiener.LocalEnergy.Weak
