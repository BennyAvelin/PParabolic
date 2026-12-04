/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.ForcedSourcePaths
public import PParabolic.Equation.Weak.Trace.SpatialCoherence
public import PParabolic.FunctionSpaces.Sobolev.Poincare.BallMeanL1
public import PParabolic.Equation.Weak.TraceFilter
public import PParabolic.Regularity.Hot.Delayed
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.Trace
end Wiener.LocalEnergy.Weak.Trace

/- Countable spatial gluing of closed-cylinder energy representatives. The
representatives are changed only on one common null set of times. -/
public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace Wiener.LocalEnergy.Weak.Trace
open Evolution

/-- Compatible local closed energy paths give one representative with every
closed slice identified on every member of a countable spatial exhaustion. -/
private theorem exists_coherent_spatial_energy_representative
    {n : ℕ} {A : Set (PParabolic.Space n)} (hbA : Bornology.IsBounded A)
    (E : ℕ → Set (PParabolic.Space n)) (hoE : ∀ j, IsOpen (E j)) (hmono : Monotone E)
    {b T : ℝ} (hbt : b < T)
    (P : ∀ j, PParabolic.FunctionSpaces.Evolution.HPath (E j) b T) (V : PParabolic.Space n × ℝ → ℝ)
    (hVm : AEStronglyMeasurable V (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T))
    (hraw : ∀ j, ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
      ((P j).interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (E j)] fun x => V (x,t.val)) :
    ∃ W : PParabolic.Space n × ℝ → ℝ,
      AEStronglyMeasurable W (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T) ∧
      W =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T] V ∧
      ∀ j, ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
        (fun x => W (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (E j)] (P j t : PParabolic.Space n → ℝ) := by
  classical
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure A) := isFiniteMeasure_restrict.mpr hbA.measure_lt_top.ne
  have hagree (i j : ℕ) (hij : E i ⊆ E j) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      (P i t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (E i)] (P j t : PParabolic.Space n → ℝ) := by
    have he : P i = PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hij (P j) :=
      PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.paths_eq_of_raw hbt (P i) (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hij (P j)) (hraw i)
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath_raw hij (P j) (hraw j))
    rw [he]
    exact PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hij (P j t)
  let Q : ∀ j, ℝ → PParabolic.FunctionSpaces.ValueLp (E j) := fun j => IccExtend hbt.le (P j)
  have hQr (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) : Q j t.val = P j t :=
    IccExtend_of_mem hbt.le (P j) t.property
  let patch : PParabolic.Space n × ℝ → ℝ := fun y =>
    if hx : ∃ j, y.1 ∈ E j then (Q (Nat.find hx) y.2) y.1 else 0
  have hpatch (j : ℕ) (t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T) :
      (fun x => patch (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (E j)] (P j t : PParabolic.Space n → ℝ) := by
    have hcompat (k : ℕ) : ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure (E j),
        x ∈ E k → (P k t) x = (P j t) x := by
      rcases le_total j k with hjk | hkj
      · exact (hagree j k (hmono hjk) t).mono (fun _ hx _ => hx.symm)
      · have hk : ∀ᵐ x ∂volume, x ∈ E k → (P k t) x = (P j t) x :=
          (ae_restrict_iff' (hoE k).measurableSet).mp (hagree k j (hmono hkj) t)
        exact ae_restrict_of_ae hk
    filter_upwards [ae_all_iff.mpr hcompat,ae_restrict_mem (hoE j).measurableSet] with x hx hxE
    have hex : ∃ k, x ∈ E k := ⟨j,hxE⟩
    change (if h : ∃ k, x ∈ E k then (Q (Nat.find h) t.val) x else 0) = (P j t) x
    rw [dif_pos hex,hQr (Nat.find hex) t]
    exact hx (Nat.find hex) (Nat.find_spec hex)
  have hs (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo b T),
      (Q j t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (E j)] fun x => V (x,t) := by
    apply PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mp
    filter_upwards [hraw j] with t ht
    rw [show Q j t.val = (P j).interior t from hQr j (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)]
    exact ht
  have hg : ∀ᵐ t ∂volume, t ∈ Ioo b T → ∀ j,
      (Q j t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (E j)] fun x => V (x,t) :=
    (ae_restrict_iff' measurableSet_Ioo).mp (ae_all_iff.mpr hs)
  let bad : Set ℝ := {t | ¬ (t ∈ Ioo b T → ∀ j,
    (Q j t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (E j)] fun x => V (x,t))}
  have hbad : volume bad = 0 := ae_iff.mp hg
  let N : Set ℝ := toMeasurable volume bad ∪ {b,T}
  have hN : volume N = 0 := by
    have hm : volume (toMeasurable volume bad) = 0 := (measure_toMeasurable bad).trans hbad
    have hpair : volume ({b,T} : Set ℝ) = 0 := ((Set.finite_singleton T).insert b).measure_zero volume
    exact le_antisymm ((measure_union_le _ _).trans (by rw [hm,hpair,zero_add])) bot_le
  let W : PParabolic.Space n × ℝ → ℝ := fun y => if y.2 ∈ N then patch y else V y
  have htN : ∀ᵐ t ∂volume.restrict (Ioo b T), t ∉ N :=
    ae_restrict_of_ae (by simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hN)
  have hWV : W =ᵐ[PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure A b T] V := by
    have hprod : ∀ᵐ y ∂(PParabolic.FunctionSpaces.spatialMeasure A).prod (volume.restrict (Ioo b T)), y.2 ∉ N :=
      Measure.quasiMeasurePreserving_snd.ae htN
    exact hprod.mono fun y hy => by dsimp only [W]; rw [if_neg hy]
  refine ⟨W,hVm.congr hWV.symm,hWV,?_⟩
  intro j t
  by_cases ht : t.val ∈ N
  · filter_upwards [hpatch j t] with x hx
    change (if t.val ∈ N then patch (x,t.val) else V (x,t.val)) = (P j t) x
    exact (if_pos ht).trans hx
  · have hti : t.val ∈ Ioo b T := by
      constructor
      · exact lt_of_le_of_ne t.property.1 (fun he => ht (Or.inr (by
          simp only [he,mem_insert_iff,mem_singleton_iff,true_or])))
      · exact lt_of_le_of_ne t.property.2 (fun he => ht (Or.inr (by
          simp only [he,mem_insert_iff,mem_singleton_iff,or_true])))
    have hgood : t.val ∈ Ioo b T → ∀ k,
        (Q k t.val : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (E k)] fun x => V (x,t.val) := by
      by_contra hnot
      exact ht (Or.inl (subset_toMeasurable volume bad hnot))
    have he := (hgood hti j).symm
    rw [hQr j t] at he
    filter_upwards [he] with x hx
    change (if t.val ∈ N then patch (x,t.val) else V (x,t.val)) = (P j t) x
    exact (if_neg ht).trans hx


/-- Local source-energy paths depend only on the original space-time value class. -/
private theorem sourceEnergyPaths_congr_value
    {n : ℕ} {hn : 2 ≤ n} {p : PParabolic.Exponent}
    {hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val} {A : Set (PParabolic.Space n)} {b T : ℝ}
    {V W : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp A b T V G)
    (hWV : W =ᵐ[volume.restrict (A ×ˢ Ioo b T)] V) :
    PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp A b T W G := by
  intro D ho hb hc hDA a c hba hac hcT
  obtain ⟨P,z,d,he,hshare⟩ := h D ho hb hc hDA a c hba hac hcT
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a c ≤ volume.restrict (A ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
    apply Measure.restrict_mono _ le_rfl
    exact Set.prod_mono (subset_closure.trans hDA) (fun _ ht => ⟨hba.trans ht.1,ht.2.trans hcT⟩)
  have hs : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure a c,
      (fun x => W (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V (x,t.val) :=
    PParabolic.Equation.Internal.LocalEnergy.Weak.ae_timeMeasure_iff.mpr (PParabolic.Equation.Internal.LocalEnergy.Weak.ae_spatial_sections (ae_mono hμ hWV))
  refine ⟨P,z,d,he,?_⟩
  filter_upwards [hshare,hs] with t ht hst
  exact ⟨hst.trans ht.1,ht.2⟩

private theorem closure_poincareBall_subset_of_lt {n : ℕ} (x0 : PParabolic.Space n)
    {r R : ℝ} (hrR : r < R) : closure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r) ⊆ PParabolic.FunctionSpaces.Internal.poincareBall x0 R := by
  intro x hx
  exact (PParabolic.FunctionSpaces.Internal.norm_le_of_mem_closure_poincareBall x0 x r hx).trans_lt hrR

/-- The original bounded forced data produce a single local L2-continuous
representative on the whole open ball, with the prescribed averaged initial trace.
All radii and all interior times share that same representative. -/
private theorem exists_bounded_forced_ball_energy_representative
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (x0 : PParabolic.Space n) {R b T : ℝ} (hR : 0 < R) (hbt : b < T)
    {V f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.FunctionSpaces.Internal.poincareBall x0 R) b T V G)
    (hf : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 R) b T))
    (heq : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.FunctionSpaces.Internal.poincareBall x0 R) b T),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 R) b T) =
        ∫ y, f y*Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 R) b T)
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 R) b T, |V y| ≤ M)
    (g : PParabolic.Space n → ℝ)
    (hgood : ∀ r : ℝ, 0 < r → r < R →
      MemLp g 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ t in Ioo b (b+h), eLpNorm (fun x => V (x,t)-g x) 2
          (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r))) (𝓝[>] 0) (𝓝 0)) :
    ∃ W : PParabolic.Space n × ℝ → ℝ,
      W =ᵐ[volume.restrict (PParabolic.FunctionSpaces.Internal.poincareBall x0 R ×ˢ Ioo b T)] V ∧
      MemLp W ∞ (volume.restrict (PParabolic.FunctionSpaces.Internal.poincareBall x0 R ×ˢ Ioo b T)) ∧
      PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p hp (PParabolic.FunctionSpaces.Internal.poincareBall x0 R) b T W G ∧
      (∀ r : ℝ, 0 < r → r < R → ∀ t ∈ Ioo b T,
        MemLp (fun x => W (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r)) ∧
        Tendsto (fun a => eLpNorm (fun x => W (x,a)-W (x,t)) 2
          (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r))) (𝓝[Ioo b T] t) (𝓝 0)) ∧
      (∀ r : ℝ, 0 < r → r < R →
        MemLp g 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r)) ∧
        Tendsto (fun a => eLpNorm (fun x => W (x,a)-g x) 2
          (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r))) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b T) (𝓝 0)) := by
  classical
  let rad : ℕ → ℝ := fun j => R-R/((j:ℝ)+1)
  have hradlt (j : ℕ) : rad j < R := by
    exact sub_lt_self R (div_pos hR (by positivity))
  have hradmono : Monotone rad := by
    intro i j hij
    have hd : (i:ℝ)+1 ≤ (j:ℝ)+1 := by exact_mod_cast Nat.add_le_add_right hij 1
    have hfrac : R/((j:ℝ)+1) ≤ R/((i:ℝ)+1) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      exact mul_le_mul_of_nonneg_left hd hR.le
    exact sub_le_sub_left hfrac R
  have hradlim : Tendsto rad atTop (𝓝 R) := by
    have hd := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul R
    have hl := (tendsto_const_nhds : Tendsto (fun _ : ℕ => R) atTop (𝓝 R)).sub hd
    simpa only [mul_one_div,mul_zero,sub_zero] using hl
  have hradcofinal (r : ℝ) (hr : r < R) : ∃ j, r < rad j :=
    (hradlim.eventually (lt_mem_nhds hr)).exists
  let E : ℕ → Set (PParabolic.Space n) := fun j => PParabolic.FunctionSpaces.Internal.poincareBall x0 (rad j)
  have hEmono : Monotone E := fun i j hij _ hx => hx.trans_le (hradmono hij)
  have hED (j : ℕ) : closure (E j) ⊆ PParabolic.FunctionSpaces.Internal.poincareBall x0 R :=
    closure_poincareBall_subset_of_lt x0 (hradlt j)
  have hex (j : ℕ) := PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.exists_interior_energyPath_of_forcedEquation (hn := hn)
    (PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x0 R) (PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x0 R)
    hp hbt hE hf heq hM hbound (E j) (PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x0 (rad j))
    (PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x0 (rad j)) (PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x0 (rad j)).isCompact_closure (hED j)
  choose P z d hfull hraw hgrad using hex
  obtain ⟨W,hWm,hWV,hWshare⟩ := exists_coherent_spatial_energy_representative
    (PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x0 R) E (fun j => PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x0 (rad j)) hEmono
    hbt P V hE.value_memLp.aestronglyMeasurable hraw
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 R) b T =
      volume.restrict (PParabolic.FunctionSpaces.Internal.poincareBall x0 R ×ˢ Ioo b T) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  have hWVraw : W =ᵐ[volume.restrict (PParabolic.FunctionSpaces.Internal.poincareBall x0 R ×ˢ Ioo b T)] V := by rwa [← hμ]
  have hWtop : MemLp W ∞ (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 R) b T) := by
    apply memLp_top_of_bound hWm M
    filter_upwards [hWV,hbound] with y hy hVy
    rw [Real.norm_eq_abs,hy]
    exact hVy
  have hpaths := PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.forcedEquation_hasLocalSourceEnergyPaths (hn := hn)
    (PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x0 R) (PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x0 R) hp hbt hE hf heq hM hbound
  have hlocal (r : ℝ) (_hr : 0 < r) (hrR : r < R) :
      ∃ Q : PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.FunctionSpaces.Internal.poincareBall x0 r) b T,
        (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T,
          (Q t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r)] fun x => W (x,t.val)) ∧
        (∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.timeMeasure b T,
          (Q.interior t : PParabolic.Space n → ℝ) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r)] fun x => V (x,t.val)) := by
    obtain ⟨j,hj⟩ := hradcofinal r hrR
    have hsub : PParabolic.FunctionSpaces.Internal.poincareBall x0 r ⊆ E j := fun _ hx => hx.trans hj
    refine ⟨PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath hsub (P j),?_,PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.spatialRestrictPath_raw hsub (P j) (hraw j)⟩
    intro t
    exact (PParabolic.Equation.Internal.LocalEnergy.Weak.Trace.restrictValue_ae hsub (P j t)).trans
      (ae_mono (Measure.restrict_mono hsub le_rfl) (hWshare j t).symm)
  have hL2 (r : ℝ) (hr : 0 < r) (hrR : r < R) : ∀ t ∈ Ico b T,
      MemLp (fun x => W (x,t)) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r)) ∧
      Tendsto (fun a => eLpNorm (fun x => W (x,a)-W (x,t)) 2
        (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r))) (𝓝[Ico b T] t) (𝓝 0) := by
    obtain ⟨j,hj⟩ := hradcofinal r hrR
    have hclose : closure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r) ⊆ E j :=
      closure_poincareBall_subset_of_lt x0 hj
    exact PParabolic.Regularity.Internal.LocalEnergy.localL2Path_of_shared_hpath (P j) W subset_rfl le_rfl le_rfl
      (fun t => (hWshare j t).symm) (PParabolic.FunctionSpaces.Internal.poincareBall x0 r)
      (PParabolic.FunctionSpaces.Internal.isOpen_poincareBall x0 r) (PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x0 r).isCompact_closure hclose
  refine ⟨W,hWVraw,?_,sourceEnergyPaths_congr_value hpaths hWVraw,?_,?_⟩
  · rwa [← hμ]
  · intro r hr hrR t ht
    obtain ⟨hm,hl⟩ := hL2 r hr hrR t ⟨ht.1.le,ht.2⟩
    exact ⟨hm,hl.mono_left (nhdsWithin_mono _ (fun _ ha => ⟨ha.1.le,ha.2⟩))⟩
  · intro r hr hrR
    obtain ⟨Q,hQW,hQV⟩ := hlocal r hr hrR
    have hinit := PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.initial_value_eq_of_forward_average hbt Q V g
      (hgood r hr hrR).1 hQV (hgood r hr hrR).2
    have hWb : (fun x => W (x,b)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r)] g :=
      (hQW (PParabolic.FunctionSpaces.Evolution.initialTime hbt)).symm.trans hinit
    have hl := (hL2 r hr hrR b ⟨le_rfl,hbt⟩).2
    have hfilter : PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b T ≤ 𝓝[Ico b T] b :=
      (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin b T).trans
        (nhdsWithin_mono _ (fun _ ht => ⟨ht.1.le,ht.2⟩))
    refine ⟨(hgood r hr hrR).1,(hl.mono_left hfilter).congr' ?_⟩
    exact Eventually.of_forall fun a => eLpNorm_congr_ae (hWb.mono fun x hx => by
      change W (x,a)-W (x,b) = W (x,a)-g x
      change W (x,b) = g x at hx
      rw [hx])


private theorem harnackBall_eq_poincareBall {n : ℕ} (x0 : PParabolic.Space n) (r : ℝ) :
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r = PParabolic.FunctionSpaces.Internal.poincareBall x0 r := by
  ext x
  simp only [PParabolic.Regularity.LocalEnergy.Hot.spatialBall,PParabolic.FunctionSpaces.Internal.poincareBall,mem_ofPred_eq,PParabolic.Analysis.spatialLength_eq_norm]

/-- Original nonnegative bounded forced supersolution data produce the exact
interior and prescribed-initial energy interfaces of the Harnack argument.
No Harnack estimate or persistence output is a premise. -/
theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.Weak.Trace.exists_forced_harnack_input {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val) (x0 : PParabolic.Space n) {R s T0 : ℝ}
    (hR : 0 < R) (hT0 : 0 < T0)
    {V f : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (hE : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+T0) V G)
    (hraw : PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0)) V G)
    (M F : ℝ)
    (hfm : AEStronglyMeasurable f (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0))))
    (hf : ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0)), |f y| ≤ F)
    (heq : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0)),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G Φ.val y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0))) =
        ∫ y, f y*Φ.val y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0)))
    (hbound : ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0)),
      0 ≤ V y ∧ V y ≤ M)
    (g : PParabolic.Space n → ℝ)
    (hgood : ∀ r : ℝ, 0 < r → r < 8*R →
      MemLp g 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ *
        ∫⁻ t in Ioo s (s+h), eLpNorm (fun x => V (x,t)-g x) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[>] 0) (𝓝 0)) :
    ∃ W : PParabolic.Space n × ℝ → ℝ,
      W =ᵐ[volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0))] V ∧
      (PParabolic.IsWeakSupersolutionWith p (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0)) W G ∧
        (∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0)), 0 ≤ W y) ∧
        MemLp W ∞ (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0))) ∧
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+T0) W G ∧
        ∀ r : ℝ, 0 < r → r < 8*R → ∀ t ∈ Ioo s (s+T0),
          MemLp (fun x => W (x,t)) 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
          Tendsto (fun a => eLpNorm (fun x => W (x,a)-W (x,t)) 2
            (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (𝓝[Ioo s (s+T0)] t) (𝓝 0)) ∧
      (∀ r : ℝ, 0 < r → r < 8*R →
        MemLp g 2 (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
        Tendsto (fun a => eLpNorm (fun x => W (x,a)-g x) 2
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r))) (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s (s+T0)) (𝓝 0)) := by
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+T0) =
      volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0)) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure,Measure.prod_restrict,← Measure.volume_eq_prod]
  let : IsFiniteMeasure (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R))) := by
    rw [Wiener.LocalEnergy.Weak.Trace.harnackBall_eq_poincareBall]
    exact isFiniteMeasure_restrict.mpr (PParabolic.FunctionSpaces.Internal.isBounded_poincareBall x0 (8*R)).measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (Ioo s (s+T0))) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  let : IsFiniteMeasure (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+T0)) :=
    inferInstanceAs (IsFiniteMeasure ((PParabolic.FunctionSpaces.spatialMeasure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R))).prod
      (volume.restrict (Ioo s (s+T0)))))
  have hfLp : MemLp f p.dual.q (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+T0)) := by
    apply MemLp.of_bound (by rwa [hμ]) F
    rw [hμ]
    exact hf.mono (fun _ hy => by simpa only [Real.norm_eq_abs] using hy)
  have hB : ∀ᵐ y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+T0), |V y| ≤ |M| := by
    rw [hμ]
    exact hbound.mono (fun _ hy => by rw [abs_of_nonneg hy.1]; exact hy.2.trans (le_abs_self M))
  have hsource : ∀ Φ : PParabolic.Analysis.smoothTestSubmodule (PParabolic.spaceTimeCylinder (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+T0)),
      (∫ y, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p V G Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+T0)) =
        ∫ y, f y*Φ.val y ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R)) s (s+T0) := by
    intro Φ
    rw [hμ]
    exact heq Φ
  rw [Wiener.LocalEnergy.Weak.Trace.harnackBall_eq_poincareBall] at hE hfLp hB hsource
  have hg : ∀ r : ℝ, 0 < r → r < 8*R →
      MemLp g 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r)) ∧
      Tendsto (fun h : ℝ => ENNReal.ofReal h⁻¹ * ∫⁻ t in Ioo s (s+h),
        eLpNorm (fun x => V (x,t)-g x) 2 (PParabolic.FunctionSpaces.spatialMeasure (PParabolic.FunctionSpaces.Internal.poincareBall x0 r)))
        (𝓝[>] 0) (𝓝 0) := by
    intro r hr hrR
    simpa only [Wiener.LocalEnergy.Weak.Trace.harnackBall_eq_poincareBall] using hgood r hr hrR
  obtain ⟨W,hWV,hWtop,hpaths,hcont,hinit⟩ := Wiener.LocalEnergy.Weak.Trace.exists_bounded_forced_ball_energy_representative
    hn p (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp) x0 (by positivity) (lt_add_of_pos_right s hT0)
    hE hfLp hsource (abs_nonneg M) hB g hg
  rw [← Wiener.LocalEnergy.Weak.Trace.harnackBall_eq_poincareBall] at hWV hWtop hpaths
  have hnon : ∀ᵐ y ∂volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8*R) ×ˢ Ioo s (s+T0)), 0 ≤ W y := by
    filter_upwards [hWV,hbound] with y hy hb
    rw [hy]
    exact hb.1
  refine ⟨W,hWV,⟨PParabolic.Regularity.Internal.LocalEnergy.raw_supersolution_congr_value hraw hWV.symm,hnon,hWtop,hpaths,?_⟩,?_⟩
  · intro r hr hrR t ht
    simpa only [Wiener.LocalEnergy.Weak.Trace.harnackBall_eq_poincareBall] using hcont r hr hrR t ht
  · intro r hr hrR
    simpa only [Wiener.LocalEnergy.Weak.Trace.harnackBall_eq_poincareBall] using hinit r hr hrR

end Wiener.LocalEnergy.Weak.Trace
