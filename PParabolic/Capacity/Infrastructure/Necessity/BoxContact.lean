/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.Affine.AddConstant
public import PParabolic.Dirichlet.Comparison.FiniteUnionComparison
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Dirichlet.Comparison.OpenSetComparison
public import PParabolic.Equation.Weak.ContinuousSubsolutionMaximum
public import PParabolic.Supersolutions.Properties
public import PParabolic.Supersolutions.ConstantFutureExtension
public import PParabolic.Supersolutions.Capacity.WeakToSuperparabolic
public import Mathlib.Topology.Basic
import PParabolic.Equation.Analysis.SmoothApproximation.BallMollifierSupport
import PParabolic.Dirichlet.BoxUnion.Geometry.FiniteBoxUnionCharts
import PParabolic.Regularity.Annular.Geometry
import PParabolic.Supersolutions.LocalEnergy.Weak.CanonicalSource
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.BoxUnionLiftedSolutionFamilies
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.ExistsUnique
public import PParabolic.Capacity.CompactReduction
import PParabolic.Obstacle.Penalty.ContinuousObstacleSource
import PParabolic.Regularity.Analysis.SmoothApproximation.MixedCompact
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology
open Wiener.Comparison
namespace Wiener.Comparison

private theorem weak_solution_add_constant_source_box_contact {n : ℕ} {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} {a b : ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b) u)
    (c : ℝ) :
    PParabolic.IsWeakSolution p (PParabolic.spaceTimeCylinder D a b)
      (fun z => u z + c) := by
  open LocalEnergy.Weak in
  rcases hu with ⟨huB, G, hG, heq⟩
  have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b =
      (volume : Measure (PParabolic.Space n × ℝ)).restrict (PParabolic.spaceTimeCylinder D a b) := by
    rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
    rfl
  have hlocal : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D a b u G := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hμ]
      exact huB.1
    · rw [hμ]
      exact hG.1
    · intro V hV hcV hVD α β haα hαβ hβb
      have hclosure : closure (PParabolic.spaceTimeCylinder V α β) = closure V ×ˢ Icc α β := by
        rw [PParabolic.spaceTimeCylinder, closure_prod_eq, closure_Ioo hαβ.ne]
      have hcompact : IsCompact (closure (PParabolic.spaceTimeCylinder V α β)) := by
        rw [hclosure]
        exact hcV.prod isCompact_Icc
      have hsubset : closure (PParabolic.spaceTimeCylinder V α β) ⊆ PParabolic.spaceTimeCylinder D a b := by
        rw [hclosure]
        rintro ⟨x, t⟩ ⟨hx, ht⟩
        exact ⟨hVD hx, ⟨haα.trans_le ht.1, (ht.2).trans_lt hβb⟩⟩
      exact hG.2 V hV α β hαβ hcompact hsubset
  let hlocalSolution : PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution p D a b u G := {
    toHasLocalEnergy := hlocal
    equation := fun φ => by
      rw [hμ]
      exact heq φ
  }
  let hshift := (PParabolic.Equation.LocalEnergy.Weak.IsLocalWeakSolution.Internal.add_const (h := hlocalSolution) c)
  obtain ⟨hshiftB, hshiftG⟩ := hshift.toHasLocalEnergy.open_carriers
  refine ⟨hshiftB, G, hshiftG, ?_⟩
  intro φ
  rw [← hμ]
  exact hshift.equation φ

end Wiener.Comparison

namespace Wiener.Necessity



theorem _root_.PParabolic.Capacity.Internal.Necessity.superparabolic_add_constant_source {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v : PParabolic.Space n × ℝ → EReal} {c : ℝ}
    (hv : PParabolic.IsSuperparabolic p U v) :
    PParabolic.IsSuperparabolic p U (fun z => v z + (c : EReal)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hv.1.add' continuousOn_const.lowerSemicontinuousOn fun z hz =>
      EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot c)) (Or.inl (hv.2.1 z hz))
  · intro z hz hbot
    rcases EReal.add_eq_bot_iff.mp hbot with h | h
    · exact hv.2.1 z hz h
    · exact EReal.coe_ne_bot c h
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfinite⟩
    refine ⟨hz, ?_⟩
    intro htop
    have hcoe : ((v z).toReal : EReal) = v z :=
      EReal.coe_toReal hfinite (hv.2.1 z hz)
    have heq : v z + (c : EReal) = ((v z).toReal + c : ℝ) := by
      rw [EReal.coe_add, hcoe]
    change v z + (c : EReal) = ⊤ at htop
    rw [heq] at htop
    exact (EReal.coe_ne_top _) htop
  · intro a b s t hab hst hcl h hcont hpar hbd z hz
    have hcont' : ContinuousOn (fun y => h y-c)
        (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)) := hcont.sub continuousOn_const
    have hpar' : PParabolic.IsPParabolic p
        (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox a b) s t) (fun y => h y - c) := by
      refine ⟨hcont'.mono subset_closure, ?_⟩
      have hweak := hpar.2
      change PParabolic.IsWeakSolution p
        (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox a b) s t) h at hweak
      exact Wiener.Comparison.weak_solution_add_constant_source_box_contact hweak (-c)
    have hbd' : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
        ((h y - c : ℝ) : EReal) ≤ v y := by
      intro y hy
      have hyU := hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy)
      by_cases htop : v y = ⊤
      · simp [htop]
      · have hbot : v y ≠ ⊥ := hv.2.1 y hyU
        have hcoe : ((v y).toReal : EReal) = v y := EReal.coe_toReal htop hbot
        have hreal : h y ≤ (v y).toReal+c := by
          have hh : (h y : EReal) ≤ v y + (c : EReal) := hbd y hy
          rw [← hcoe, ← EReal.coe_add] at hh
          exact EReal.coe_le_coe_iff.mp hh
        have hreal' : h y-c ≤ (v y).toReal := by linarith
        have hcoe' : ((h y-c : ℝ) : EReal) ≤ ((v y).toReal : ℝ) :=
          EReal.coe_le_coe_iff.mpr hreal'
        rw [← hcoe]
        exact hcoe'
    have hcompare := hv.2.2.2 a b s t hab hst hcl (fun y => h y-c) hcont' hpar' hbd' z hz
    by_cases htop : v z = ⊤
    · simp [htop]
    · have hbot : v z ≠ ⊥ := hv.2.1 z (hcl (subset_closure hz))
      have hcoe : ((v z).toReal : EReal) = v z := EReal.coe_toReal htop hbot
      have hreal : h z-c ≤ (v z).toReal := by
        have hh := hcompare
        rw [← hcoe] at hh
        exact EReal.coe_le_coe_iff.mp hh
      have hreal' : h z ≤ (v z).toReal+c := by linarith
      change (h z : EReal) ≤ v z + (c : EReal)
      rw [← hcoe, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mpr hreal'

private theorem boxContactWeakSolutionNegSource {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {u : PParabolic.Space n × ℝ → ℝ}
    (hu : PParabolic.IsWeakSolution p U u) :
    PParabolic.IsWeakSolution p U (fun z => -u z) := by
  rcases hu with ⟨huB, G, hG, heq⟩
  refine ⟨PParabolic.Equation.Internal.Comparison.localBochnerSobolev_neg huB, fun z => -G z,
    PParabolic.Equation.Internal.Comparison.coherentSpatialGradient_neg hG, ?_⟩
  intro φ
  have hneg : PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p (fun z => -u z)
      (fun z => -G z) φ = fun z => -PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ z := by
    funext z
    exact PParabolic.Equation.Internal.Comparison.weakIntegrand_neg_value_gradient p u G φ z
  rw [hneg, integral_neg, heq φ, neg_zero]


private theorem boxContactRamp_nonneg (l h t : ℝ) :
    0 ≤ max 0 (min 1 ((t-l)/(h-l))) := le_max_left _ _

private theorem boxContactRamp_le_one (l h t : ℝ) :
    max 0 (min 1 ((t-l)/(h-l))) ≤ 1 := by
  exact max_le (by norm_num) (min_le_left _ _)

private theorem boxContactRamp_monotone {l h : ℝ} (hlh : l < h) :
    Monotone (fun t : ℝ => max 0 (min 1 ((t-l)/(h-l)))) := by
  intro x y hxy
  apply max_le_max_left
  exact min_le_min_left _ ((div_le_div_of_nonneg_right (sub_le_sub_right hxy l)
    (by positivity : 0 ≤ h-l)))

theorem _root_.PParabolic.Capacity.Internal.Necessity.boxContactRamp_continuous (l h : ℝ) :
    Continuous (fun t : ℝ => max 0 (min 1 ((t-l)/(h-l)))) := by
  have h0 : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have h1 : Continuous (fun _ : ℝ => (1 : ℝ)) := continuous_const
  have hlin : Continuous (fun t : ℝ => (t-l)/(h-l)) := by
    convert ((continuous_id.add (continuous_const : Continuous fun _ : ℝ => -l)).div_const (h-l)) using 1
    ext t
    rfl
  exact h0.max (h1.min hlin)

theorem _root_.PParabolic.Capacity.Internal.Necessity.boxContactRamp_eq_zero_of_le {l h t : ℝ} (hlh : l < h) (ht : t ≤ l) :
    max 0 (min 1 ((t-l)/(h-l))) = 0 := by
  have hd : 0 < h-l := sub_pos.mpr hlh
  have hq : (t-l)/(h-l) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hd.le
  have hq1 : (t-l)/(h-l) ≤ 1 := hq.trans (by norm_num)
  rw [min_eq_right hq1, max_eq_left hq]

theorem _root_.PParabolic.Capacity.Internal.Necessity.boxContactRamp_eq_one_of_ge {l h t : ℝ} (hlh : l < h) (ht : h ≤ t) :
    max 0 (min 1 ((t-l)/(h-l))) = 1 := by
  have hd : 0 < h-l := sub_pos.mpr hlh
  have hq : 1 ≤ (t-l)/(h-l) := (le_div_iff₀ hd).2 (by linarith)
  have hq0 : 0 ≤ (t-l)/(h-l) := (by norm_num : (0 : ℝ) ≤ 1).trans hq
  rw [min_eq_left hq]
  norm_num

private theorem boxContactWeight_continuous {n : ℕ} (lo hi clo chi : PParabolic.Space n) :
    Continuous (fun x : PParabolic.Space n =>
      ∏ i ∈ (Finset.univ : Finset (Fin n)),
        (max 0 (min 1 ((x i - lo i)/(clo i-lo i)))) *
        (max 0 (min 1 (((-x i)-(-hi i))/((-chi i)-(-hi i)))))) := by
  apply continuous_finsetProd Finset.univ
  intro i hiI
  exact (PParabolic.Capacity.Internal.Necessity.boxContactRamp_continuous _ _).comp (continuous_apply i) |>.mul
    ((PParabolic.Capacity.Internal.Necessity.boxContactRamp_continuous _ _).comp (continuous_neg.comp (continuous_apply i)))

private theorem boxContactWeight_eq_one_of_mem {n : ℕ} (lo hi clo chi x : PParabolic.Space n)
    (hlo : ∀ i, lo i < clo i) (hhi : ∀ i, chi i < hi i)
    (hx : x ∈ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i))) :
    (∏ i ∈ (Finset.univ : Finset (Fin n)),
      (max 0 (min 1 ((x i - lo i)/(clo i-lo i)))) *
      (max 0 (min 1 (((-x i)-(-hi i))/((-chi i)-(-hi i))))) ) = 1 := by
  apply Finset.prod_eq_one
  intro i hiI
  have hx_i := hx i (mem_univ i)
  rw [PParabolic.Capacity.Internal.Necessity.boxContactRamp_eq_one_of_ge (hlo i) hx_i.1,
      PParabolic.Capacity.Internal.Necessity.boxContactRamp_eq_one_of_ge (by linarith [hhi i]) (by linarith [hx_i.2])]
  norm_num

private theorem boxContactWeight_eq_zero_lower {n : ℕ} (lo hi clo chi x : PParabolic.Space n)
    (i : Fin n) (hlo : lo i < clo i) (hx : x i ≤ lo i) :
    (∏ j ∈ (Finset.univ : Finset (Fin n)),
      (max 0 (min 1 ((x j - lo j)/(clo j-lo j)))) *
      (max 0 (min 1 (((-x j)-(-hi j))/((-chi j)-(-hi j))))) ) = 0 := by
  apply Finset.prod_eq_zero (s := Finset.univ) (i := i) (Finset.mem_univ i)
  rw [PParabolic.Capacity.Internal.Necessity.boxContactRamp_eq_zero_of_le hlo hx]
  simp

private theorem boxContactWeight_eq_zero_upper {n : ℕ} (lo hi clo chi x : PParabolic.Space n)
    (i : Fin n) (hhi : chi i < hi i) (hx : hi i ≤ x i) :
    (∏ j ∈ (Finset.univ : Finset (Fin n)),
      (max 0 (min 1 ((x j - lo j)/(clo j-lo j)))) *
      (max 0 (min 1 (((-x j)-(-hi j))/((-chi j)-(-hi j))))) ) = 0 := by
  apply Finset.prod_eq_zero (s := Finset.univ) (i := i) (Finset.mem_univ i)
  rw [PParabolic.Capacity.Internal.Necessity.boxContactRamp_eq_zero_of_le (l := -hi i) (h := -chi i) (t := -x i)
    (by linarith [hhi]) (by linarith)]
  simp


private theorem boxContact_annular_E1_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (dlo dhi clo chi : PParabolic.Space n)
    (hD1 : ∀ i, dlo i < dhi i)
    (_hC : ∀ i, clo i ≤ chi i)
    (hCint : ∀ i, clo i < chi i)
    (hcompact : ∀ i, dlo i < clo i ∧ chi i < dhi i)
    (s T amp τ : ℝ) (hsa : s < τ) (hτT : τ < T)
 :
    let D1 := PParabolic.Analysis.Comparison.spatialBox dlo dhi
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i => Set.Icc (clo i) (chi i))
    let G := D1 \ C
    ∃ w : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn w (closure G ×ˢ Set.Icc s (T+1)) ∧
      PParabolic.IsWeakSolution p (G ×ˢ Set.Ioo s (T+1)) w ∧
      (∀ x ∈ closure G, w (x,s) = 0) ∧
      (∀ x ∈ frontier G, x ∈ C → ∀ t ∈ Set.Icc s (T+1),
        w (x,t) = amp * max 0 (min 1 ((t-s)/(τ-s)))) ∧
      (∀ x ∈ frontier G, x ∉ C → ∀ t ∈ Set.Icc s (T+1), w (x,t) = 0) := by
  classical
  have _ := hCint
  let D1 : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox dlo dhi
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i))
  let G : Set (PParabolic.Space n) := D1 \ C
  have hlow : 2*(n:ℝ)/((n:ℝ)+1) < p.val := by
    rcases hp with hpLow | hpHigh
    · exact hpLow.1
    · have hnreal : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hratio : 2*(n:ℝ)/((n:ℝ)+1) < 2 := by
        apply (div_lt_iff₀ (by positivity : 0 < (n:ℝ)+1)).2
        nlinarith
      exact hratio.trans hpHigh
  have hpne : p.val ≠ 2 := by
    rcases hp with hpLow | hpHigh
    · exact ne_of_lt hpLow.2
    · exact ne_of_gt hpHigh
  have hD1open : IsOpen D1 := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen dlo dhi
  have hCclosed : IsClosed C := by
    dsimp [C]
    exact isClosed_set_pi (fun i _ => isClosed_Icc)
  have hGopen : IsOpen G := by
    change IsOpen (D1 ∩ Cᶜ)
    exact hD1open.inter hCclosed.isOpen_compl
  have hCeq : PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox clo chi = C := by
    ext x
    change (∀ i, clo i ≤ x i ∧ x i ≤ chi i) ↔
      (∀ i ∈ Set.univ, x i ∈ Set.Icc (clo i) (chi i))
    simp only [mem_univ, true_implies, mem_Icc]
  have hGeq : PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus dlo dhi clo chi = G := by
    change (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ PParabolic.Dirichlet.Internal.Comparison.closedCoordinateBox clo chi) =
      (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C)
    rw [hCeq]
  let K : Set (PParabolic.Space n × ℝ) := closure G ×ˢ Set.Icc s (T+1)
  let P : Set (PParabolic.Space n × ℝ) :=
    (closure G ×ˢ {s}) ∪ (frontier G ×ˢ Set.Icc s (T+1))
  have hprod := PParabolic.Dirichlet.Internal.Comparison.rectangularAnnulus_dirichlet_source hn p hp dlo dhi clo chi
    hD1 hCint hcompact s (T+1) (by linarith)
  have hprod' := hprod
  dsimp only at hprod'
  rw [hGeq] at hprod'
  have hPsubsetK : P ⊆ K := by
    intro z hz
    rcases hz with hbottom | hlateral
    · rcases hbottom with ⟨hx, ht⟩
      have hts : z.2 = s := by simpa using ht
      refine ⟨hx, ?_⟩
      rw [hts]
      exact ⟨le_rfl, by linarith⟩
    · exact ⟨frontier_subset_closure hlateral.1, hlateral.2⟩
  have hDtype :
      (∀ f : P → ℝ, Continuous f →
        ∃! u : C(K, ℝ),
          (∀ (z : K) (hz : (z : PParabolic.Space n × ℝ) ∈ P), u z = f ⟨z, hz⟩) ∧
          ∃ v : PParabolic.Space n × ℝ → ℝ,
            PParabolic.IsWeakSolution p (G ×ˢ Set.Ioo s (T+1)) v ∧
            ∀ z : K, v z = u z) ∧
      ∀ (f g : P → ℝ), Continuous f → Continuous g →
        (∀ z : P, f z ≤ g z) →
        ∃ vf vg : PParabolic.Space n × ℝ → ℝ,
          ContinuousOn vf K ∧
          PParabolic.IsWeakSolution p (G ×ˢ Set.Ioo s (T+1)) vf ∧
          (∀ z : P, vf z = f z) ∧
          ContinuousOn vg K ∧
          PParabolic.IsWeakSolution p (G ×ˢ Set.Ioo s (T+1)) vg ∧
          (∀ z : P, vg z = g z) ∧
          (∀ z ∈ K, vf z ≤ vg z) ∧
          (∀ v : PParabolic.Space n × ℝ → ℝ, ContinuousOn v K →
            PParabolic.IsWeakSolution p (G ×ˢ Set.Ioo s (T+1)) v →
            (∀ z : P, v z = f z) → ∀ z ∈ K, v z = vf z) := by
    constructor
    · intro f hf
      let fC : C(P, ℝ) := ⟨f, hf⟩
      obtain ⟨u, hucont, huweak, huTrace, huUnique⟩ := hprod'.1 fC
      let uK : C(K, ℝ) :=
        ⟨K.domRestrict u, (continuousOn_iff_continuous_domRestrict).mp hucont⟩
      have huBoundary : ∀ (z : K) (hz : (z : PParabolic.Space n × ℝ) ∈ P),
          uK z = f ⟨z, hz⟩ := by
        intro z hz
        change u z = f ⟨z, hz⟩
        simpa [fC] using huTrace z.val hz
      refine ⟨uK, ⟨huBoundary, ⟨u, huweak, ?_⟩⟩, ?_⟩
      · intro z
        rfl
      · intro u' hu'
        rcases hu' with ⟨hu'Boundary, ⟨v, hvweak, hvEq⟩⟩
        have hvcont : ContinuousOn v K := by
          apply (continuousOn_iff_continuous_domRestrict).2
          have heq : K.domRestrict v = u' := by
            ext z
            exact hvEq z
          rw [heq]
          exact u'.continuous
        have hvBoundary : ∀ z : P, v z = f z := by
          intro z
          let zK : K := ⟨z, hPsubsetK z.property⟩
          calc
            v z = v zK := rfl
            _ = u' zK := hvEq zK
            _ = f z := hu'Boundary zK z.property
        have hvBoundaryProd :
            ∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ P), v z = fC ⟨z, hz⟩ := by
          intro z hz
          simpa [fC] using hvBoundary ⟨z, hz⟩
        have hvUnique := huUnique v hvcont hvweak hvBoundaryProd
        apply ContinuousMap.ext
        intro z
        calc
          u' z = v z := (hvEq z).symm
          _ = u z := hvUnique z z.property
          _ = uK z := rfl
    · intro f g hf hg hfg
      let fC : C(P, ℝ) := ⟨f, hf⟩
      let gC : C(P, ℝ) := ⟨g, hg⟩
      obtain ⟨vf, hvfcont, hvfweak, hvfTrace, hvfUnique⟩ := hprod'.1 fC
      obtain ⟨vg, hvgcont, hvgweak, hvgTrace, _hvgUnique⟩ := hprod'.1 gC
      have hvfBoundary : ∀ z : P, vf z = f z := by
        intro z
        simpa [fC] using hvfTrace z.val z.property
      have hvgBoundary : ∀ z : P, vg z = g z := by
        intro z
        simpa [gC] using hvgTrace z.val z.property
      have hvOrder : ∀ z ∈ K, vf z ≤ vg z :=
        hprod'.2 vf vg hvfcont hvgcont hvfweak hvgweak (by
          intro z hz
          calc
            vf z = f ⟨z, hz⟩ := hvfBoundary ⟨z, hz⟩
            _ ≤ g ⟨z, hz⟩ := hfg ⟨z, hz⟩
            _ = vg z := (hvgBoundary ⟨z, hz⟩).symm)
      refine ⟨vf, vg, hvfcont, hvfweak, hvfBoundary,
        hvgcont, hvgweak, hvgBoundary, hvOrder, ?_⟩
      intro v hvcont hvweak hvBoundary
      have hvBoundaryProd :
          ∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ P), v z = fC ⟨z, hz⟩ := by
        intro z hz
        simpa [fC] using hvBoundary ⟨z, hz⟩
      exact hvfUnique v hvcont hvweak hvBoundaryProd
  let χ : ℝ → ℝ := fun t => max 0 (min 1 ((t-s)/(τ-s)))
  let W : PParabolic.Space n → ℝ := fun x => (∏ i ∈ (Finset.univ : Finset (Fin n)), (max 0 (min 1 ((x i - dlo i)/(clo i-dlo i)))) * (max 0 (min 1 (((-x i)-(-dhi i))/((-chi i)-(-dhi i))))))
  let data : PParabolic.Space n × ℝ → ℝ := fun z => amp * χ z.2 * W z.1
  let f : P → ℝ := fun z => data z.val
  have hWcont : Continuous W := by
    dsimp [W]
    exact boxContactWeight_continuous dlo dhi clo chi
  have hχcont : Continuous χ := by
    dsimp [χ]
    exact PParabolic.Capacity.Internal.Necessity.boxContactRamp_continuous s τ
  have hdataCont : Continuous data := by
    dsimp [data]
    exact continuous_const.mul (hχcont.comp continuous_snd) |>.mul
      (hWcont.comp continuous_fst)
  have hf : Continuous f := by
    dsimp [f]
    exact hdataCont.comp continuous_subtype_val
  have hCsubsetD : C ⊆ D1 := by
    intro x hx
    change ∀ i, dlo i < x i ∧ x i < dhi i
    intro i
    have hx_i := hx i (mem_univ i)
    exact ⟨lt_of_lt_of_le (hcompact i).1 hx_i.1,
      lt_of_le_of_lt hx_i.2 (hcompact i).2⟩
  have hGsubsetD : G ⊆ D1 := fun _ hz => hz.1
  have hfront : ∀ x ∈ frontier G, x ∈ C ∨ x ∈ frontier D1 := by
    intro x hx
    have hxclD : x ∈ closure D1 := closure_mono hGsubsetD (frontier_subset_closure hx)
    rw [hGopen.frontier_eq] at hx
    by_cases hxC : x ∈ C
    · exact Or.inl hxC
    · have hxD : x ∉ D1 := by
        intro h
        exact hx.2 ⟨h, hxC⟩
      exact Or.inr (by rw [hD1open.frontier_eq]; exact ⟨hxclD, hxD⟩)
  have hWinner (x : PParabolic.Space n) (hx : x ∈ C) : W x = 1 := by
    dsimp [W, C] at *
    exact boxContactWeight_eq_one_of_mem dlo dhi clo chi x
      (fun i => (hcompact i).1) (fun i => (hcompact i).2) hx
  have hWouter (x : PParabolic.Space n) (hx : x ∈ frontier D1) : W x = 0 := by
    have hxcl : x ∈ closure D1 := frontier_subset_closure hx
    have hxnot : x ∉ D1 := by
      rw [hD1open.frontier_eq] at hx
      exact hx.2
    have hxcoords : ∀ i, dlo i ≤ x i ∧ x i ≤ dhi i := by
      let B : Set (PParabolic.Space n) := ⋂ i : Fin n, {y : PParabolic.Space n | y i ∈ Set.Icc (dlo i) (dhi i)}
      have hclosed : IsClosed B := by
        dsimp [B]
        apply isClosed_iInter
        intro i
        exact isClosed_Icc.preimage (continuous_apply i)
      have hsubset : D1 ⊆ B := by
        intro y hy
        apply mem_iInter.mpr
        intro i
        exact ⟨(hy i).1.le, (hy i).2.le⟩
      have hclosure := closure_minimal hsubset hclosed hxcl
      intro i
      exact mem_iInter.mp hclosure i
    have hnotall : ¬ ∀ i, dlo i < x i ∧ x i < dhi i := by
      intro hh
      exact hxnot hh
    obtain ⟨i, hi⟩ := not_forall.mp hnotall
    have hi' : ¬ (dlo i < x i ∧ x i < dhi i) := hi
    rcases not_and_or.mp hi' with hlo' | hhi'
    · exact boxContactWeight_eq_zero_lower dlo dhi clo chi x i (hcompact i).1
        (le_of_not_gt hlo')
    · exact boxContactWeight_eq_zero_upper dlo dhi clo chi x i (hcompact i).2
        (le_of_not_gt hhi')
  have hχs : χ s = 0 := by
    dsimp [χ]
    exact PParabolic.Capacity.Internal.Necessity.boxContactRamp_eq_zero_of_le hsa le_rfl
  have hχtau : ∀ t ∈ Set.Icc τ (T+1), χ t = 1 := by
    intro t ht
    dsimp [χ]
    exact PParabolic.Capacity.Internal.Necessity.boxContactRamp_eq_one_of_ge hsa ht.1
  have hdataBottom : ∀ x ∈ closure G, data (x,s) = 0 := by
    intro x hx
    simp [data, hχs]
  have hdataInner : ∀ x ∈ frontier G, x ∈ C → ∀ t ∈ Set.Icc s (T+1),
      data (x,t) = amp * χ t := by
    intro x hx hxC t ht
    simp [data, hWinner x hxC]
  have hdataOuter : ∀ x ∈ frontier G, x ∉ C → ∀ t ∈ Set.Icc s (T+1),
      data (x,t) = 0 := by
    intro x hx hxC t ht
    have hxouter : x ∈ frontier D1 := (hfront x hx).resolve_left hxC
    simp [data, hWouter x hxouter]
  obtain ⟨u, huData, _hUnique⟩ := hDtype.1 f hf
  rcases huData with ⟨huTrace, ⟨w, hwWeak, hwRep⟩⟩
  have hwcont : ContinuousOn w K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : K.domRestrict w = u := by
      ext z
      exact hwRep z
    rw [heq]
    exact u.continuous
  have hwtrace (z : PParabolic.Space n × ℝ) (hzK : z ∈ K) (hzP : z ∈ P) :
      w z = data z := by
    let zK : K := ⟨z, hzK⟩
    calc
      w z = u zK := hwRep zK
      _ = f ⟨z, hzP⟩ := huTrace zK hzP
      _ = data z := rfl
  refine ⟨w, hwcont, hwWeak, ?_, ?_, ?_⟩
  · intro x hx
    have hzK : (x,s) ∈ K := ⟨hx, ⟨le_rfl, by linarith⟩⟩
    have hzP : (x,s) ∈ P := Or.inl ⟨hx, rfl⟩
    rw [hwtrace (x,s) hzK hzP]
    exact hdataBottom x hx
  · intro x hx hxC t ht
    have hzK : (x,t) ∈ K := ⟨frontier_subset_closure hx, ht⟩
    have hzP : (x,t) ∈ P := Or.inr ⟨hx, ht⟩
    rw [hwtrace (x,t) hzK hzP]
    exact hdataInner x hx hxC t ht
  · intro x hx hxC t ht
    have hzK : (x,t) ∈ K := ⟨frontier_subset_closure hx, ht⟩
    have hzP : (x,t) ∈ P := Or.inr ⟨hx, ht⟩
    rw [hwtrace (x,t) hzK hzP]
    exact hdataOuter x hx hxC t ht
end Wiener.Necessity
namespace Wiener.Necessity
open Set MeasureTheory Filter Wiener
open scoped Topology

private theorem boxContact_exists_outer_box_source {n : ℕ}
    (R : ℝ) (clo chi : PParabolic.Space n) (hCint : ∀ i, clo i < chi i)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i)) ⊆
      PParabolic.euclideanBall (n := n) R) :
    ∃ dlo dhi : PParabolic.Space n,
      (∀ i, dlo i < dhi i) ∧
      (∀ i, dlo i < clo i ∧ chi i < dhi i) ∧
      closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ⊆ PParabolic.euclideanBall (n := n) R := by
  classical
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i))
  have hCcompact : IsCompact C := by
    dsimp [C]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hCnonempty : C.Nonempty := by
    let x : PParabolic.Space n := fun i => (clo i + chi i) / 2
    refine ⟨x, ?_⟩
    change ∀ i ∈ Set.univ, x i ∈ Set.Icc (clo i) (chi i)
    intro i _
    dsimp [x]
    constructor <;> linarith [hCint i]
  have hlencont : ContinuousOn (PParabolic.spatialLength (n := n)) C :=
    (PParabolic.Regularity.LocalEnergy.Annular.continuous_spatialLength n).continuousOn
  obtain ⟨x₀, hx₀C, hmax⟩ := hCcompact.exists_isMaxOn hCnonempty hlencont
  have hx₀ball : PParabolic.spatialLength x₀ < R := hCball hx₀C
  let M : ℝ := PParabolic.spatialLength x₀
  have hMR : M < R := hx₀ball
  let L : ℝ := ‖PParabolic.HilbertVec.ofVecL n‖ + 1
  have hLpos : 0 < L := by dsimp [L]; positivity
  let ε : ℝ := (R-M)/(2*L)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hLε : L*ε < R-M := by
    have heq : L*ε = (R-M)/2 := by
      dsimp [ε]
      field_simp
    rw [heq]
    linarith
  let dlo : PParabolic.Space n := fun i => clo i-ε
  let dhi : PParabolic.Space n := fun i => chi i+ε
  have hD1 : ∀ i, dlo i < dhi i := by
    intro i
    dsimp [dlo,dhi]
    linarith [(hCint i).le]
  have hcompact : ∀ i, dlo i < clo i ∧ chi i < dhi i := by
    intro i
    dsimp [dlo,dhi]
    exact ⟨by linarith, by linarith⟩
  have hD1ball : closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ⊆ PParabolic.euclideanBall (n := n) R := by
    intro y hy
    have hycoord := PParabolic.Dirichlet.Internal.Comparison.spatialBox_closure_coordinate_bounds dlo dhi hy
    let x : PParabolic.Space n := fun i => max (clo i) (min (chi i) (y i))
    have hxC : x ∈ C := by
      change ∀ i ∈ Set.univ, x i ∈ Set.Icc (clo i) (chi i)
      intro i _
      dsimp [x]
      exact ⟨le_max_left _ _, max_le (hCint i).le (min_le_left _ _)⟩
    have hyx (i : Fin n) : |y i-x i| ≤ ε := by
      have hlow := (hycoord i).1
      have hhigh := (hycoord i).2
      dsimp [dlo,dhi] at hlow hhigh
      dsimp [x]
      by_cases hleft : y i < clo i
      · have hmin : min (chi i) (y i) = y i := min_eq_right (le_of_lt
          (lt_of_lt_of_le hleft (hCint i).le))
        have hmax' : max (clo i) (y i) = clo i := max_eq_left (le_of_lt hleft)
        rw [hmin,hmax',abs_le]
        constructor <;> linarith
      · by_cases hright : chi i < y i
        · have hmin : min (chi i) (y i) = chi i := min_eq_left (le_of_lt hright)
          have hmax' : max (clo i) (chi i) = chi i := max_eq_right (hCint i).le
          rw [hmin,hmax',abs_le]
          constructor <;> linarith
        · have hinsideLo : clo i ≤ y i := le_of_not_gt hleft
          have hinsideHi : y i ≤ chi i := le_of_not_gt hright
          rw [min_eq_right hinsideHi, max_eq_right hinsideLo, abs_le]
          constructor <;> linarith
    have hdist : ‖y-x‖ ≤ ε := by
      apply (pi_norm_le_iff_of_nonneg hε.le).2
      intro i
      change ‖y i-x i‖ ≤ ε
      simpa only [Real.norm_eq_abs] using hyx i
    have hLenDiff : PParabolic.spatialLength (y-x) ≤ L*ε := by
      exact (PParabolic.Equation.Internal.spatialLength_le_operatorNorm_mul (y-x)).trans
        (mul_le_mul_of_nonneg_left hdist (le_of_lt hLpos))
    have htriangle : PParabolic.spatialLength y ≤ PParabolic.spatialLength x + PParabolic.spatialLength (y-x) := by
      rw [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm, PParabolic.Analysis.spatialLength_eq_norm]
      have hv : PParabolic.HilbertVec.ofVec y = PParabolic.HilbertVec.ofVec x + PParabolic.HilbertVec.ofVec (y-x) := by
        ext i
        simp
      rw [hv]
      exact norm_add_le _ _
    have hbound : PParabolic.spatialLength y ≤ M+L*ε := by
      exact htriangle.trans (add_le_add (hmax hxC) hLenDiff)
    change PParabolic.spatialLength y < R
    exact hbound.trans_lt (by linarith)
  exact ⟨dlo,dhi,hD1,hcompact,hD1ball⟩

private theorem boxContact_superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) : PParabolic.IsSuperparabolic p U w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    apply LowerSemicontinuousWithinAt.congr_of_eventuallyEq (hv.1 z hz) hz
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact he hy
  · intro z hz
    rw [← he hz]
    exact hv.2.1 z hz
  · apply hv.2.2.1.trans
    apply closure_mono
    rintro z ⟨hz, hfin⟩
    exact ⟨hz, (he hz ▸ hfin)⟩
  · intro a b s t hab hst hcl h hc hp hb z hz
    rw [← he (hcl (subset_closure hz))]
    apply hv.2.2.2 a b s t hab hst hcl h hc hp _ z hz
    intro y hy
    rw [he (hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box a b s t hst hy))]
    exact hb y hy

private theorem boxContact_annular_superparabolic_source {n : ℕ} {p : PParabolic.Exponent}
    (hn : 2 ≤ n) {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSolution p U u)
    (hcont : ∀ z ∈ U, ContinuousAt u z) :
    PParabolic.IsSubparabolic p U (fun z => (u z : EReal)) := by
  have hnegWeak : PParabolic.IsWeakSupersolution p U (fun z => -u z) := by
    obtain ⟨g, hg⟩ := PParabolic.Equation.Internal.Comparison.openSolution_neg_exists_raw hu
    exact (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw p U hU
      (fun z => -u z)).mpr ⟨g, hg⟩
  have hLowerNeg : ∀ z ∈ U, ∃ V : Set (PParabolic.Space n × ℝ), V ∈ 𝓝 z ∧
      ∃ m : ℝ, ∀ᵐ y ∂(volume.restrict U).restrict V, m ≤ -u y := by
    intro z hz
    have hAt : ContinuousAt (fun y => -u y) z := (hcont z hz).neg
    have hstrict : -u z - 1 < -u z := by nlinarith
    have hnearScalar : Set.Ioi (-u z - 1) ∈ 𝓝 (-u z) :=
      isOpen_Ioi.mem_nhds hstrict
    have hnear : {y | -u z - 1 < -u y} ∈ 𝓝 z := by
      change ∀ᶠ y in 𝓝 z, -u z - 1 < -u y
      exact hAt.eventually hnearScalar
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
    let V := Metric.ball z δ
    refine ⟨V, Metric.ball_mem_nhds z hδ, -u z - 1, ?_⟩
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
    exact le_of_lt (hball hy)
  obtain ⟨uNeg, huNeg, hNegSuper⟩ :=
    PParabolic.IsWeakSupersolution.isSuperparabolic_essLiminf hn p U hU (fun z => -u z)
      hnegWeak hLowerNeg
  have hNegEq : EqOn uNeg (fun z => -(u z : EReal)) U := by
    intro z hz
    rw [huNeg ⟨z, hz⟩]
    have hAt : ContinuousAt (fun y => -u y) z := (hcont z hz).neg
    simpa using PParabolic.Analysis.LocalEnergy.Singular.Lower.essLiminf_eq_of_continuousAt
      U hU (fun y => -u y) ⟨z, hz⟩ hAt
  change PParabolic.IsSuperparabolic p U (fun z => -(u z : EReal))
  exact boxContact_superparabolic_congr_on hNegSuper hNegEq


private theorem boxContactRamp_bounds (l h t : ℝ) :
    0 ≤ max 0 (min 1 ((t-l)/(h-l))) ∧ max 0 (min 1 ((t-l)/(h-l))) ≤ 1 :=
  ⟨boxContactRamp_nonneg l h t, boxContactRamp_le_one l h t⟩

private theorem boxContact_superparabolic_restrict_open {n : ℕ} {p : PParabolic.Exponent}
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
  · intro a b s t hab hst hbox h hcont hpara hbd z hz
    exact hv.2.2.2 a b s t hab hst (hbox.trans hVU) h hcont hpara hbd z hz

private theorem boxContact_annular_majorant_comparison_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp τ : ℝ) (_hR : 0 < R) (_hbs : b < s)
    (hsτ : s < τ) (hτT : τ < T) (hamp : 0 < amp)
    (dlo dhi clo chi : PParabolic.Space n)
    (_hD1 : ∀ i, dlo i < dhi i)
    (_hC : ∀ i, clo i ≤ chi i)
    (_hcompact : ∀ i, dlo i < clo i ∧ chi i < dhi i)
    (hD1Q : closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc s (T+1) ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hwcont : ContinuousOn w (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))) ×ˢ Set.Icc s (T+1)))
    (hwWeak : PParabolic.IsWeakSolution p
      ((PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i))) ×ˢ
        Set.Ioo s (T+1)) w)
    (hWbottom : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))), w (x,s) = 0)
    (hWinner : ∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))),
      x ∈ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i)) →
      ∀ t ∈ Set.Icc s (T+1), w (x,t) = amp * max 0 (min 1 ((t-s)/(τ-s))))
    (hWouter : ∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))),
      x ∉ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i)) →
      ∀ t ∈ Set.Icc s (T+1), w (x,t) = 0) :
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i => Set.Icc (clo i) (chi i))
    let G : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
    ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, ∀ z ∈ G ×ˢ Set.Ioo s T,
      (w z : EReal) ≤ v z := by
  classical
  intro Q C G ψ
  let U : Set (PParabolic.Space n × ℝ) := G ×ˢ Set.Ioo s (T+1)
  let K : Set (PParabolic.Space n × ℝ) := closure G ×ˢ Set.Icc s (T+1)
  have hD1open : IsOpen (PParabolic.Analysis.Comparison.spatialBox dlo dhi) := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen dlo dhi
  have hCclosed : IsClosed C := by
    dsimp [C]
    exact isClosed_set_pi (fun i _ => isClosed_Icc)
  have hGopen : IsOpen G := by
    change IsOpen (PParabolic.Analysis.Comparison.spatialBox dlo dhi ∩ Cᶜ)
    exact hD1open.inter hCclosed.isOpen_compl
  have hGsubD1 : G ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi := fun _ hz => hz.1
  have hclosureG : closure G ⊆ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) := closure_mono hGsubD1
  have hD1compact : IsCompact (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi)) :=
    PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact dlo dhi
  have hGcompact : IsCompact (closure G) :=
    hD1compact.of_isClosed_subset isClosed_closure hclosureG
  have hKcompact : IsCompact K := by
    dsimp [K]
    exact hGcompact.prod isCompact_Icc
  have hUsubK : U ⊆ K := by
    rintro ⟨x,t⟩ ⟨hx, ht⟩
    exact ⟨subset_closure hx, ht.1.le, ht.2.le⟩
  have hUopen : IsOpen U := by
    dsimp [U]
    exact hGopen.prod isOpen_Ioo
  have hUbounded : Bornology.IsBounded U := hKcompact.isBounded.subset hUsubK
  have hUQ : U ⊆ Q := by
    intro z hz
    apply hD1Q
    exact ⟨hclosureG (subset_closure hz.1), ⟨hz.2.1.le, (hz.2.2).le⟩⟩
  have hKQ : K ⊆ Q := by
    intro z hz
    exact hD1Q ⟨hclosureG hz.1, hz.2⟩
  have hclosureU : closure U = K := by
    dsimp [U,K]
    rw [closure_prod_eq, closure_Ioo (by linarith : s < T+1).ne]
  have hWcontK : ContinuousOn w K := by
    dsimp [K,G,C]
    exact hwcont
  have hWusc : UpperSemicontinuousOn (fun z => (w z : EReal)) K :=
    (continuous_coe_real_ereal.comp_continuousOn hWcontK).upperSemicontinuousOn
  have hWsub : PParabolic.IsSubparabolic p U (fun z => (w z : EReal)) :=
    boxContact_annular_superparabolic_source hn hUopen w hwWeak (fun z hz => by
      exact (hwcont z (hUsubK hz)).continuousAt
        (mem_of_superset (hUopen.mem_nhds hz) hUsubK))
  have hshiftCompare : ∀ ε : ℝ, 0 < ε →
      ∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, ∀ z ∈ U, z.2 < T →
        (w z : EReal) ≤ v z + (ε : EReal) := by
    intro ε hε v hv z hz hzt
    let vε : PParabolic.Space n × ℝ → EReal := fun y => v y + (ε : EReal)
    have hvε : PParabolic.IsSuperparabolic p Q vε :=
      PParabolic.Capacity.Internal.Necessity.superparabolic_add_constant_source hv.1
    have hvεU : PParabolic.IsSuperparabolic p U vε :=
      boxContact_superparabolic_restrict_open hvε hUopen hUQ
    have hVls : LowerSemicontinuousOn vε Q := hvε.1
    have hbd : ∀ ζ ∈ frontier U, ζ.2 < T →
        ⊥ < Filter.liminf vε (𝓝[U] ζ) ∧
        Filter.limsup (fun y => (w y : EReal)) (𝓝[U] ζ) < ⊤ ∧
        Filter.limsup (fun y => (w y : EReal)) (𝓝[U] ζ) ≤ Filter.liminf vε (𝓝[U] ζ) := by
      intro ζ hζ hζT
      rw [hUopen.frontier_eq] at hζ
      have hζK : ζ ∈ K := by rw [← hclosureU]; exact hζ.1
      have hζQ : ζ ∈ Q := hKQ hζK
      have htime : s ≤ ζ.2 ∧ ζ.2 ≤ T+1 := hζK.2
      have hVnonneg : (0 : EReal) ≤ v ζ := (hv.2 ζ hζQ).1
      have hVpositive : (ε : EReal) ≤ vε ζ := by
        dsimp [vε]
        exact le_add_of_nonneg_left hVnonneg
      have hVlim : vε ζ ≤ Filter.liminf vε (𝓝[U] ζ) := by
        exact lowerSemicontinuousWithinAt_iff_le_liminf.mp
          ((hVls ζ hζQ).mono hUQ)
      have hPos : ⊥ < Filter.liminf vε (𝓝[U] ζ) :=
        (EReal.bot_lt_coe ε).trans_le (hVpositive.trans hVlim)
      have hWlim : Filter.limsup (fun y => (w y : EReal)) (𝓝[U] ζ) ≤
          (w ζ : EReal) := by
        exact upperSemicontinuousWithinAt_iff_limsup_le.mp
          ((hWusc ζ hζK).mono hUsubK)
      have hWfinite : Filter.limsup (fun y => (w y : EReal)) (𝓝[U] ζ) < ⊤ :=
        hWlim.trans_lt (EReal.coe_lt_top (w ζ))
      have hWboundary : (w ζ : EReal) ≤ vε ζ := by
        by_cases hbottom : ζ.2 = s
        · have hw0 := hWbottom ζ.1 hζK.1
          have hζeq : ζ = (ζ.1, s) := Prod.ext rfl hbottom
          rw [hζeq] at hVnonneg ⊢
          rw [hw0]
          dsimp [vε]
          have hEps : (0 : EReal) ≤ (ε : EReal) := EReal.coe_le_coe_iff.mpr hε.le
          exact add_nonneg hVnonneg hEps
        · have hstime : s < ζ.2 := lt_of_le_of_ne htime.1 (Ne.symm hbottom)
          have htimeTop : ζ.2 < T+1 := by linarith
          have hnotU : ζ.1 ∉ G := by
            intro hx
            apply hζ.2
            exact ⟨hx, ⟨hstime, htimeTop⟩⟩
          have hxfront : ζ.1 ∈ frontier G := by
            rw [hGopen.frontier_eq]
            exact ⟨hζK.1, hnotU⟩
          by_cases hxC : ζ.1 ∈ C
          · have hwinner := hWinner ζ.1 hxfront hxC ζ.2 ⟨htime.1, htime.2⟩
            rw [hwinner]
            have hχ := boxContactRamp_bounds s τ ζ.2
            have hmul : amp * max 0 (min 1 ((ζ.2-s)/(τ-s))) ≤ amp := by
              calc
                amp * max 0 (min 1 ((ζ.2-s)/(τ-s))) ≤ amp * 1 :=
                  mul_le_mul_of_nonneg_left hχ.2 hamp.le
                _ = amp := mul_one _
            have hψ : (amp : EReal) ≤ v ζ := by
              have hmem : ζ ∈ C ×ˢ Set.Icc s T := ⟨hxC, ⟨htime.1, hζT.le⟩⟩
              have hmajor := (hv.2 ζ hζQ).2
              have hψval : ψ ζ = amp := by
                dsimp [ψ]
                simp [hmem]
              rw [hψval] at hmajor
              exact hmajor
            have hEps : (0 : EReal) ≤ (ε : EReal) := EReal.coe_le_coe_iff.mpr hε.le
            have hvEps : v ζ ≤ v ζ + (ε : EReal) := le_add_of_nonneg_right hEps
            exact (EReal.coe_le_coe_iff.mpr hmul).trans (hψ.trans hvEps)
          · have hwouter := hWouter ζ.1 hxfront hxC ζ.2 ⟨htime.1, htime.2⟩
            rw [hwouter]
            dsimp [vε]
            have hEps : (0 : EReal) ≤ (ε : EReal) := EReal.coe_le_coe_iff.mpr hε.le
            have hvEps : v ζ ≤ v ζ + (ε : EReal) := le_add_of_nonneg_right hEps
            exact hVnonneg.trans hvEps
      exact ⟨hPos, hWfinite, (hWlim.trans hWboundary).trans hVlim⟩
    have hcmp := PParabolic.Dirichlet.Internal.Comparison.open_set_superparabolic_comparison_source hn p hp U hUopen
      hUbounded vε (fun y => (w y : EReal)) hvεU hWsub T hbd z hz hzt
    simpa [vε] using hcmp
  intro v hv z hz
  have hzU : z ∈ U := ⟨hz.1, ⟨hz.2.1, lt_trans hz.2.2 (by linarith)⟩⟩
  have hzT : z.2 < T := hz.2.2
  by_cases hvtop : v z = ⊤
  · simp [hvtop]
  · have hvbot : v z ≠ ⊥ := hv.1.2.1 z (hUQ hzU)
    have hcoeV : ((v z).toReal : EReal) = v z := EReal.coe_toReal hvtop hvbot
    have hreal : w z ≤ (v z).toReal := by
      by_contra hnot
      have hgap : 0 < w z - (v z).toReal := sub_pos.mpr (lt_of_not_ge hnot)
      let ε : ℝ := (w z - (v z).toReal)/2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hcmp := hshiftCompare ε hε v hv z hzU hzT
      have hcast : (w z : EReal) ≤ (((v z).toReal + ε : ℝ) : EReal) := by
        calc
          (w z : EReal) ≤ v z + (ε : EReal) := hcmp
          _ = (((v z).toReal + ε : ℝ) : EReal) := by
            calc
              v z + (ε : EReal) = ((v z).toReal : EReal) + (ε : EReal) :=
                congrArg (fun x : EReal => x + (ε : EReal)) hcoeV.symm
              _ = (((v z).toReal + ε : ℝ) : EReal) := by rw [← EReal.coe_add]
      have hreal' := EReal.coe_le_coe_iff.mp hcast
      dsimp [ε] at hreal'
      linarith
    rw [← hcoeV]
    exact EReal.coe_le_coe_iff.mpr hreal



private theorem boxContact_frontierG_of_box_boundary {n : ℕ}
    (lo hi clo chi x : PParabolic.Space n)
    (_hbox : ∀ i, lo i < hi i)
    (hinner : ∀ i, lo i < clo i ∧ chi i < hi i)
    (hxC : x ∈ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i)))
    (hxnotInt : x ∉ interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i)))) :
    x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox lo hi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))) := by
  let D1 : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox lo hi
  let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i))
  let G : Set (PParabolic.Space n) := D1 \ C
  have hDopen : IsOpen D1 := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen lo hi
  have hCclosed : IsClosed C := by
    dsimp [C]
    exact isClosed_set_pi (fun i _ => isClosed_Icc)
  have hGopen : IsOpen G := by
    change IsOpen (D1 ∩ Cᶜ)
    exact hDopen.inter hCclosed.isOpen_compl
  have hxD : x ∈ D1 := by
    change ∀ i, lo i < x i ∧ x i < hi i
    intro i
    have hxi := hxC i (mem_univ i)
    exact ⟨lt_of_lt_of_le (hinner i).1 hxi.1,
      lt_of_le_of_lt hxi.2 (hinner i).2⟩
  have hxnotG : x ∉ G := by
    intro hx
    exact hx.2 hxC
  have hxclG : x ∈ closure G := by
    apply mem_closure_iff_nhds.mpr
    intro V hV
    obtain ⟨r, hr, hballV⟩ := Metric.mem_nhds_iff.mp hV
    have hWopen : IsOpen (Metric.ball x r ∩ D1) := Metric.isOpen_ball.inter hDopen
    have hxW : x ∈ Metric.ball x r ∩ D1 := ⟨Metric.mem_ball_self hr, hxD⟩
    by_contra hnone
    have hsubset : Metric.ball x r ∩ D1 ⊆ C := by
      intro y hy
      by_contra hyC
      apply hnone
      exact ⟨y, hballV hy.1, ⟨hy.2, hyC⟩⟩
    have hWnhds : Metric.ball x r ∩ D1 ∈ 𝓝 x := hWopen.mem_nhds hxW
    have hxWInterior : x ∈ interior (Metric.ball x r ∩ D1) :=
      mem_interior_iff_mem_nhds.mpr hWnhds
    have hxInterior : x ∈ interior C := interior_mono hsubset hxWInterior
    exact hxnotInt hxInterior
  rw [hGopen.frontier_eq]
  exact ⟨hxclG, hxnotG⟩



private theorem boxContact_glued_boundary_value_source {n : ℕ}
    (amp τ s T : ℝ) (hsτ : s < τ)
    (dlo dhi clo chi : PParabolic.Space n)
    (hD1 : ∀ i, dlo i < dhi i)
    (hcompact : ∀ i, dlo i < clo i ∧ chi i < dhi i)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hWinner : ∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))),
      x ∈ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i)) →
      ∀ t ∈ Set.Icc s (T+1), w (x,t) = amp * max 0 (min 1 ((t-s)/(τ-s)))) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i => Set.Icc (clo i) (chi i))
    let χ : ℝ → ℝ := fun t => max 0 (min 1 ((t-s)/(τ-s)))
    let H : PParabolic.Space n × ℝ → ℝ := by
      classical
      exact fun z => if z.1 ∈ C then amp * χ z.2 else w z
    ∀ x ∈ C, x ∉ interior C → ∀ t ∈ Set.Ioo τ T,
      H (x,t) = amp ∧ w (x,t) = amp ∧ H (x,t) = w (x,t) := by
  classical
  intro C χ H x hxC hxnotInt t ht
  have hfront := boxContact_frontierG_of_box_boundary dlo dhi clo chi x hD1
    hcompact hxC hxnotInt
  have htime : t ∈ Set.Icc s (T+1) :=
    ⟨(lt_trans hsτ ht.1).le, (lt_trans ht.2 (by linarith)).le⟩
  have hχ : max 0 (min 1 ((t-s)/(τ-s))) = 1 :=
    PParabolic.Capacity.Internal.Necessity.boxContactRamp_eq_one_of_ge hsτ ht.1.le
  have hw : w (x,t) = amp := by
    rw [hWinner x hfront hxC t htime, hχ]
    ring
  have hH : H (x,t) = amp := by
    simp [H, hxC, χ, hχ]
  exact ⟨hH, hw, hH.trans hw.symm⟩


private theorem boxContact_side_contact_from_E1_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp τ : ℝ) (hR : 0 < R) (hbs : b < s)
    (hsτ : s < τ) (hτT : τ < T) (hamp : 0 < amp)
    (dlo dhi clo chi : PParabolic.Space n)
    (hD1 : ∀ i, dlo i < dhi i)
    (hC : ∀ i, clo i ≤ chi i)
    (hCint : ∀ i, clo i < chi i)
    (hcompact : ∀ i, dlo i < clo i ∧ chi i < dhi i)
    (hD1Q : closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc s (T+1) ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hwcont : ContinuousOn w (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))) ×ˢ Set.Icc s (T+1)))
    (hwWeak : PParabolic.IsWeakSolution p
      ((PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i))) ×ˢ
        Set.Ioo s (T+1)) w)
    (hWbottom : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))), w (x,s) = 0)
    (hWinner : ∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))),
      x ∈ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i)) →
      ∀ t ∈ Set.Icc s (T+1), w (x,t) = amp * max 0 (min 1 ((t-s)/(τ-s)))) 
    (hWouter : ∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))),
      x ∉ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i)) →
      ∀ t ∈ Set.Icc s (T+1), w (x,t) = 0) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i => Set.Icc (clo i) (chi i))
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
    ∀ x ∈ C, x ∉ interior C → ∀ t ∈ Set.Ioo τ T,
      (amp : EReal) ≤ PParabolic.balayage p R b ψ (x,t) := by
  classical
  have _ := hCint
  intro C ψ
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  let G : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox dlo dhi \ C
  let K : Set (PParabolic.Space n × ℝ) := closure G ×ˢ Set.Icc s (T+1)
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi
  have hD1open : IsOpen (PParabolic.Analysis.Comparison.spatialBox dlo dhi) := PParabolic.Equation.Internal.Comparison.spatialBox_isOpen dlo dhi
  have hCsubsetD1 : C ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi := by
    intro x hx
    change ∀ i, dlo i < x i ∧ x i < dhi i
    intro i
    have hxi := hx i (mem_univ i)
    exact ⟨lt_of_lt_of_le (hcompact i).1 hxi.1,
      lt_of_le_of_lt hxi.2 (hcompact i).2⟩
  have hGsubsetD1 : G ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi := fun _ hz => hz.1
  have hclosureG : closure G ⊆ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) := closure_mono hGsubsetD1
  have hGopen : IsOpen G := by
    have hCclosed : IsClosed C := by
      dsimp [C]
      exact isClosed_set_pi (fun i _ => isClosed_Icc)
    change IsOpen (PParabolic.Analysis.Comparison.spatialBox dlo dhi ∩ Cᶜ)
    exact hD1open.inter hCclosed.isOpen_compl
  have hKcompact : IsCompact K := by
    have hGcompact : IsCompact (closure G) :=
      (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact dlo dhi).of_isClosed_subset isClosed_closure hclosureG
    dsimp [K]
    exact hGcompact.prod isCompact_Icc
  have hWcontK : ContinuousOn w K := by
    dsimp [K,G,C]
    exact hwcont
  have hUC : UniformContinuousOn w K := hKcompact.uniformContinuousOn_of_continuous hWcontK
  have hWnear (x : PParabolic.Space n) (hxC : x ∈ C) (hxnotInt : x ∉ interior C)
      (t : ℝ) (ht : t ∈ Set.Ioo τ T) :
      ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
        PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x,t) r ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi ×ˢ Set.Ioo s T ∧
        ∀ y ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x,t) r, (amp-ε : ℝ) ≤
          PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ y := by
    intro ε hε
    let z : PParabolic.Space n × ℝ := (x,t)
    let D1 : Set (PParabolic.Space n) := PParabolic.Analysis.Comparison.spatialBox dlo dhi
    have hxD1 : x ∈ D1 := hCsubsetD1 hxC
    have hzO : z ∈ D1 ×ˢ Set.Ioo s T := ⟨hxD1, ⟨lt_trans hsτ ht.1, ht.2⟩⟩
    have hOopen : IsOpen (D1 ×ˢ Set.Ioo s T) := hD1open.prod isOpen_Ioo
    obtain ⟨δ, hδ, hδw⟩ := Metric.uniformContinuousOn_iff.mp hUC ε hε
    have hmetric : Metric.ball z δ ∈ 𝓝 z := Metric.ball_mem_nhds z hδ
    have hnear : Metric.ball z δ ∩ (D1 ×ˢ Set.Ioo s T) ∈ 𝓝 z :=
      inter_mem hmetric (hOopen.mem_nhds hzO)
    obtain ⟨r, hr, hball⟩ := PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small z hnear
    have hballQ : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z r ⊆ Q := by
      intro y hy
      have hyO : y ∈ D1 ×ˢ Set.Ioo s T := (hball hy).2
      exact hD1Q ⟨subset_closure hyO.1,
        ⟨hyO.2.1.le, (lt_trans hyO.2.2 (by linarith)).le⟩⟩
    have hzK : z ∈ K := by
      have hfront := boxContact_frontierG_of_box_boundary dlo dhi clo chi x hD1
        hcompact hxC hxnotInt
      have htime : t ∈ Set.Icc s (T+1) :=
        ⟨(lt_trans hsτ ht.1).le, (lt_trans ht.2 (by linarith)).le⟩
      exact ⟨frontier_subset_closure hfront, htime⟩
    have htime : t ∈ Set.Icc s (T+1) :=
      ⟨(lt_trans hsτ ht.1).le, (lt_trans ht.2 (by linarith)).le⟩
    have hzQ : z ∈ Q := hD1Q ⟨subset_closure hxD1, htime⟩
    have htrace : w z = amp := by
      have hglued := boxContact_glued_boundary_value_source amp τ s T hsτ
        dlo dhi clo chi hD1 hcompact w hWinner
      exact (hglued x hxC hxnotInt t ht).2.1
    refine ⟨r, hr, ?_, ?_⟩
    · intro y hy
      exact (hball hy).2
    intro y hy
    have hyO : y ∈ D1 ×ˢ Set.Ioo s T := (hball hy).2
    have hyQ : y ∈ Q := hD1Q ⟨subset_closure hyO.1, ⟨hyO.2.1.le, hyO.2.2.le.trans (by linarith)⟩⟩
    by_cases hyC : y.1 ∈ C
    · have hraw : (amp : EReal) ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ y := by
        change (amp : EReal) ≤ ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, v.val y
        apply le_iInf
        intro v
        have hmem : y ∈ C ×ˢ Set.Icc s T := ⟨hyC, ⟨hyO.2.1.le, hyO.2.2.le⟩⟩
        have hbound := (v.property.2 y hyQ).2
        simpa [ψ, hmem] using hbound
      exact le_trans (EReal.coe_le_coe_iff.mpr (by linarith)) hraw
    · have hyG : (y.1,y.2) ∈ G ×ˢ Set.Ioo s T := by
        exact ⟨⟨hyO.1, hyC⟩, hyO.2⟩
      have hraw : (w y : EReal) ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ y := by
        change (w y : EReal) ≤ ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, v.val y
        apply le_iInf
        intro v
        exact (boxContact_annular_majorant_comparison_source hn p hp R b s T amp τ
          hR hbs hsτ hτT hamp dlo dhi clo chi hD1 hC hcompact hD1Q w hwcont hwWeak
          hWbottom hWinner hWouter (v.val) v.property y hyG)
      have hyK : y ∈ K := ⟨subset_closure hyG.1,
        ⟨hyG.2.1.le, (lt_trans hyG.2.2 (by linarith)).le⟩⟩
      have hmetricY : dist z y < δ := by
        simpa only [Metric.mem_ball, dist_comm] using (hball hy).1
      have herr := hδw z hzK y hyK hmetricY
      have herr' : |w z - w y| < ε := by simpa only [Real.dist_eq] using herr
      have hreal : amp-ε ≤ w y := by
        rw [htrace] at herr'
        have hupper := (abs_lt.mp herr').2
        linarith
      exact (EReal.coe_le_coe_iff.mpr hreal).trans hraw
  have hApprox (x : PParabolic.Space n) (hxC : x ∈ C) (hxnotInt : x ∉ interior C)
      (t : ℝ) (ht : t ∈ Set.Ioo τ T) (ε : ℝ) (hε : 0 < ε) :
      (amp-ε : EReal) ≤ PParabolic.balayage p R b ψ (x,t) := by
    obtain ⟨r, hr, hballO, hraw⟩ := hWnear x hxC hxnotInt t ht ε hε
    have hballQ : PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x,t) r ⊆ Q := by
      intro y hy
      have hyO := hballO hy
      exact hD1Q ⟨subset_closure hyO.1,
        ⟨hyO.2.1.le, (lt_trans hyO.2.2 (by linarith)).le⟩⟩
    have hinf : (amp-ε : EReal) ≤
        PParabolic.Analysis.Internal.Comparison.ballInfimum (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ) (x,t) r := by
      change (amp-ε : EReal) ≤ ⨅ y : PParabolic.Analysis.Internal.Comparison.spaceTimeBall (x,t) r, PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ y
      apply le_iInf
      intro y
      exact hraw y.val y.property
    change (amp-ε : EReal) ≤ PParabolic.Analysis.Comparison.lowerRegularization Q (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ) (x,t)
    exact le_iSup_of_le ⟨r,hr,hballQ⟩ hinf
  intro x hxC hxnotInt t ht
  let P := PParabolic.balayage p R b ψ (x,t)
  have hhalf : ((amp/2 : ℝ) : EReal) ≤ P := by
    have h := hApprox x hxC hxnotInt t ht (amp/2) (half_pos hamp)
    have hcast : amp-amp/2 = amp/2 := by ring
    change (amp : EReal) - ((amp/2 : ℝ) : EReal) ≤ P at h
    rw [← EReal.coe_sub, hcast] at h
    exact h
  have hupper : P ≤ (amp : EReal) := by
    have hconst : (fun _ : PParabolic.Space n × ℝ => (amp : EReal)) ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ := by
      apply PParabolic.Supersolutions.Internal.Comparison.constant_mem_pointwiseMajorants p Q hQopen ψ amp hamp.le
      intro y hy
      by_cases hyK : y ∈ C ×ˢ Set.Icc s T
      · simp [ψ, hyK]
      · simp [ψ, hyK, hamp.le]
    have hraw : PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ (x,t) ≤ (amp : EReal) := by
      change (⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, v.val (x,t)) ≤ (amp : EReal)
      exact iInf_le_of_le ⟨fun _ => (amp : EReal), hconst⟩ le_rfl
    have henv := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Q hQopen (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ)
    have htime : t ∈ Set.Icc s (T+1) :=
      ⟨(lt_trans hsτ ht.1).le, (lt_trans ht.2 (by linarith)).le⟩
    exact (henv.2.1 (x,t) (hD1Q ⟨subset_closure (hCsubsetD1 hxC), htime⟩)).trans hraw
  have hPnebot : P ≠ ⊥ := by
    intro hbot
    have : (0:EReal) < ((amp/2 : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (half_pos hamp)
    rw [hbot] at hhalf
    have hpositive : (⊥ : EReal) < ((amp/2 : ℝ) : EReal) := EReal.bot_lt_coe _
    exact (not_le_of_gt hpositive) hhalf
  have hPnetop : P ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top amp) hupper
  have hPcoe : ((P.toReal : ℝ) : EReal) = P := EReal.coe_toReal hPnetop hPnebot
  have hreal : amp ≤ P.toReal := by
    by_contra hnot
    have hgap : 0 < amp-P.toReal := sub_pos.mpr (lt_of_not_ge hnot)
    let ε : ℝ := (amp-P.toReal)/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hlow := hApprox x hxC hxnotInt t ht ε hε
    have hrealLow : amp-ε ≤ P.toReal := by
      change (amp-ε : EReal) ≤ P at hlow
      rw [← hPcoe] at hlow
      exact EReal.coe_le_coe_iff.mp hlow
    dsimp [ε] at hrealLow
    linarith
  change (amp : EReal) ≤ P
  rw [← hPcoe]
  exact EReal.coe_le_coe_iff.mpr hreal


private theorem box_contact_interior_helper {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (R b s T a : ℝ) (_hR : 0 < R) (hbs : b < s)
    (hsT : s < T) (ha : 0 < a) (C : Set (PParabolic.Space n))
    (hK : C ×ˢ Set.Icc s T ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ interior C ×ˢ Set.Ioo s T) :
    ∃ ρ : ℝ, 0 < ρ ∧ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z ρ ⊆ C ×ˢ Set.Icc s T ∧
      (∀ v ∈ PParabolic.Supersolutions.Comparison.pointwiseMajorants p
          (PParabolic.Analysis.Comparison.continuationCylinder R b)
          ((C ×ˢ Set.Icc s T).indicator (fun _ => a)),
        ∀ y ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z ρ, (a : EReal) ≤ v y) ∧
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b)
        ((C ×ˢ Set.Icc s T).indicator (fun _ => a)) z = (a : EReal) ∧
      PParabolic.balayage p R b
        ((C ×ˢ Set.Icc s T).indicator (fun _ => a)) z = (a : EReal) := by
  have hU : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) :=
    (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hV : IsOpen (interior C ×ˢ Set.Ioo s T) :=
    isOpen_interior.prod isOpen_Ioo
  obtain ⟨ρ, hρ, hballV⟩ :=
    PParabolic.Analysis.Internal.Comparison.spaceTimeBall_small z (hV.mem_nhds hz)
  have hballK : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z ρ ⊆ C ×ˢ Set.Icc s T := by
    intro y hy
    have hyV := hballV hy
    exact ⟨interior_subset hyV.1, ⟨hyV.2.1.le, hyV.2.2.le⟩⟩
  have hballU : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z ρ ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b := hballK.trans hK
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => a)
  have hψbound : ∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, ψ y ≤ a := by
    intro y hy
    by_cases hyK : y ∈ C ×ˢ Set.Icc s T
    · simp [ψ, hyK]
    · simp [ψ, hyK, ha.le]
  have hconst := PParabolic.Supersolutions.Internal.Comparison.constant_mem_pointwiseMajorants p
    (PParabolic.Analysis.Comparison.continuationCylinder R b) hU ψ a ha.le hψbound
  have hrawLower (y : PParabolic.Space n × ℝ) (hyK : y ∈ C ×ˢ Set.Icc s T) :
      (a : EReal) ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p
        (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ y := by
    change (a : EReal) ≤ ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p
      (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ, v.val y
    apply le_iInf
    intro v
    have hv := v.property.2 y (hK hyK)
    simpa [ψ, hyK] using hv.2
  have hrawUpper (y : PParabolic.Space n × ℝ) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p
        (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ y ≤ (a : EReal) := by
    change ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p
      (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ, v.val y ≤ (a : EReal)
    exact iInf_le_of_le ⟨fun _ => (a : EReal), hconst⟩ le_rfl
  have hzK : z ∈ C ×ˢ Set.Icc s T :=
    hballK (PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z hρ)
  have hred : PParabolic.Supersolutions.Comparison.pointwiseReduction p
      (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ z = (a : EReal) :=
    le_antisymm (hrawUpper z) (hrawLower z hzK)
  have hbalLower : (a : EReal) ≤ PParabolic.balayage p R b ψ z := by
    change (a : EReal) ≤ PParabolic.Analysis.Comparison.lowerRegularization
      (PParabolic.Analysis.Comparison.continuationCylinder R b)
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p
        (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ) z
    apply le_iSup_of_le ⟨ρ, hρ, hballU⟩
    change (a : EReal) ≤ ⨅ y : PParabolic.Analysis.Internal.Comparison.spaceTimeBall z ρ,
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ y.val
    apply le_iInf
    intro y
    exact hrawLower y.val (hballK y.property)
  have hbalUpper : PParabolic.balayage p R b ψ z ≤ (a : EReal) := by
    change PParabolic.Analysis.Comparison.lowerRegularization
      (PParabolic.Analysis.Comparison.continuationCylinder R b)
      (PParabolic.Supersolutions.Comparison.pointwiseReduction p
        (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ) z ≤ (a : EReal)
    apply iSup_le
    intro r
    exact le_trans
      (iInf_le_of_le ⟨z, PParabolic.Analysis.Internal.Comparison.mem_spaceTimeBall_self z r.property.1⟩ le_rfl)
      (hrawUpper z)
  have _ := hn
  have _ := hbs
  have _ := hsT
  exact ⟨ρ, hρ, hballK,
    (fun v hv y hy => hrawLower y (hballK hy) |>.trans
      (iInf_le_of_le ⟨v, hv⟩ le_rfl)),
    hred, le_antisymm hbalUpper hbalLower⟩


private theorem box_contact_interior_reduction_on_neighborhood_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (R b s T a : ℝ) (hR : 0 < R)
    (hbs : b < s) (hsT : s < T) (ha : 0 < a) (C : Set (PParabolic.Space n))
    (hK : C ×ˢ Set.Icc s T ⊆ PParabolic.Analysis.Comparison.continuationCylinder R b)
    (z : PParabolic.Space n × ℝ) (hz : z ∈ interior C ×ˢ Set.Ioo s T) :
    ∃ ρ : ℝ, 0 < ρ ∧ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z ρ ⊆ C ×ˢ Set.Icc s T ∧
      ∀ y ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z ρ,
        PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b)
          ((C ×ˢ Set.Icc s T).indicator (fun _ => a)) y = (a : EReal) := by
  classical
  obtain ⟨ρ, hρ, hball, hmajor, _hred, _hbal⟩ :=
    box_contact_interior_helper hn p R b s T a hR hbs hsT ha C hK z hz
  let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => a)
  have hU : IsOpen (PParabolic.Analysis.Comparison.continuationCylinder (n := n) R b) :=
    (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hψbound : ∀ y ∈ PParabolic.Analysis.Comparison.continuationCylinder R b, ψ y ≤ a := by
    intro y hy
    by_cases hyK : y ∈ C ×ˢ Set.Icc s T
    · simp [ψ, hyK]
    · simp [ψ, hyK, ha.le]
  have hconst := PParabolic.Supersolutions.Internal.Comparison.constant_mem_pointwiseMajorants p
    (PParabolic.Analysis.Comparison.continuationCylinder R b) hU ψ a ha.le hψbound
  have hrawLower (y : PParabolic.Space n × ℝ) (hy : y ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall z ρ) :
      (a : EReal) ≤ PParabolic.Supersolutions.Comparison.pointwiseReduction p
        (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ y := by
    change (a : EReal) ≤ ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p
      (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ, v.val y
    apply le_iInf
    intro v
    exact hmajor v.val v.property y hy
  have hrawUpper (y : PParabolic.Space n × ℝ) :
      PParabolic.Supersolutions.Comparison.pointwiseReduction p (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ y ≤
        (a : EReal) := by
    change ⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p
      (PParabolic.Analysis.Comparison.continuationCylinder R b) ψ, v.val y ≤ (a : EReal)
    exact iInf_le_of_le ⟨fun _ => (a : EReal), hconst⟩ le_rfl
  refine ⟨ρ, hρ, hball, ?_⟩
  intro y hy
  exact le_antisymm (hrawUpper y) (hrawLower y hy)



private theorem boxContact_preTop_contact_from_E1_source {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp τ : ℝ) (hR : 0 < R) (hbs : b < s)
    (hsτ : s < τ) (hτT : τ < T) (hamp : 0 < amp)
    (dlo dhi clo chi : PParabolic.Space n)
    (hD1 : ∀ i, dlo i < dhi i)
    (hC : ∀ i, clo i ≤ chi i)
    (hCint : ∀ i, clo i < chi i)
    (hcompact : ∀ i, dlo i < clo i ∧ chi i < dhi i)
    (hD1Q : closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc s (T+1) ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b)
    (w : PParabolic.Space n × ℝ → ℝ)
    (hwcont : ContinuousOn w (closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))) ×ˢ Set.Icc s (T+1)))
    (hwWeak : PParabolic.IsWeakSolution p
      ((PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i))) ×ˢ
        Set.Ioo s (T+1)) w)
    (hWbottom : ∀ x ∈ closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))), w (x,s) = 0)
    (hWinner : ∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))),
      x ∈ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i)) →
      ∀ t ∈ Set.Icc s (T+1), w (x,t) = amp * max 0 (min 1 ((t-s)/(τ-s))))
    (hWouter : ∀ x ∈ frontier (PParabolic.Analysis.Comparison.spatialBox dlo dhi \ Set.pi Set.univ
      (fun i : Fin n => Set.Icc (clo i) (chi i))),
      x ∉ Set.pi Set.univ (fun i : Fin n => Set.Icc (clo i) (chi i)) →
      ∀ t ∈ Set.Icc s (T+1), w (x,t) = 0) :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i => Set.Icc (clo i) (chi i))
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
    ∀ z ∈ C ×ˢ Set.Ioo τ T, PParabolic.balayage p R b ψ z = (amp : EReal) := by
  classical
  intro C ψ
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.continuationCylinder R b
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall (n := n) R).prod isOpen_Ioi
  have hCsubsetD1 : C ⊆ PParabolic.Analysis.Comparison.spatialBox dlo dhi := by
    intro x hx
    change ∀ i, dlo i < x i ∧ x i < dhi i
    intro i
    have hxi := hx i (mem_univ i)
    exact ⟨lt_of_lt_of_le (hcompact i).1 hxi.1,
      lt_of_le_of_lt hxi.2 (hcompact i).2⟩
  have hKQ : C ×ˢ Set.Icc s T ⊆ Q := by
    intro z hz
    exact hD1Q ⟨subset_closure (hCsubsetD1 hz.1), ⟨hz.2.1, hz.2.2.trans (by linarith)⟩⟩
  have hψbound : ∀ z ∈ Q, ψ z ≤ amp := by
    intro z hz
    by_cases hzK : z ∈ C ×ˢ Set.Icc s T
    · simp [ψ, hzK]
    · simp [ψ, hzK, hamp.le]
  have hconst : (fun _ : PParabolic.Space n × ℝ => (amp : EReal)) ∈
      PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ :=
    PParabolic.Supersolutions.Internal.Comparison.constant_mem_pointwiseMajorants p Q hQopen ψ amp hamp.le hψbound
  have hredUpper (z : PParabolic.Space n × ℝ) : PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ z ≤ (amp : EReal) := by
    change (⨅ v : PParabolic.Supersolutions.Comparison.pointwiseMajorants p Q ψ, v.val z) ≤ (amp : EReal)
    exact iInf_le_of_le ⟨fun _ => (amp : EReal), hconst⟩ le_rfl
  have hEnvelope := PParabolic.Analysis.Internal.Comparison.lowerRegularization_is_lsc_envelope Q hQopen
    (PParabolic.Supersolutions.Comparison.pointwiseReduction p Q ψ)
  have hbalUpper (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      PParabolic.balayage p R b ψ z ≤ (amp : EReal) := by
    exact (hEnvelope.2.1 z hz).trans (hredUpper z)
  have hside := boxContact_side_contact_from_E1_source hn p hp R b s T amp τ
    hR hbs hsτ hτT hamp dlo dhi clo chi hD1 hC hCint hcompact hD1Q w hwcont hwWeak
    hWbottom hWinner hWouter
  intro z hz
  rcases hz with ⟨hxC, ht⟩
  by_cases hxint : (z.1 ∈ interior C)
  · have htime : z.2 ∈ Set.Ioo s T := ⟨lt_trans hsτ ht.1, ht.2⟩
    have hK : C ×ˢ Set.Icc s T ⊆ Q := hKQ
    obtain ⟨ρ, hρ, hball, hmajor, hraw, hbal⟩ :=
      box_contact_interior_helper hn p R b s T amp hR hbs (lt_trans hsτ hτT)
        hamp C hK z ⟨hxint, htime⟩
    exact hbal
  · have hlow := hside z.1 hxC hxint z.2 ht
    exact le_antisymm (hbalUpper z (hKQ ⟨hxC, ⟨le_trans hsτ.le ht.1.le,
      ht.2.le.trans (by linarith)⟩⟩)) hlow



private theorem boxContact_preTop_contact_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp : ℝ) (hR : 0 < R) (hbs : b < s) (_hsT : s < T)
    (hamp : 0 < amp)
    (dlo dhi clo chi : PParabolic.Space n)
    (hD1 : ∀ i, dlo i < dhi i)
    (hC : ∀ i, clo i ≤ chi i)
    (hCint : ∀ i, clo i < chi i)
    (hcompact : ∀ i, dlo i < clo i ∧ chi i < dhi i)
    (hD1Q : closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc s (T+1) ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b)
 :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i => Set.Icc (clo i) (chi i))
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
    ∀ z ∈ C ×ˢ Set.Ioo s T, PParabolic.balayage p R b ψ z = (amp : EReal) := by
  classical
  intro C ψ z hz
  rcases hz with ⟨hxC, ht⟩
  let τ : ℝ := (s+z.2)/2
  have hsτ : s < τ := by dsimp [τ]; linarith [ht.1]
  have hτz : τ < z.2 := by dsimp [τ]; linarith [ht.1]
  have hτT : τ < T := lt_trans hτz ht.2
  have htτ : z.2 ∈ Set.Ioo τ T := ⟨hτz, ht.2⟩
  obtain ⟨w, hwcont, hwWeak, hWbottom, hWinner, hWouter⟩ :=
    boxContact_annular_E1_source hn p hp dlo dhi clo chi hD1 hC hCint hcompact
      s T amp τ hsτ hτT
  have hpre := boxContact_preTop_contact_from_E1_source hn p hp R b s T amp τ
    hR hbs hsτ hτT hamp dlo dhi clo chi hD1 hC hCint hcompact hD1Q w hwcont hwWeak
    hWbottom hWinner hWouter
  exact hpre (z.1,z.2) ⟨hxC,htτ⟩


theorem _root_.PParabolic.Capacity.Internal.Necessity.box_contact_preTop_contact_from_source_data {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2*(n:ℝ)/((n:ℝ)+1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (R b s T amp : ℝ) (hR : 0 < R) (hbs : b < s) (hsT : s < T)
    (hamp : 0 < amp) (lo hi : PParabolic.Space n)
    (hCInterior : (interior (Set.pi Set.univ
      (fun i : Fin n => Set.Icc (lo i) (hi i)))).Nonempty)
    (hCball : Set.pi Set.univ (fun i : Fin n => Set.Icc (lo i) (hi i)) ⊆
      PParabolic.euclideanBall (n := n) R)
 :
    let C : Set (PParabolic.Space n) := Set.pi Set.univ (fun i => Set.Icc (lo i) (hi i))
    let ψ : PParabolic.Space n × ℝ → ℝ := (C ×ˢ Set.Icc s T).indicator (fun _ => amp)
    ∀ z ∈ C ×ˢ Set.Ioo s T, PParabolic.balayage p R b ψ z = (amp : EReal) := by
  classical
  have hCint : ∀ i, lo i < hi i := by
    rcases hCInterior with ⟨x, hxInterior⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp hxInterior)
    intro i
    let y : PParabolic.Space n := Function.update x i (x i - δ/2)
    have hcoord (j : Fin n) : |x j - y j| ≤ δ/2 := by
      by_cases hji : j = i
      · subst j
        have hyi : y i = x i - δ/2 := by simp [y]
        rw [hyi]
        have hpos : 0 ≤ δ/2 := by linarith
        rw [show x i - (x i - δ/2) = δ/2 by ring,
          abs_of_nonneg hpos]
      · have hyj : y j = x j := by simp [y, hji]
        rw [hyj]
        simpa using (show (0 : ℝ) ≤ δ/2 by linarith)
    have hnorm : ‖x-y‖ ≤ δ/2 := by
      apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ/2)).2
      intro j
      change ‖x j-y j‖ ≤ δ/2
      rw [Real.norm_eq_abs]
      exact hcoord j
    have hdist : dist x y < δ := by
      rw [dist_eq_norm]
      exact hnorm.trans_lt (by linarith)
    have hyC := hball (Metric.mem_ball.mpr (by simpa [dist_comm] using hdist))
    have hxC := interior_subset hxInterior
    have hxlo : lo i ≤ x i := (hxC i (mem_univ i)).1
    have hylo : lo i ≤ y i := (hyC i (mem_univ i)).1
    have hxhi : x i ≤ hi i := (hxC i (mem_univ i)).2
    have hyi : y i = x i - δ/2 := by simp [y]
    rw [hyi] at hylo
    linarith
  have hC : ∀ i, lo i ≤ hi i := fun i => (hCint i).le
  obtain ⟨dlo, dhi, hD1, hcompact, hD1ball⟩ :=
    Wiener.Necessity.boxContact_exists_outer_box_source R lo hi hCint hCball
  have hD1Q : closure (PParabolic.Analysis.Comparison.spatialBox dlo dhi) ×ˢ Set.Icc s (T+1) ⊆
      PParabolic.Analysis.Comparison.continuationCylinder R b := by
    intro z hz
    exact ⟨hD1ball hz.1, hbs.trans_le hz.2.1⟩
  exact Wiener.Necessity.boxContact_preTop_contact_source hn p hp R b s T amp hR hbs hsT
    hamp dlo dhi lo hi hD1 hC hCint hcompact hD1Q


end Wiener.Necessity
