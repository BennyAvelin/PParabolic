/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Supersolutions.Classes
public import PParabolic.Supersolutions.Majorants
public import PParabolic.Supersolutions.ConstantFutureExtension
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.Affine.AddConstant
public import PParabolic.Perron.Capacity.SuperparabolicPointwiseCanonical
public import PParabolic.Boundary.Barriers.Degenerate.Reception.Endpoints
public import PParabolic.Capacity.CompactReduction
namespace Wiener
end Wiener
namespace Wiener.Necessity
end Wiener.Necessity

public section
noncomputable section
namespace Wiener.Necessity
open Set Filter MeasureTheory Wiener
open scoped Topology ENNReal

private theorem weakSolutionOn_cylinder_add_const {n : ℕ} {p : PParabolic.Exponent}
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
        exact ⟨hVD hx, ⟨haα.trans_le ht.1, ht.2.trans_lt hβb⟩⟩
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

private theorem superparabolic_congr_on {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} {v w : PParabolic.Space n × ℝ → EReal}
    (hv : PParabolic.IsSuperparabolic p U v) (he : EqOn v w U) :
    PParabolic.IsSuperparabolic p U w := by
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
    exact ⟨hz, he hz ▸ hfin⟩
  · intro a b s t hab hst hcl h hcont hpara hbd z hz
    have hbdV : ∀ ζ ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
        (h ζ : EReal) ≤ v ζ := by
      intro ζ hζ
      have hζU := hcl (PParabolic.Supersolutions.Internal.Comparison.comparisonBoundary_subset_closure_box
        a b s t hst hζ)
      rw [he hζU]
      exact hbd ζ hζ
    rw [← he (hcl (subset_closure hz))]
    exact hv.2.2.2 a b s t hab hst hcl h hcont hpara hbdV z hz

private theorem monotone_sup_point_neighborhood {n : ℕ} {p : PParabolic.Exponent}
    {U : Set (PParabolic.Space n × ℝ)} (hU : IsOpen U)
    (u : ℕ → PParabolic.Space n × ℝ → EReal)
    (hsuper : ∀ j, PParabolic.IsSuperparabolic p U (u j))
    (h : PParabolic.Space n × ℝ → ℝ)
    {a b : PParabolic.Space n} {s t ε : ℝ}
    (_hε : 0 < ε)
    (hcont : ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)))
    (hPsub : PParabolic.Analysis.Comparison.comparisonBoundary a b s t ⊆
      closure (PParabolic.Analysis.Comparison.comparisonBox a b s t))
    (hPU : PParabolic.Analysis.Comparison.comparisonBoundary a b s t ⊆ U)
    (j : ℕ) (z : PParabolic.Space n × ℝ) (hzP : z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t)
    (hstrict : ((h z - ε : ℝ) : EReal) < u j z) :
    ∃ V : Set (PParabolic.Space n × ℝ), IsOpen V ∧ z ∈ V ∧
      ∀ y ∈ V ∩ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
        ((h y - ε : ℝ) : EReal) < u j y := by
  classical
  have hzU : z ∈ U := hPU hzP
  have hzK : z ∈ closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) := hPsub hzP
  obtain ⟨c, hreal, hcu⟩ := EReal.exists_between_coe_real hstrict
  have hlsWithin : ∀ᶠ y in 𝓝[U] z, (c : EReal) < u j y :=
    hsuper j |>.1 z hzU (c : EReal) hcu
  have hls : ∀ᶠ y in 𝓝 z, (c : EReal) < u j y := by
    simpa only [hU.nhdsWithin_eq hzU] using hlsWithin
  have hcontShift : ContinuousWithinAt (fun y => h y - ε)
      (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)) z :=
    (hcont z hzK).sub continuousWithinAt_const
  have hnear := hcontShift.eventually
    (eventually_lt_nhds (EReal.coe_lt_coe_iff.mp hreal))
  obtain ⟨V₀, hV₀, hV₀sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hV₀ hls)
  refine ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  intro y ⟨hyball, hyP⟩
  have hy0 : y ∈ V₀ := (hball hyball).1
  have hyc : (c : EReal) < u j y := (hball hyball).2
  have hylow : h y - ε < c := hV₀sub ⟨hy0, hPsub hyP⟩
  exact (EReal.coe_lt_coe_iff.mpr hylow).trans hyc

private theorem monotone_sup_sequence_le {n : ℕ}
    {U : Set (PParabolic.Space n × ℝ)} (u : ℕ → PParabolic.Space n × ℝ → EReal)
    (hmono : ∀ j z, z ∈ U → u j z ≤ u (j + 1) z) :
    ∀ i j z, z ∈ U → i ≤ j → u i z ≤ u j z := by
  intro i j z hz hij
  induction hij with
  | refl => exact le_rfl
  | @step j hij ih => exact ih.trans (hmono j z hz)

private theorem monotone_sup_box_epsilon_source {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : ℕ → PParabolic.Space n × ℝ → EReal)
    (hsuper : ∀ j, PParabolic.IsSuperparabolic p U (u j))
    (hmono : ∀ j z, z ∈ U → u j z ≤ u (j + 1) z)
    (a b : PParabolic.Space n) (s t : ℝ) (hab : ∀ i, a i < b i) (hst : s < t)
    (hQsub : closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ U)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hcont : ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)))
    (hpar : PParabolic.IsPParabolic p
      (PParabolic.Analysis.Comparison.comparisonBox a b s t) h)
    (hbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
      (h z : EReal) ≤ ⨆ j : ℕ, u j z)
    (ε : ℝ) (hε : 0 < ε) :
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox a b s t
    let P : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBoundary a b s t
    let G : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
      {z | z ∈ P ∧ ((h z - ε : ℝ) : EReal) < u j z}
    ∃ O : ℕ → Set (PParabolic.Space n × ℝ),
      IsCompact P ∧ P.Nonempty ∧
      (∀ j, IsOpen (O j)) ∧
      (∀ j, P ∩ O j = G j) ∧
      (∀ j, G j ⊆ G (j + 1)) ∧
      P ⊆ ⋃ j, G j ∧
      (∃ S : Finset ℕ, S.Nonempty ∧
        ∀ z : P, ∃ j ∈ S, (z : PParabolic.Space n × ℝ) ∈ O j) ∧
      (∃ j₀ : ℕ,
        (∀ z ∈ P, ((h z - ε : ℝ) : EReal) ≤ u j₀ z) ∧
        PParabolic.IsPParabolic p Q (fun z => h z - ε) ∧
        (∀ z ∈ Q, ((h z - ε : ℝ) : EReal) ≤ u j₀ z ∧
          u j₀ z ≤ (⨆ j : ℕ, u j z))) ∧
      (∀ z ∈ Q, ((h z - ε : ℝ) : EReal) ≤ ⨆ j : ℕ, u j z) := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox a b s t
  let P : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBoundary a b s t
  let G : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    {z | z ∈ P ∧ ((h z - ε : ℝ) : EReal) < u j z}
  let O : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    ⋃₀ {V : Set (PParabolic.Space n × ℝ) | IsOpen V ∧
      ∀ y ∈ V ∩ P, ((h y - ε : ℝ) : EReal) < u j y}
  have hPsub : P ⊆ closure Q := by
    intro z hz
    change z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t at hz
    rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
    rcases hz with hbot | hlat
    · rcases hbot with ⟨hx, ht⟩
      have hts : z.2 = s := Set.mem_singleton_iff.mp ht
      exact ⟨hx, by rw [hts]; exact ⟨le_rfl, hst.le⟩⟩
    · exact ⟨frontier_subset_closure hlat.1, hlat.2⟩
  have hPU : P ⊆ U := hPsub.trans hQsub
  have hPclosed : IsClosed P := by
    change IsClosed ((closure (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ {s}) ∪
      (frontier (PParabolic.Analysis.Comparison.spatialBox a b) ×ˢ Icc s t))
    exact (isClosed_closure.prod isClosed_singleton).union
      (isClosed_frontier.prod isClosed_Icc)
  have hPcompact : IsCompact P := by
    have hKcompact : IsCompact (closure Q) := by
      change IsCompact (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t))
      rw [PParabolic.Equation.Internal.Comparison.comparisonBox_closure a b hst]
      exact (PParabolic.Equation.Internal.Comparison.spatialBox_closure_isCompact a b).prod isCompact_Icc
    exact hKcompact.of_isClosed_subset hPclosed hPsub
  have hPnonempty : P.Nonempty := by
    let x : PParabolic.Space n := fun i => (a i + b i) / 2
    have hx : x ∈ PParabolic.Analysis.Comparison.spatialBox a b := by
      intro i
      dsimp [x]
      constructor <;> linarith [hab i]
    refine ⟨(x, s), Or.inl ⟨subset_closure hx, ?_⟩⟩
    simp
  have hGmono : ∀ j, G j ⊆ G (j + 1) := by
    intro j z hz
    refine ⟨hz.1, ?_⟩
    exact hz.2.trans_le (hmono j z (hPU hz.1))
  have hmonoAll := monotone_sup_sequence_le u hmono
  have hGcover : P ⊆ ⋃ j, G j := by
    intro z hz
    have hstrict : ((h z - ε : ℝ) : EReal) < (⨆ j : ℕ, u j z) := by
      calc
        ((h z - ε : ℝ) : EReal) < (h z : EReal) :=
          EReal.coe_lt_coe_iff.mpr (sub_lt_self (h z) hε)
        _ ≤ ⨆ j : ℕ, u j z := hbd z hz
    obtain ⟨j, hj⟩ := lt_iSup_iff.mp hstrict
    exact mem_iUnion.mpr ⟨j, ⟨hz, hj⟩⟩
  have hOopen (j : ℕ) : IsOpen (O j) := by
    apply isOpen_sUnion
    intro V hV
    exact hV.1
  have hGO (j : ℕ) : G j ⊆ O j := by
    intro z hz
    obtain ⟨V, hVopen, hzV, hVineq⟩ :=
      monotone_sup_point_neighborhood hU u hsuper h hε hcont hPsub hPU j z hz.1 hz.2
    exact mem_sUnion.mpr ⟨V, ⟨hVopen, hVineq⟩, hzV⟩
  have hOG (j : ℕ) : P ∩ O j ⊆ G j := by
    intro z hz
    rcases mem_sUnion.mp hz.2 with ⟨V, hV, hzV⟩
    exact ⟨hz.1, hV.2 z ⟨hzV, hz.1⟩⟩
  have hPcompact' : IsCompact P := hPcompact
  let : CompactSpace P := isCompact_iff_compactSpace.mp hPcompact'
  let V : ℕ → Set P := fun j => {z | (z : PParabolic.Space n × ℝ) ∈ O j}
  have hVopen (j : ℕ) : IsOpen (V j) := (hOopen j).preimage continuous_subtype_val
  have hVcover : (Set.univ : Set P) ⊆ ⋃ j, V j := by
    intro z _
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hGcover z.property)
    exact mem_iUnion.mpr ⟨j, hGO j hj⟩
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V hVopen hVcover
  have hSne : S.Nonempty := by
    by_contra hS0
    have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS0
    obtain ⟨z, hz⟩ := hPnonempty
    have hcoverz := hS (Set.mem_univ (⟨z, hz⟩ : P))
    simp [hSempty] at hcoverz
  let j₀ : ℕ := S.max' hSne
  have hboundary (z : PParabolic.Space n × ℝ) (hz : z ∈ P) :
      ((h z - ε : ℝ) : EReal) ≤ u j₀ z := by
    have hz' : (⟨z, hz⟩ : P) ∈ ⋃ j ∈ S, V j :=
      hS (Set.mem_univ (⟨z, hz⟩ : P))
    obtain ⟨j, hjS, hzj⟩ := Set.mem_iUnion₂.mp hz'
    have hGj : z ∈ G j := hOG j ⟨hz, hzj⟩
    have hjle : j ≤ j₀ := Finset.le_max' S j hjS
    exact (hGj.2).le.trans (hmonoAll j j₀ z (hPU hz) hjle)
  have hshiftCont : ContinuousOn (fun z => h z - ε) (closure Q) :=
    hcont.sub continuousOn_const
  have hdom : PParabolic.Analysis.Comparison.comparisonBox a b s t =
      PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox a b) s t := by
    ext z
    rcases z with ⟨x, τ⟩
    rfl
  have hshiftWeak : PParabolic.IsWeakSolution p
      (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox a b) s t)
      (fun z => h z - ε) := by
    have hweak : PParabolic.IsWeakSolution p
        (PParabolic.spaceTimeCylinder (PParabolic.Analysis.Comparison.spatialBox a b) s t) h := by
      rw [← hdom]
      exact hpar.2
    simpa [sub_eq_add_neg] using weakSolutionOn_cylinder_add_const hweak (-ε)
  have hshiftPar : PParabolic.IsPParabolic p Q (fun z => h z - ε) := by
    constructor
    · change ContinuousOn (fun z => h z - ε)
        (PParabolic.Analysis.Comparison.comparisonBox a b s t)
      exact hshiftCont.mono subset_closure
    · change PParabolic.IsWeakSolution p
        (PParabolic.Analysis.Comparison.comparisonBox a b s t) (fun z => h z - ε)
      rw [hdom]
      exact hshiftWeak
  have hinside (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      ((h z - ε : ℝ) : EReal) ≤ u j₀ z := by
    have hbdshift : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
        ((h y - ε : ℝ) : EReal) ≤ u j₀ y := by
      intro y hy
      exact (EReal.coe_le_coe_iff.mpr (by linarith)).trans (hboundary y hy)
    have hcmp := (hsuper j₀).2.2.2 a b s t hab hst hQsub
      (fun y => h y - ε) hshiftCont hshiftPar hbdshift z hz
    exact hcmp
  have hinsideSup (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      ((h z - ε : ℝ) : EReal) ≤ (⨆ j : ℕ, u j z) :=
    (hinside z hz).trans (le_iSup (fun j => u j z) j₀)
  refine ⟨O, hPcompact, hPnonempty, hOopen, ?_, hGmono, hGcover,
    ⟨S, hSne, ?_⟩, ⟨j₀, hboundary, hshiftPar, ?_⟩, hinsideSup⟩
  · intro j
    apply Set.Subset.antisymm
    · intro z hz
      exact hOG j hz
    · intro z hz
      exact ⟨hz.1, hGO j hz⟩
  · intro z
    have hz' := hS (Set.mem_univ z)
    obtain ⟨j, hjS, hzj⟩ := Set.mem_iUnion₂.mp hz'
    exact ⟨j, hjS, hzj⟩
  · intro z hz
    exact ⟨hinside z hz, (le_iSup (fun j => u j z) j₀)⟩

/-- Assuming `hsuper`, `hmono`, and `hbound`, the comparison-box argument gives
a relative open cover of the boundary, a finite subcover, and one index for the
shifted comparison and its limit. -/
private theorem monotone_sup_box_proof_step_source {n : ℕ} (_hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (_hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : ℕ → PParabolic.Space n × ℝ → EReal) (A : ℝ) (_hA : 0 ≤ A)
    (hsuper : ∀ j, PParabolic.IsSuperparabolic p U (u j))
    (hmono : ∀ j z, z ∈ U → u j z ≤ u (j + 1) z)
    (hbound : ∀ j z, z ∈ U → (0 : EReal) ≤ u j z ∧ u j z ≤ (A : EReal))
    (a b : PParabolic.Space n) (s t : ℝ) (hab : ∀ i, a i < b i) (hst : s < t)
    (hQsub : closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ U)
    (h : PParabolic.Space n × ℝ → ℝ)
    (hcont : ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)))
    (hpar : PParabolic.IsPParabolic p
      (PParabolic.Analysis.Comparison.comparisonBox a b s t) h)
    (hbd : ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t,
      (h z : EReal) ≤ ⨆ j : ℕ, u j z)
    (ε : ℝ) (hε : 0 < ε) :
    let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox a b s t
    let P : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBoundary a b s t
    let G : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
      {z | z ∈ P ∧ ((h z - ε : ℝ) : EReal) < u j z}
    ∃ O : ℕ → Set (PParabolic.Space n × ℝ),
      IsCompact P ∧ P.Nonempty ∧
      (∀ j, IsOpen (O j)) ∧
      (∀ j, P ∩ O j = G j) ∧
      (∀ j, G j ⊆ G (j + 1)) ∧
      P ⊆ ⋃ j, G j ∧
      (∃ S : Finset ℕ, S.Nonempty ∧
        ∀ z : P, ∃ j ∈ S, (z : PParabolic.Space n × ℝ) ∈ O j) ∧
      (∃ j₀ : ℕ,
        (∀ z ∈ P, ((h z - ε : ℝ) : EReal) ≤ u j₀ z) ∧
        PParabolic.IsPParabolic p Q (fun z => h z - ε) ∧
        (∀ z ∈ Q, ((h z - ε : ℝ) : EReal) ≤ u j₀ z ∧
          u j₀ z ≤ (⨆ j : ℕ, u j z))) ∧
      (∀ z ∈ Q, ((h z - ε : ℝ) : EReal) ≤ ⨆ j : ℕ, u j z) ∧
      (∀ z ∈ Q, (h z : EReal) ≤ ⨆ j : ℕ, u j z) := by
  classical
  let Q : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBox a b s t
  let P : Set (PParabolic.Space n × ℝ) := PParabolic.Analysis.Comparison.comparisonBoundary a b s t
  let G : ℕ → Set (PParabolic.Space n × ℝ) := fun j =>
    {z | z ∈ P ∧ ((h z - ε : ℝ) : EReal) < u j z}
  obtain ⟨O, hPcompact, hPnonempty, hOopen, hGopen, hGmono, hGcover,
      hfinite, hselected, hshiftle⟩ :=
    monotone_sup_box_epsilon_source p U hU u hsuper hmono a b s t hab hst
      hQsub h hcont hpar hbd ε hε
  have hfinal (z : PParabolic.Space n × ℝ) (hz : z ∈ Q) :
      (h z : EReal) ≤ (⨆ j : ℕ, u j z) := by
    have hzU : z ∈ U := hQsub (subset_closure hz)
    have hvLower : (0 : EReal) ≤ (⨆ j : ℕ, u j z) :=
      le_iSup_of_le 0 (hbound 0 z hzU).1
    have hvUpper : (⨆ j : ℕ, u j z) ≤ (A : EReal) :=
      iSup_le (fun j => (hbound j z hzU).2)
    have hvBot : (⨆ j : ℕ, u j z) ≠ ⊥ :=
      ne_of_gt ((EReal.bot_lt_coe 0).trans_le hvLower)
    have hvTop : (⨆ j : ℕ, u j z) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top A) hvUpper
    have hvCoe : (((⨆ j : ℕ, u j z).toReal : ℝ) : EReal) =
        ⨆ j : ℕ, u j z := EReal.coe_toReal hvTop hvBot
    by_contra hnot
    have hbad : (⨆ j : ℕ, u j z) < (h z : EReal) := lt_of_not_ge hnot
    have hrealbad : (⨆ j : ℕ, u j z).toReal < h z := by
      apply EReal.coe_lt_coe_iff.mp
      exact hvCoe.symm ▸ hbad
    let δ : ℝ := (h z - (⨆ j : ℕ, u j z).toReal) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    obtain ⟨_O', _hPcompact', _hPnonempty', _hOopen', _hGopen', _hGmono',
      _hGcover', _hfinite', _hselected', hδle⟩ :=
      monotone_sup_box_epsilon_source p U hU u hsuper hmono a b s t hab hst
        hQsub h hcont hpar hbd δ hδ
    have hcastle : ((h z - δ : ℝ) : EReal) ≤
        (⨆ j : ℕ, u j z) := hδle z hz
    have hrealLE : h z - δ ≤ (⨆ j : ℕ, u j z).toReal := by
      apply EReal.coe_le_coe_iff.mp
      exact hcastle.trans_eq hvCoe.symm
    dsimp [δ] at hrealLE
    linarith
  refine ⟨O, hPcompact, hPnonempty, hOopen, hGopen, hGmono, hGcover,
    hfinite, hselected, hshiftle, hfinal⟩

private theorem monotone_sup_is_superparabolic {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : ℕ → PParabolic.Space n × ℝ → EReal) (A : ℝ) (hA : 0 ≤ A)
    (hsuper : ∀ j, PParabolic.IsSuperparabolic p U (u j))
    (hmono : ∀ j z, z ∈ U → u j z ≤ u (j + 1) z)
    (hbound : ∀ j z, z ∈ U → (0 : EReal) ≤ u j z ∧ u j z ≤ (A : EReal)) :
    PParabolic.IsSuperparabolic p U (fun z => ⨆ j : ℕ, u j z) := by
  classical
  let v : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, u j z
  have hmonoAll (i j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) (hij : i ≤ j) :
      u i z ≤ u j z := by
    induction hij with
    | refl => exact le_rfl
    | @step j hij ih => exact ih.trans (hmono j z hz)
  have hvLower (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : (0 : EReal) ≤ v z := by
    exact le_iSup_of_le 0 (hbound 0 z hz).1
  have hvUpper (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : v z ≤ (A : EReal) := by
    change (⨆ j : ℕ, u j z) ≤ (A : EReal)
    exact iSup_le (fun j => (hbound j z hz).2)
  have hvLsc : LowerSemicontinuousOn v U := by
    intro z hz a0 ha0
    obtain ⟨j, hja0⟩ := lt_iSup_iff.mp ha0
    have hlj : ∀ᶠ y in 𝓝[U] z, a0 < u j y := hsuper j |>.1 z hz a0 hja0
    exact hlj.mono (fun y hy => hy.trans_le (le_iSup (fun k => u k y) j))
  refine ⟨hvLsc, ?_, ?_, ?_⟩
  · intro z hz
    exact ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hvLower z hz))
  · intro z hz
    exact subset_closure ⟨hz, ne_top_of_le_ne_top (EReal.coe_ne_top A) (hvUpper z hz)⟩
  · intro a b s t hab hst hQsub h hcont hpar hbd z hz
    have hstep := monotone_sup_box_proof_step_source hn p hp U hU u A hA
      hsuper hmono hbound a b s t hab hst hQsub h hcont hpar hbd
      (1 : ℝ) zero_lt_one
    rcases hstep with ⟨_O, _hcompact, _hnonempty, _hopen, _hrelative,
      _hmonotone, _hcover, _hfinite, _hselected, _hshift, hfinal⟩
    exact hfinal z hz

/-- Assuming `hsuper`, `hmono`, and `hbound`, the increasing pointwise
supremum equals its past canonical value at each point of `U`. -/
private theorem monotone_sup_necCanonical_use_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : ℕ → PParabolic.Space n × ℝ → EReal) (A : ℝ) (hA : 0 ≤ A)
    (hsuper : ∀ j, PParabolic.IsSuperparabolic p U (u j))
    (hmono : ∀ j z, z ∈ U → u j z ≤ u (j + 1) z)
    (hbound : ∀ j z, z ∈ U → (0 : EReal) ≤ u j z ∧ u j z ≤ (A : EReal)) :
    ∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ U),
      (⨆ j : ℕ, u j z) =
        PParabolic.pastEssLiminf U
          (fun y => (⨆ j : ℕ, u j y).toReal) ⟨z, hz⟩ := by
  classical
  let v : PParabolic.Space n × ℝ → EReal := fun z => ⨆ j : ℕ, u j z
  let vReal : PParabolic.Space n × ℝ → ℝ := fun z => (v z).toReal
  have hvSuper : PParabolic.IsSuperparabolic p U v :=
    monotone_sup_is_superparabolic hn p hp U hU u A hA hsuper hmono hbound
  have hvLower (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : (0 : EReal) ≤ v z :=
    le_iSup_of_le 0 (hbound 0 z hz).1
  have hvUpper (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : v z ≤ (A : EReal) :=
    iSup_le (fun j => (hbound j z hz).2)
  have hvBot (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : v z ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe 0).trans_le (hvLower z hz))
  have hvTop (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : v z ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top A) (hvUpper z hz)
  have hvCoe (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : (vReal z : EReal) = v z :=
    EReal.coe_toReal (hvTop z hz) (hvBot z hz)
  have hvRealSuper : PParabolic.IsSuperparabolic p U
      (fun z => (vReal z : EReal)) := by
    apply superparabolic_congr_on hvSuper
    intro z hz
    exact (hvCoe z hz).symm
  have hloc : ∀ z ∈ U, ∃ S : Set (PParabolic.Space n × ℝ), S ∈ 𝓝 z ∧
      ∃ M : ℝ, ∀ y ∈ S ∩ U, |vReal y| ≤ M := by
    intro z hz
    refine ⟨univ, univ_mem, A, ?_⟩
    intro y hy
    have hrealLower : 0 ≤ vReal y := by
      apply EReal.coe_le_coe_iff.mp
      exact (hvLower y hy.2).trans_eq (hvCoe y hy.2).symm
    have hrealUpper : vReal y ≤ A := by
      apply EReal.coe_le_coe_iff.mp
      exact (hvCoe y hy.2).le.trans (hvUpper y hy.2)
    exact abs_le.mpr ⟨(neg_nonpos.mpr hA).trans hrealLower, hrealUpper⟩
  have hcanonical :=
    PParabolic.Perron.Internal.Legacy.Capacity.bounded_superparabolic_pointwise_canonical_source
      hn p hp U hU vReal hvRealSuper hloc
  intro z hz
  have hpast := (hcanonical z hz).1
  simpa [v, vReal] using (hvCoe z hz).symm.trans hpast

/-- Assuming `hsuper`, `hmono`, and `hbound`, the pointwise supremum is
superparabolic and equals its past canonical value at each point of `U`. -/
theorem _root_.PParabolic.Boundary.Internal.Necessity.bounded_pointwise_increasing_supremum_source {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent)
    (hp : (2 * (n : ℝ) / ((n : ℝ) + 1) < p.val ∧ p.val < 2) ∨ 2 < p.val)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : ℕ → PParabolic.Space n × ℝ → EReal) (A : ℝ) (hA : 0 ≤ A)
    (hsuper : ∀ j, PParabolic.IsSuperparabolic p U (u j))
    (hmono : ∀ j z, z ∈ U → u j z ≤ u (j + 1) z)
    (hbound : ∀ j z, z ∈ U → (0 : EReal) ≤ u j z ∧ u j z ≤ (A : EReal)) :
    PParabolic.IsSuperparabolic p U (fun z => ⨆ j : ℕ, u j z) ∧
      ∀ (z : PParabolic.Space n × ℝ) (hz : z ∈ U),
        (⨆ j : ℕ, u j z) =
          PParabolic.pastEssLiminf U
            (fun y => (⨆ j : ℕ, u j y).toReal) ⟨z, hz⟩ := by
  refine ⟨Wiener.Necessity.monotone_sup_is_superparabolic hn p hp U hU u A hA hsuper hmono hbound, ?_⟩
  exact Wiener.Necessity.monotone_sup_necCanonical_use_source hn p hp U hU u A hA hsuper hmono hbound

end Wiener.Necessity
