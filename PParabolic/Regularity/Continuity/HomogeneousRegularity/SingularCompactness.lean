/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.SingularIteration
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.LocallyUniformLimit
public import PParabolic.Regularity.Singular.Lower.Exponent
public import PParabolic.Regularity.Singular.Lower.FinalConsumer
public import PParabolic.Regularity.Singular.Mass.Consumer
public import PParabolic.Regularity.LocalEnergy.Weak.Continuous.CompactCylinder
public import PParabolic.FunctionSpaces.TimeDependent.StandardAnalysis
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.SingularRepresentative
public import PParabolic.Regularity.Continuity.HomogeneousRegularity.SingularCommonModulus
public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
open Wiener Wiener.Evolution Wiener.LocalEnergy Wiener.LocalEnergy.Singular
namespace Wiener.LocalEnergy.Singular

private abbrev singularRepresentativeForCompactness {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val)
    (hpHigh : p.val < 2) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U u G) (M : ℝ)
    (hM : ∀ᵐ z ∂volume.restrict U, |u z| ≤ M) :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.exists_singular_continuous_homogeneous_representative
    hn p hpLow hpHigh U hU u G hu M hM

private abbrev singularCommonModulusForCompactness {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val)
    (hpHigh : p.val < 2) (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (M : ℝ) (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKU : K ⊆ U) :=
  PParabolic.Regularity.Internal.LocalEnergy.Singular.singular_common_local_modulus
    hn p hpLow hpHigh U hU M K hK hKU

private theorem singular_compact_exhaustion {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) :
    ∃ K : ℕ → Set (PParabolic.Space n × ℝ),
      (∀ m, IsCompact (K m)) ∧ (∀ m, K m ⊆ U) ∧
      (∀ E, IsCompact E → E ⊆ U → ∃ m, E ⊆ K m) := by
  let d : PParabolic.Space n × ℝ → ℝ := fun z => if U = univ then 1 else Metric.infDist z Uᶜ
  let K : ℕ → Set (PParabolic.Space n × ℝ) := fun m =>
    Metric.closedBall 0 ((m:ℝ)+1) ∩ {z | 1/((m:ℝ)+1) ≤ d z}
  have hd : Continuous d := by
    dsimp [d]
    split_ifs with h
    · exact continuous_const
    · exact Metric.continuous_infDist_pt _
  refine ⟨K, ?_, ?_, ?_⟩
  · intro m
    have hc : IsClosed (K m) := by
      dsimp [K]
      exact IsClosed.inter Metric.isClosed_closedBall (isClosed_le continuous_const hd)
    exact (isCompact_closedBall (0 : PParabolic.Space n × ℝ) ((m:ℝ)+1)).of_isClosed_subset
      hc inter_subset_left
  · intro m z hz
    by_cases htop : U = univ
    · simp [htop]
    · by_contra hzU
      have hzC : z ∈ Uᶜ := by simpa only [mem_compl_iff] using hzU
      have hzero : Metric.infDist z Uᶜ = 0 := Metric.infDist_zero_of_mem hzC
      have hpos : 0 < 1/((m:ℝ)+1) := by positivity
      have hzmargin : 1/((m:ℝ)+1) ≤ 0 := by simpa [d, htop, hzero] using hz.2
      exact (not_le_of_gt hpos) hzmargin
  · intro E hE hEU
    obtain ⟨R,hER⟩ := (Metric.isBounded_iff_subset_closedBall (0 : PParabolic.Space n × ℝ)).mp hE.isBounded
    let B := max R 0
    have hmargin : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ E, ρ ≤ d z := by
      by_cases htop : U = univ
      · refine ⟨1, by norm_num, ?_⟩
        intro z hz
        simp [d, htop]
      · have hcomplement : Uᶜ.Nonempty := by
          by_contra hne
          apply htop
          ext z
          by_cases hz : z ∈ U
          · simp [hz]
          · exact False.elim (hne ⟨z, by simpa only [mem_compl_iff] using hz⟩)
        obtain ⟨ρ,hρ,hbuffer⟩ := hE.exists_cthickening_subset_open hU hEU
        refine ⟨ρ,hρ,?_⟩
        intro z hz
        dsimp [d]
        rw [if_neg htop]
        apply (Metric.le_infDist hcomplement).2
        intro y hy
        by_contra hdist
        have hdist' : dist z y < ρ := lt_of_not_ge hdist
        have hyThick : y ∈ Metric.cthickening ρ E := by
          apply Metric.mem_cthickening_of_dist_le y z ρ E hz
          simpa only [dist_comm] using hdist'.le
        exact hy (hbuffer hyThick)
    obtain ⟨ρ,hρ,hmargin⟩ := hmargin
    obtain ⟨m,hm⟩ := exists_nat_gt (max B (1/ρ))
    have hmB : B < (m:ℝ) := lt_of_le_of_lt (le_max_left _ _) hm
    have hmρ : 1/((m:ℝ)+1) < ρ := by
      apply (div_lt_iff₀ (by positivity : 0 < (m:ℝ)+1)).2
      have hmInv : 1/ρ < (m:ℝ) := lt_of_le_of_lt (le_max_right _ _) hm
      rw [div_lt_iff₀ hρ] at hmInv
      nlinarith
    refine ⟨m, ?_⟩
    intro z hz
    have hzR : dist z 0 ≤ R := Metric.mem_closedBall.mp (hER hz)
    have hRB : R ≤ (m:ℝ)+1 := by
      have hRleB : R ≤ B := le_max_left _ _
      linarith [hmB,hRleB]
    have hzball : z ∈ Metric.closedBall 0 ((m:ℝ)+1) := by
      apply Metric.mem_closedBall.mpr
      exact hzR.trans hRB
    have hzmargin : 1/((m:ℝ)+1) ≤ d z := by
      by_cases htop : U = univ
      ·
        have hmLarge : (1:ℝ) ≤ (m:ℝ)+1 := by
          exact_mod_cast (show (1:ℕ) ≤ m+1 by omega)
        simpa [d, htop] using
          (div_le_one (by positivity : 0 < (m:ℝ)+1)).2 hmLarge
      · have hmρ' : 1/((m:ℝ)+1) ≤ ρ := hmρ.le
        simpa [d, htop] using hmρ'.trans (hmargin z hz)
    exact ⟨hzball,hzmargin⟩

private theorem singular_equicontinuous_on_compact {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ)) (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hmod : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ j, ∀ z ∈ K, ∀ w ∈ K, dist z w < δ → |v j z-v j w| < ε) :
    Equicontinuous (fun j (z : K) => v j z.1) := by
  intro x
  unfold EquicontinuousAt
  intro W hW
  obtain ⟨ε,hε,hWs⟩ := Metric.uniformity_basis_dist.mem_iff.mp hW
  obtain ⟨δ,hδ,hδmod⟩ := hmod ε hε
  apply (Metric.eventually_nhds_iff_ball).2
  refine ⟨δ,hδ,?_⟩
  intro y hy j
  apply hWs
  have hdist : dist (x.1 : PParabolic.Space n × ℝ) (y.1 : PParabolic.Space n × ℝ) < δ := by
    have hy' : dist y x < δ := Metric.mem_ball.mp hy
    change dist (y.1 : PParabolic.Space n × ℝ) (x.1 : PParabolic.Space n × ℝ) < δ at hy'
    simpa only [dist_comm] using hy'
  have hvdist := hδmod j x.1 x.2 y.1 y.2 hdist
  change dist (v j x.1) (v j y.1) < ε
  simpa only [Real.dist_eq] using hvdist

private structure SingularCompactStage {n : ℕ} (K : ℕ → Set (PParabolic.Space n × ℝ))
    (v : ℕ → PParabolic.Space n × ℝ → ℝ) (m : ℕ) where
  indices : ℕ → ℕ
  limit : K m → ℝ
  strict : StrictMono indices
  continuous : Continuous limit
  converges : TendstoUniformly (fun j z => v (indices j) z.1) limit atTop

private theorem singular_compact_stage_select {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (K : ℕ → Set (PParabolic.Space n × ℝ))
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcompact : ∀ m, IsCompact (K m)) (hsubset : ∀ m, K m ⊆ U)
    (hcont : ∀ j, ContinuousOn (v j) U)
    (hbound : ∃ C : ℝ, ∀ j z, z ∈ U → |v j z| ≤ C)
    (hequi : ∀ m, Equicontinuous (fun j (z : K m) => v j z.1))
    (m : ℕ) (s : ℕ → ℕ) :
    ∃ (t : ℕ → ℕ) (g : K m → ℝ), StrictMono t ∧ Continuous g ∧
      TendstoUniformly (fun j (z : K m) => v (s (t j)) z.1) g atTop := by
  have hKspace : CompactSpace (K m) := isCompact_iff_compactSpace.mp (hcompact m)
  let F : ℕ → K m → ℝ := fun j z => v (s j) z.1
  have hFcont : ∀ j, Continuous (F j) := by
    intro j
    apply continuousOn_univ.mp
    exact (hcont (s j)).comp continuous_subtype_val.continuousOn
      (fun z hz => hsubset m z.2)
  have hFequi : Equicontinuous F := by
    intro x
    unfold EquicontinuousAt
    intro W hW
    have h := hequi m x W hW
    filter_upwards [h] with y hy
    intro j
    exact hy (s j)
  obtain ⟨C,hC⟩ := hbound
  have hFbound : ∃ C : ℝ, ∀ j z, |F j z|≤C := by
    refine ⟨C,?_⟩
    intro j z
    exact hC (s j) z.1 (hsubset m z.2)
  obtain ⟨g,t,hg,ht,hlim⟩ :=
    @PParabolic.FunctionSpaces.Internal.exists_uniformly_convergent_subsequence (K m)
      (inferInstance : MetricSpace (K m)) hKspace F hFcont hFequi hFbound
  exact ⟨t,g,ht,hg,by simpa [F] using hlim⟩

private structure SingularCompactStageExtension {n : ℕ}
    (K : ℕ → Set (PParabolic.Space n × ℝ)) (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (m : ℕ) (prev : SingularCompactStage K v m) where
  selector : ℕ → ℕ
  next : SingularCompactStage K v (m+1)
  selectorStrict : StrictMono selector
  indicesEq : next.indices = prev.indices ∘ selector

private theorem singular_compact_stage_extend {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (K : ℕ → Set (PParabolic.Space n × ℝ))
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcompact : ∀ m, IsCompact (K m)) (hsubset : ∀ m, K m ⊆ U)
    (hcont : ∀ j, ContinuousOn (v j) U)
    (hbound : ∃ C : ℝ, ∀ j z, z ∈ U → |v j z| ≤ C)
    (hequi : ∀ m, Equicontinuous (fun j (z : K m) => v j z.1))
    (m : ℕ) (prev : SingularCompactStage K v m) :
    Nonempty (SingularCompactStageExtension K v m prev) := by
  obtain ⟨t,g,ht,hg,hlim⟩ :=
    singular_compact_stage_select U K v hcompact hsubset hcont hbound hequi
      (m+1) prev.indices
  refine ⟨⟨t,⟨prev.indices ∘ t,g,prev.strict.comp ht,hg,?_⟩,ht,rfl⟩⟩
  simpa only [Function.comp_apply] using hlim

private noncomputable def singular_compact_stage_extension {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (K : ℕ → Set (PParabolic.Space n × ℝ))
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcompact : ∀ m, IsCompact (K m)) (hsubset : ∀ m, K m ⊆ U)
    (hcont : ∀ j, ContinuousOn (v j) U)
    (hbound : ∃ C : ℝ, ∀ j z, z ∈ U → |v j z| ≤ C)
    (hequi : ∀ m, Equicontinuous (fun j (z : K m) => v j z.1))
    (m : ℕ) (prev : SingularCompactStage K v m) :
    SingularCompactStageExtension K v m prev :=
  Classical.choice (singular_compact_stage_extend U K v hcompact hsubset hcont hbound hequi m prev)

private structure SingularCompactChainState {n : ℕ}
    (K : ℕ → Set (PParabolic.Space n × ℝ)) (v : ℕ → PParabolic.Space n × ℝ → ℝ) (m : ℕ) where
  stage : SingularCompactStage K v m
  selector : ℕ → ℕ
  selectorStrict : StrictMono selector

private noncomputable def singular_compact_chain {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (K : ℕ → Set (PParabolic.Space n × ℝ))
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcompact : ∀ m, IsCompact (K m)) (hsubset : ∀ m, K m ⊆ U)
    (hcont : ∀ j, ContinuousOn (v j) U)
    (hbound : ∃ C : ℝ, ∀ j z, z ∈ U → |v j z| ≤ C)
    (hequi : ∀ m, Equicontinuous (fun j (z : K m) => v j z.1))
    (base : SingularCompactStage K v 0) :
    (m : ℕ) → SingularCompactChainState K v m :=
  Nat.rec ⟨base,id,strictMono_id⟩ (fun m prev =>
    let e := singular_compact_stage_extension U K v hcompact hsubset hcont hbound hequi
      m prev.stage
    ⟨e.next,e.selector,e.selectorStrict⟩)

private theorem singular_compact_chain_step {n : ℕ}
    (U : Set (PParabolic.Space n × ℝ)) (K : ℕ → Set (PParabolic.Space n × ℝ))
    (v : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hcompact : ∀ m, IsCompact (K m)) (hsubset : ∀ m, K m ⊆ U)
    (hcont : ∀ j, ContinuousOn (v j) U)
    (hbound : ∃ C : ℝ, ∀ j z, z ∈ U → |v j z| ≤ C)
    (hequi : ∀ m, Equicontinuous (fun j (z : K m) => v j z.1))
    (base : SingularCompactStage K v 0)
    (m : ℕ) :
    (singular_compact_chain U K v hcompact hsubset hcont hbound hequi base (m+1)).stage.indices =
      (singular_compact_chain U K v hcompact hsubset hcont hbound hequi base m).stage.indices ∘
        (singular_compact_chain U K v hcompact hsubset hcont hbound hequi base (m+1)).selector := by
  change (singular_compact_stage_extension U K v hcompact hsubset hcont hbound hequi m
      (singular_compact_chain U K v hcompact hsubset hcont hbound hequi base m).stage).next.indices =
    (singular_compact_chain U K v hcompact hsubset hcont hbound hequi base m).stage.indices ∘
      (singular_compact_stage_extension U K v hcompact hsubset hcont hbound hequi m
        (singular_compact_chain U K v hcompact hsubset hcont hbound hequi base m).stage).selector
  exact (singular_compact_stage_extension U K v hcompact hsubset hcont hbound hequi m
    (singular_compact_chain U K v hcompact hsubset hcont hbound hequi base m).stage).indicesEq

private theorem singular_homogeneous_local_uniform_precompactness
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hpLow : 2*(n:ℝ)/((n:ℝ)+1) < p.val) (hpHigh : p.val < 2)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U)
    (u : ℕ → PParabolic.Space n × ℝ → ℝ) (G : ℕ → PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hu : ∀ j, PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U (u j) (G j))
    (M : ℝ) (hM : ∀ j, ∀ᵐ z ∂volume.restrict U, |u j z| ≤ M) :
    ∃ (v : ℕ → PParabolic.Space n × ℝ → ℝ) (f : ℕ → ℕ)
      (V : PParabolic.Space n × ℝ → ℝ) (H : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
      (∀ j, ContinuousOn (v j) U ∧ v j =ᵐ[volume.restrict U] u j) ∧
      StrictMono f ∧ ContinuousOn V U ∧ PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U V H ∧
      ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ U →
        TendstoUniformlyOn (fun j => v (f j)) V atTop K := by
  classical
  have hraw (j : ℕ) : ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V U ∧ V =ᵐ[volume.restrict U] u j ∧
      PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U V (G j) ∧
      (∀ z ∈ U, |V z| ≤ M) ∧
      ∀ W : PParabolic.Space n × ℝ → ℝ, ContinuousOn W U →
        W =ᵐ[volume.restrict U] u j → ∀ z ∈ U, W z = V z :=
    singularRepresentativeForCompactness hn p hpLow hpHigh U hU (u j) (G j)
      (hu j) M (hM j)
  choose v hv using hraw
  have hVcont (j : ℕ) : ContinuousOn (v j) U := (hv j).1
  have hVAe (j : ℕ) : v j =ᵐ[volume.restrict U] u j := (hv j).2.1
  have hVraw (j : ℕ) : PParabolic.Regularity.LocalEnergy.Weak.Raw.IsHomogeneousOn p U (v j) (G j) :=
    (hv j).2.2.1
  have hVbound (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : |v j z| ≤ M :=
    (hv j).2.2.2.1 z hz
  obtain ⟨K,hKcompact,hKU,hKcofinal⟩ := singular_compact_exhaustion U hU
  have hfamilyModulus (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E)
      (hEU : E ⊆ U) (ε : ℝ) (hε : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ j, ∀ z ∈ E, ∀ w ∈ E,
        dist z w < δ → |v j z-v j w| < ε := by
    obtain ⟨δ,hδ,hfamily⟩ :=
      singularCommonModulusForCompactness hn p hpLow hpHigh U hU M E hE hEU ε hε
    refine ⟨δ,hδ,?_⟩
    intro j z hz w hw hdist
    obtain ⟨W,hWcont,hWAe,hWmod⟩ := hfamily (u j) (G j) (hu j) (hM j)
    have hWv (x : PParabolic.Space n × ℝ) (hx : x ∈ U) : W x = v j x :=
      (hv j).2.2.2.2 W hWcont hWAe x hx
    have hvalue := hWmod z hz w hw hdist
    rw [hWv z (hEU hz),hWv w (hEU hw)] at hvalue
    exact hvalue
  have hbounded : ∃ C : ℝ, ∀ j z, z ∈ U → |v j z| ≤ C := by
    refine ⟨max M 0,?_⟩
    intro j z hz
    exact (hVbound j z hz).trans (le_max_left _ _)
  have hequi (m : ℕ) : Equicontinuous (fun j (z : K m) => v j z.1) :=
    singular_equicontinuous_on_compact (K m) v
      (hfamilyModulus (K m) (hKcompact m) (hKU m))
  obtain ⟨t0,g0,ht0,hg0,hlim0⟩ :=
    singular_compact_stage_select U K v hKcompact hKU hVcont hbounded hequi 0 id
  change TendstoUniformly (fun j z => v (t0 j) z.1) g0 atTop at hlim0
  let base : SingularCompactStage K v 0 :=
    ⟨t0,g0,ht0,hg0,hlim0⟩
  let chain := singular_compact_chain U K v hKcompact hKU hVcont hbounded hequi base
  have hchainStep (m : ℕ) :
      (chain (m+1)).stage.indices = (chain m).stage.indices ∘ (chain (m+1)).selector :=
    singular_compact_chain_step U K v hKcompact hKU hVcont hbounded hequi base m
  let f : ℕ → ℕ := fun j => (chain j).stage.indices j
  have hNestedDist : ∀ m d : ℕ, ∃ t : ℕ → ℕ, StrictMono t ∧
      (chain (m+d)).stage.indices = (chain m).stage.indices ∘ t := by
    intro m d
    induction d with
    | zero =>
        refine ⟨id,strictMono_id,?_⟩
        simp
    | succ d ih =>
        obtain ⟨t,ht,heq⟩ := ih
        refine ⟨t ∘ (chain (m+d+1)).selector,
          ht.comp (chain (m+d+1)).selectorStrict,?_⟩
        calc
          (chain (m+(d+1))).stage.indices = (chain (m+d+1)).stage.indices := by
            congr 1
          _ = (chain (m+d)).stage.indices ∘ (chain (m+d+1)).selector := hchainStep (m+d)
          _ = ((chain m).stage.indices ∘ t) ∘ (chain (m+d+1)).selector :=
            congrArg (fun s : ℕ → ℕ => s ∘ (chain (m+d+1)).selector) heq
          _ = (chain m).stage.indices ∘
              (t ∘ (chain (m+d+1)).selector) := Function.comp_assoc _ _ _
  have hNested (m k : ℕ) (hmk : m ≤ k) :
      ∃ t : ℕ → ℕ, StrictMono t ∧
        (chain k).stage.indices = (chain m).stage.indices ∘ t := by
    obtain ⟨t,ht,heq⟩ := hNestedDist m (k-m)
    refine ⟨t,ht,?_⟩
    have hadd : m+(k-m)=k := by omega
    rw [hadd] at heq
    exact heq
  have hf : StrictMono f := by
    intro a b hab
    obtain ⟨t,ht,heq⟩ := hNested a b (Nat.le_of_lt hab)
    have habt : a < t b := lt_of_lt_of_le hab ((StrictMono.id_le ht) b)
    dsimp [f]
    rw [heq]
    exact (chain a).stage.strict habt
  have hdiagUniform (m : ℕ) :
      TendstoUniformly (fun j (z : K m) => v (f j) z.1) (chain m).stage.limit atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformly_iff.mp (chain m).stage.converges) ε hε)
    apply Filter.eventually_atTop.2
    refine ⟨max m N,?_⟩
    intro j hj z
    have hmj : m≤j := le_trans (le_max_left _ _) hj
    have hNj : N≤j := le_trans (le_max_right _ _) hj
    obtain ⟨t,ht,heq⟩ := hNested m j hmj
    have hNt : N≤t j := le_trans hNj ((StrictMono.id_le ht) j)
    have hindex : f j=(chain m).stage.indices (t j) := by
      dsimp [f]
      rw [heq]
      rfl
    rw [hindex]
    exact hN (t j) hNt z
  have hlimitExists (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      ∃ a : ℝ, Tendsto (fun j => v (f j) z) atTop (𝓝 a) := by
    obtain ⟨m,hzm⟩ := hKcofinal {z} isCompact_singleton
      (Set.singleton_subset_iff.mpr hz)
    let x : K m := ⟨z,hzm (Set.mem_singleton z)⟩
    exact ⟨(chain m).stage.limit x,(hdiagUniform m).tendsto_at x⟩
  let V : PParabolic.Space n × ℝ → ℝ := fun z =>
    if hz : z ∈ U then Classical.choose (hlimitExists z hz) else 0
  have hVtend (z : PParabolic.Space n × ℝ) (hz : z ∈ U) :
      Tendsto (fun j => v (f j) z) atTop (𝓝 (V z)) := by
    dsimp [V]
    rw [dif_pos hz]
    exact Classical.choose_spec (hlimitExists z hz)
  have hVeq (m : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ K m) :
      V z = (chain m).stage.limit ⟨z,hz⟩ := by
    exact tendsto_nhds_unique (hVtend z (hKU m hz))
      ((hdiagUniform m).tendsto_at ⟨z,hz⟩)
  have huniformCompact (m : ℕ) :
      TendstoUniformlyOn (fun j => v (f j)) V atTop (K m) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformly_iff.mp (hdiagUniform m)) (ε/2) (by linarith))
    refine Filter.eventually_atTop.2 ⟨N,?_⟩
    intro j hj z hz
    rw [hVeq m z hz]
    have hdist := hN j hj ⟨z,hz⟩
    exact lt_of_lt_of_le hdist (by linarith)
  have huniformOn (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hEU : E ⊆ U) :
      TendstoUniformlyOn (fun j => v (f j)) V atTop E := by
    obtain ⟨m,hEm⟩ := hKcofinal E hE hEU
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Filter.eventually_atTop.1
      ((Metric.tendstoUniformlyOn_iff.mp (huniformCompact m)) ε hε)
    refine Filter.eventually_atTop.2 ⟨N,?_⟩
    intro j hj z hz
    exact hN j hj z (hEm hz)
  have hVcontinuousAt (z : PParabolic.Space n × ℝ) (hz : z ∈ U) : ContinuousAt V z := by
    obtain ⟨R,hR,hball⟩ := Metric.isOpen_iff.mp hU z hz
    let r := R/2
    have hr : 0<r := by dsimp [r]; linarith
    let E := Metric.closedBall z r
    have hEcompact : IsCompact E := by dsimp [E]; exact isCompact_closedBall z r
    have hEU : E ⊆ U := by
      intro w hw
      apply hball
      rw [Metric.mem_ball]
      have hdist : dist w z ≤ r := Metric.mem_closedBall.mp hw
      exact lt_of_le_of_lt hdist (by dsimp [r]; linarith)
    obtain ⟨m,hEm⟩ := hKcofinal E hEcompact hEU
    have hzE : z ∈ E := by
      apply Metric.mem_closedBall.mpr
      simp [hr.le]
    have hzKm : z ∈ K m := hEm hzE
    let y : K m := ⟨z,hzKm⟩
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    have hGcontAt : ContinuousAt (chain m).stage.limit y :=
      (continuous_iff_continuousAt.mp (chain m).stage.continuous) y
    obtain ⟨δ,hδ,hballG⟩ := Metric.continuousAt_iff.mp hGcontAt ε hε
    refine ⟨min r δ,lt_min hr hδ,?_⟩
    intro w hdist
    have hwE : w ∈ E := by
      apply Metric.mem_closedBall.mpr
      exact (lt_of_lt_of_le hdist (min_le_left _ _)).le
    have hwKm : w ∈ K m := hEm hwE
    let x : K m := ⟨w,hwKm⟩
    have hdistG : dist x y < δ := by
      change dist w z < δ
      exact lt_of_lt_of_le hdist (min_le_right _ _)
    have hclose := hballG hdistG
    rw [hVeq m w hwKm,hVeq m z hzKm]
    exact hclose
  have hVcontinuous : ContinuousOn V U := hU.continuousOn_iff.mpr (by
    intro z hz
    exact hVcontinuousAt z hz)
  have hweak (j : ℕ) : PParabolic.IsWeakSolution p U (v (f j)) := by
    refine ⟨(hVraw (f j)).1.localBochnerSobolev, G (f j),
      (hVraw (f j)).1.coherent,?_⟩
    intro φ
    exact ((hVraw (f j)).2 φ).2
  have hparabolic (j : ℕ) : PParabolic.IsPParabolic p U (v (f j)) :=
    ⟨hVcont (f j),hweak j⟩
  obtain ⟨_hPParabolic,Gseq,H,hRawSeq,hRawLimit,_hFlux⟩ :=
    PParabolic.Regularity.Internal.LocalEnergy.Weak.homogeneous_locally_uniform_limit hn p U hU
      (fun j => v (f j)) V hparabolic
      (fun E hE hEU => ⟨max M 0,fun j z hz =>
        (hVbound (f j) z (hEU hz)).trans (le_max_left _ _)⟩)
      (fun E hE hEU => huniformOn E hE hEU)
  refine ⟨v,f,V,H,?_,hf,hVcontinuous,hRawLimit,?_⟩
  · intro j
    exact ⟨hVcont j,hVAe j⟩
  · intro E hE hEU
    exact huniformOn E hE hEU

end Wiener.LocalEnergy.Singular
