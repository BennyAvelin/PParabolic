/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Capacity.DecreasingCompactCutoffs
public import PParabolic.Obstacle.Penalty.CrossParameterOrder
public import PParabolic.Obstacle.Penalty.Sufficiency.PositivePartContinuation
namespace Wiener
end Wiener
namespace Wiener.Reception
end Wiener.Reception

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution Wiener.Evolution.Penalty Wiener.LocalEnergy
open scoped Topology ENNReal BigOperators
namespace Wiener.Reception

private theorem reception_nested_outer_cutoffs {n : ℕ}
    (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K) (hKO : K ⊆ O)
    (a : ℝ) (ha : 0 ≤ a) :
    ∃ (χ : ℕ → PParabolic.Space n × ℝ → ℝ) (F : ℕ → Set (PParabolic.Space n × ℝ))
      (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j, IsCompact (F j) ∧ F j ⊆ O ∧ K ⊆ interior (F j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (χ j) ∧ HasCompactSupport (χ j) ∧
        tsupport (χ j) ⊆ F j ∧ K ⊆ interior {z | χ j z = 1} ∧
        ∀ z, 0 ≤ χ j z ∧ χ j z ≤ 1) ∧
      Antitone F ∧ (⋂ j, F j) = K ∧
      (∀ V : Set (PParabolic.Space n × ℝ), IsOpen V → K ⊆ V →
        ∀ᶠ j in atTop, F j ⊆ V) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ F j ∧
        (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧
        (∀ z ∈ K, ψ j z = a) ∧
        ∀ z, ψ j z = a * ∏ i ∈ Finset.range (j+1), χ i z) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧
      ∀ z, Tendsto (fun j => ψ j z) atTop (𝓝 (K.indicator (fun _ => a) z)) := by
  obtain ⟨χ,S,hScompact,hSO,hχ,hχanti,hχevent⟩ :=
    PParabolic.Capacity.Internal.Comparison.exists_decreasing_compact_obstacle_cutoffs O hO K hK hKO
  let F : ℕ → Set (PParabolic.Space n × ℝ) := fun j => tsupport (χ j)
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ :=
    Nat.rec (fun z => a*χ 0 z) (fun j prev z => prev z*χ (j+1) z)
  have hψzero : ψ 0 = fun z => a*χ 0 z := rfl
  have hψsucc (j : ℕ) : ψ (j+1) = fun z => ψ j z*χ (j+1) z := rfl
  have hFcompact (j : ℕ) : IsCompact (F j) := (hχ j).2.1
  have hFsub (j : ℕ) : F j ⊆ O := ((hχ j).2.2.1).trans hSO
  have hFneighborhood (j : ℕ) : K ⊆ interior (F j) := by
    intro z hz
    have hz1 := (hχ j).2.2.2.1 hz
    apply interior_mono ?_ hz1
    intro y hy
    apply subset_tsupport
    change χ j y ≠ 0
    rw [hy]
    norm_num
  have hFsucc (j : ℕ) : F (j+1) ⊆ F j := by
    apply closure_mono
    intro z hz
    change χ (j+1) z ≠ 0 at hz
    change χ j z ≠ 0
    intro hzj
    have hn := ((hχ (j+1)).2.2.2.2 z).1
    have ho := hχanti z (Nat.le_succ j)
    change χ (j+1) z ≤ χ j z at ho
    rw [hzj] at ho
    have : χ (j+1) z = 0 := le_antisymm ho hn
    exact hz this
  have hFanti : Antitone F := antitone_nat_of_succ_le hFsucc
  have hFinter : (⋂ j, F j) = K := by
    apply Set.Subset.antisymm
    · intro z hz
      by_contra hzK
      have hVopen : IsOpen ({z}ᶜ : Set (PParabolic.Space n × ℝ)) := isClosed_singleton.isOpen_compl
      have hKV : K ⊆ ({z}ᶜ : Set (PParabolic.Space n × ℝ)) := by
        intro y hy hyz
        exact hzK (by simpa only [Set.mem_singleton_iff] using hyz ▸ hy)
      have he := hχevent ({z}ᶜ) hVopen hKV
      obtain ⟨j,hj⟩ := (eventually_atTop.1 he)
      have hzj : z ∈ F j := Set.mem_iInter.mp hz j
      have hznot := hj j le_rfl hzj
      exact hznot (by simp)
    · intro z hz
      apply Set.mem_iInter.mpr
      intro j
      exact interior_subset (hFneighborhood j hz)
  have hψsmooth (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ j) := by
    induction j with
    | zero => simpa only [hψzero] using contDiff_const.mul (hχ 0).1
    | succ j ih => rw [hψsucc]; exact ih.mul (hχ (j+1)).1
  have hψcompact (j : ℕ) : HasCompactSupport (ψ j) := by
    induction j with
    | zero => rw [hψzero]; exact (hχ 0).2.1.mul_left
    | succ j ih => rw [hψsucc]; exact ih.mul_right
  have hψsupport (j : ℕ) : tsupport (ψ j) ⊆ F j := by
    cases j with
    | zero => rw [hψzero]; exact tsupport_mul_subset_right
    | succ j => rw [hψsucc]; exact tsupport_mul_subset_right
  have hψbounds (j : ℕ) (z : PParabolic.Space n × ℝ) : 0 ≤ ψ j z ∧ ψ j z ≤ a := by
    induction j with
    | zero =>
        rw [hψzero]
        have h := (hχ 0).2.2.2.2 z
        exact ⟨mul_nonneg ha h.1, by nlinarith [mul_nonneg ha (sub_nonneg.mpr h.2)]⟩
    | succ j ih =>
        rw [hψsucc]
        have h := (hχ (j+1)).2.2.2.2 z
        exact ⟨mul_nonneg ih.1 h.1, by nlinarith [mul_nonneg ih.1 (sub_nonneg.mpr h.2)]⟩
  have hχone (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : χ j z = 1 := by
    have hh : z ∈ {y | χ j y = 1} := interior_subset ((hχ j).2.2.2.1 hz)
    exact hh
  have hψone (j : ℕ) (z : PParabolic.Space n × ℝ) (hz : z ∈ K) : ψ j z = a := by
    induction j with
    | zero => simp only [hψzero, hχone 0 z hz, mul_one]
    | succ j ih => simp only [hψsucc, ih, hχone (j+1) z hz, mul_one]
  have hψproduct (j : ℕ) (z : PParabolic.Space n × ℝ) :
      ψ j z = a * ∏ i ∈ Finset.range (j+1), χ i z := by
    induction j with
    | zero => simp [hψzero]
    | succ j ih =>
        simp only [hψsucc]
        rw [ih]
        conv_rhs => rw [Finset.prod_range_succ]
        ring
  have hψanti (z : PParabolic.Space n × ℝ) : Antitone (fun j => ψ j z) := by
    apply antitone_nat_of_succ_le
    intro j
    rw [hψsucc]
    have h := (hχ (j+1)).2.2.2.2 z
    nlinarith [(hψbounds j z).1,mul_nonneg (hψbounds j z).1 (sub_nonneg.mpr h.2)]
  have hψlimit (z : PParabolic.Space n × ℝ) :
      Tendsto (fun j => ψ j z) atTop (𝓝 (K.indicator (fun _ => a) z)) := by
    by_cases hz : z ∈ K
    · have heq : (fun j => ψ j z) = fun _ => a := by
        funext j
        exact hψone j z hz
      rw [heq,Set.indicator_of_mem hz]
      exact tendsto_const_nhds
    · have hVopen : IsOpen ({z}ᶜ : Set (PParabolic.Space n × ℝ)) := isClosed_singleton.isOpen_compl
      have hKV : K ⊆ ({z}ᶜ : Set (PParabolic.Space n × ℝ)) := by
        intro y hy hyz
        exact hz (by simpa only [Set.mem_singleton_iff] using hyz ▸ hy)
      have he := hχevent ({z}ᶜ) hVopen hKV
      have hzEvent : ∀ᶠ j in atTop, ψ j z = 0 := by
        filter_upwards [he] with j hj
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hznot := hj (hψsupport j hmem)
        exact hznot (by simp)
      rw [Set.indicator_of_notMem hz]
      have heq : (fun _ : ℕ => (0:ℝ)) =ᶠ[atTop] (fun j => ψ j z) :=
        hzEvent.mono (fun _ h => h.symm)
      exact tendsto_const_nhds.congr' heq
  refine ⟨χ,F,ψ,?_,hFanti,hFinter,?_,?_,hψanti,hψlimit⟩
  · intro j
    exact ⟨hFcompact j,hFsub j,hFneighborhood j,(hχ j).1,(hχ j).2.1,
      subset_rfl,(hχ j).2.2.2.1,(hχ j).2.2.2.2⟩
  · intro V hV hKV
    exact hχevent V hV hKV
  · intro j
    exact ⟨hψsmooth j,hψcompact j,hψsupport j,hψbounds j,hψone j,hψproduct j⟩

private theorem compatible_finite_continuous_glue {n : ℕ} (D : Set (PParabolic.Space n))
    (b c : ℝ) (U : (T : ℝ) → c ≤ T → PParabolic.Space n × ℝ → ℝ)
    (hcont : ∀ T hT, ContinuousOn (U T hT) (closure D ×ˢ Icc b T))
    (hcompat : ∀ S T (hS : c ≤ S) (hT : c ≤ T), S ≤ T →
      EqOn (U S hS) (U T hT) (closure D ×ˢ Icc b S)) :
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn u (closure D ×ˢ Ici b) ∧
      ∀ T (hT : c ≤ T), EqOn u (U T hT) (closure D ×ˢ Icc b T) := by
  let H : PParabolic.Space n × ℝ → ℝ := fun z => max c z.2 + 1
  have hH (z : PParabolic.Space n × ℝ) : c ≤ H z := by
    dsimp only [H]
    linarith only [le_max_left c z.2]
  have hHt (z : PParabolic.Space n × ℝ) : z.2 < H z := by
    dsimp only [H]
    linarith only [le_max_right c z.2]
  let u : PParabolic.Space n × ℝ → ℝ := fun z => U (H z) (hH z) z
  have hvalue (T : ℝ) (hT : c ≤ T) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ closure D ×ˢ Icc b T) : u z = U T hT z := by
    by_cases hTH : T ≤ H z
    · exact (hcompat T (H z) hT (hH z) hTH hz).symm
    · have hHT : H z ≤ T := le_of_not_ge hTH
      have hzH : z ∈ closure D ×ˢ Icc b (H z) := ⟨hz.1, hz.2.1, (hHt z).le⟩
      exact hcompat (H z) T (hH z) hT hHT hzH
  refine ⟨u, ?_, ?_⟩
  · intro z hz
    let T := H z
    have hzT : z ∈ closure D ×ˢ Icc b T := ⟨hz.1, hz.2, (hHt z).le⟩
    have hnear : closure D ×ˢ Icc b T ∈ 𝓝[closure D ×ˢ Ici b] z := by
      have hlt : ∀ᶠ y : PParabolic.Space n × ℝ in 𝓝 z, y.2 < T :=
        (isOpen_lt continuous_snd continuous_const).mem_nhds (hHt z)
      filter_upwards [self_mem_nhdsWithin, hlt.filter_mono nhdsWithin_le_nhds] with y hy hyt
      exact ⟨hy.1, hy.2, hyt.le⟩
    have hc := ((hcont T (hH z)) z hzT).mono_of_mem_nhdsWithin hnear
    have heq : u =ᶠ[𝓝[closure D ×ˢ Ici b] z] U T (hH z) := by
      filter_upwards [hnear] with y hy
      exact hvalue T (hH z) y hy
    exact hc.congr_of_eventuallyEq heq (hvalue T (hH z) z hzT)
  · intro T hT z hz
    exact hvalue T hT z hz


private theorem reception_clipped_solution_is_literal {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (b T : ℝ) (hbt : b < T)
    (N : ℕ) (ψ : PParabolic.Space n × ℝ → ℝ) (P : PParabolic.FunctionSpaces.Evolution.HPath D b T)
    (hP : PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0 (PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty N ψ) P)
    (hbound : ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime b T, ∀ᵐ x ∂PParabolic.FunctionSpaces.spatialMeasure D, 0 ≤ P t x) :
    PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p ho hb hp hbt 0
      (fun x t v => (N:ℝ)*max (ψ (x,t.val)-v) 0) P := by
  obtain ⟨hinit,z,d,hw⟩ := hP
  refine ⟨hinit,z,d,hw.1,hw.2.1,hw.2.2.1,hw.2.2.2.1,?_⟩
  filter_upwards [hw.2.2.2.2,Eventually.of_forall fun t => hbound (PParabolic.FunctionSpaces.Evolution.Time.toClosed t)] with t ht hnon
  intro v
  rw [ht v]
  apply integral_congr_ae
  filter_upwards [hnon] with x hx
  change 0 ≤ (P.interior t : PParabolic.FunctionSpaces.ValueLp D) x at hx
  unfold PParabolic.Obstacle.Internal.Evolution.Penalty.clippedPenalty
  rw [max_eq_left hx]


private theorem reception_smooth_penalty_halfline
    {n : ℕ} (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val)
    (R : ℝ) (hR : (9/8:ℝ) < R) (a : ℝ) (ha : 0 ≤ a)
    (ψ : PParabolic.Space n × ℝ → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Ioo (-33/8:ℝ) (-15/8))
    (hbψ : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a) (N : ℕ) (hN : 1 ≤ N) :
    ∃ (P : (T : ℝ) → (hT : (-5:ℝ)<T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall R) (-5) T)
      (U : PParabolic.Space n × ℝ → ℝ),
      (∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
        (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0
        (fun x t v => (N:ℝ)*max (ψ (x,t.val)-v) 0) (P T hT)) ∧
      ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Ici (-5:ℝ)) ∧
      (∀ T hT (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) T),
        (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall R)]
          (P T hT t : PParabolic.Space n → ℝ)) ∧
      (∀ x ∈ closure (PParabolic.euclideanBall R), U (x,-5) = 0) ∧
      (∀ x ∈ frontier (PParabolic.euclideanBall R), ∀ t ∈ Ici (-5:ℝ), U (x,t) = 0) ∧
      (∀ y ∈ PParabolic.euclideanBall R ×ˢ Ioi (-5:ℝ), 0 ≤ U y ∧ U y ≤ a) ∧
      (∀ x ∈ PParabolic.euclideanBall R, ∀ t ∈ Icc (-5:ℝ) (-33/8), U (x,t) = 0) := by
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  have hR0 : 0 < R := (by norm_num : (0:ℝ)<9/8).trans hR
  have hbc : (-5:ℝ) < -3/2 := by norm_num
  have hsψD : tsupport ψ ⊆ PParabolic.spaceTimeCylinder D (-5) (-3/2) := by
    intro y hy
    have hh := hsψ hy
    exact ⟨hh.1.trans hR,by linarith only [hh.2.1],by linarith only [hh.2.2]⟩
  obtain ⟨P,_Pn,hsol,_hsoln,_horder,hcompat,_hcompatn,hprefix,
      _hoff,_hoffn,hbound,_hboundn,_hlit,_hlitn,huniq,_huniqn⟩ :=
    PParabolic.Obstacle.Internal.Evolution.Penalty.exists_source_penalty_continuations n hn p hp R hR0 (-5) (-3/2) hbc
      a ha ψ hψ.continuous hcψ hsψD hbψ N
  have hliteral : ∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp hT 0
      (fun x t v => (N:ℝ)*max (ψ (x,t.val)-v) 0) (P T hT) := by
    intro T hT
    exact reception_clipped_solution_is_literal hn p D (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp (-5) T hT N ψ (P T hT) (hsol T hT)
      (fun t => (hbound T hT t).mono fun _ h => h.1)
  have hspatial : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm, PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hclosure : closure D ⊆ {x : PParabolic.Space n | PParabolic.spatialLength x ≤ R} := by
    apply closure_minimal
    · intro x hx
      change PParabolic.spatialLength x < R at hx
      exact hx.le
    · exact isClosed_le hspatial continuous_const
  have hfinite : ∀ (T : ℝ) (hT : (-3/2:ℝ) ≤ T), ∃ V : PParabolic.Space n × ℝ → ℝ,
      ContinuousOn V (closure D ×ˢ Icc (-5:ℝ) T) ∧
      (∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) T,
        (fun x => V (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D]
          (P T (by linarith only [hT]) t : PParabolic.Space n → ℝ)) ∧
      (∀ t ∈ Icc (-5:ℝ) T, ∀ x, R ≤ PParabolic.spatialLength x → V (x,t)=0) ∧
      (∀ x, V (x,-5)=0) ∧
      (∀ t ∈ Icc (-5:ℝ) T, ∀ x, 0 ≤ V (x,t) ∧ V (x,t) ≤ a) := by
    intro T hT
    have hbt : (-5:ℝ) < T := by linarith only [hT]
    have hsψT : tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Ioo (-5:ℝ) T := by
      intro y hy
      have hh := hsψ hy
      exact ⟨hh.1,by linarith only [hh.2.1],by linarith only [hh.2.2,hT]⟩
    obtain ⟨v,V,hvsol,_hvuniq,_hvbounds,_hcap,hVprops,_hVorder⟩ :=
      PParabolic.Obstacle.Internal.Evolution.Penalty.smooth_obstacle_bounded_evolution_paragraph hn p R a (9/8) (-5) T hR0 ha
        (by norm_num) hR hbt hp ψ hψ hcψ hsψT hbψ
    let i : {N : ℕ // 1 ≤ N} := ⟨N,hN⟩
    have hvclip := PParabolic.Obstacle.Internal.Evolution.Penalty.literal_penalty_nonneg_and_clipped hn p D (PParabolic.Analysis.isOpen_euclideanBall R)
      (PParabolic.Analysis.isBounded_euclideanBall R) hp (-5) T hbt N ψ (v i) (hvsol i)
    have heq : v i = P T hbt := huniq T hbt (v i) hvclip.2
    obtain ⟨hVc,hVs,hVz,hVbottom,hVbound,_hVjoint⟩ := hVprops i
    have hVc' : ContinuousOn (V i) (closure D ×ˢ Icc (-5:ℝ) T) :=
      hVc.mono (Set.prod_mono hclosure subset_rfl)
    refine ⟨V i,hVc',?_,hVz,hVbottom,hVbound⟩
    intro t
    rw [← heq]
    exact hVs t
  choose V hVc hVs hVz hVbottom hVbound using hfinite
  have hVcompat : ∀ S T (hS : (-3/2:ℝ) ≤ S) (hT : (-3/2:ℝ) ≤ T), S ≤ T →
      EqOn (V S hS) (V T hT) (closure D ×ˢ Icc (-5:ℝ) S) := by
    intro S T hS hT hST y hy
    obtain ⟨x,t⟩ := y
    have htS : t ∈ Icc (-5:ℝ) S := hy.2
    have htT : t ∈ Icc (-5:ℝ) T := ⟨htS.1,htS.2.trans hST⟩
    let qS : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) S := ⟨t,htS⟩
    let qT : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) T := ⟨t,htT⟩
    have heqPath : P S (by linarith) qS = P T (by linarith) qT :=
      hcompat S T (by linarith) (by linarith) hST qS
    have hae : (fun x => V S hS (x,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] fun x => V T hT (x,t) := by
      have hs := hVs S hS qS
      rw [heqPath] at hs
      exact hs.trans (hVs T hT qT).symm
    by_cases hxD : x ∈ D
    · have hscont : ContinuousOn (fun x => V S hS (x,t)) D := by
        apply (hVc S hS).comp (continuousOn_id.prodMk continuousOn_const)
        intro x hx
        exact ⟨subset_closure hx,htS⟩
      have htcont : ContinuousOn (fun x => V T hT (x,t)) D := by
        apply (hVc T hT).comp (continuousOn_id.prodMk continuousOn_const)
        intro x hx
        exact ⟨subset_closure hx,htT⟩
      exact Measure.eqOn_open_of_ae_eq hae (PParabolic.Analysis.isOpen_euclideanBall R) hscont htcont hxD
    · have hxR : R ≤ PParabolic.spatialLength x := by
        change ¬ PParabolic.spatialLength x < R at hxD
        exact le_of_not_gt hxD
      rw [hVz S hS t htS x hxR,hVz T hT t htT x hxR]
  obtain ⟨U,hUcont,hUagree⟩ := compatible_finite_continuous_glue D (-5) (-3/2) V hVc hVcompat
  have hUshare : ∀ T hT (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) T),
      (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (P T hT t : PParabolic.Space n → ℝ) := by
    intro T hT t
    let S : ℝ := max (-3/2:ℝ) T + 1
    have hS : (-3/2:ℝ) ≤ S := by dsimp only [S]; linarith [le_max_left (-3/2:ℝ) T]
    have hTS : T ≤ S := by dsimp only [S]; linarith [le_max_right (-3/2:ℝ) T]
    have hbS : (-5:ℝ) < S := by linarith only [hS]
    let q : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) S := ⟨t.val,t.property.1,t.property.2.trans hTS⟩
    have hpath : P T hT t = P S hbS q := hcompat T S hT hbS hTS t
    filter_upwards [hVs S hS q,ae_restrict_mem (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet] with x hx hxin
    have hu : U (x,t.val) = V S hS (x,t.val) :=
      hUagree S hS (show (x,t.val) ∈ closure D ×ˢ Icc (-5:ℝ) S from
        ⟨subset_closure hxin,q.property⟩)
    rw [hu,hpath]
    exact hx
  have hUbottom : ∀ x ∈ closure D, U (x,-5)=0 := by
    intro x hx
    have hS : (-3/2:ℝ) ≤ (0:ℝ) := by norm_num
    have heq : U (x,-5) = V 0 hS (x,-5) :=
      hUagree 0 hS (show (x,(-5:ℝ)) ∈ closure D ×ˢ Icc (-5:ℝ) 0 from ⟨hx,by norm_num⟩)
    rw [heq]
    exact hVbottom 0 hS x
  have hUlateral : ∀ x ∈ frontier D, ∀ t ∈ Ici (-5:ℝ), U (x,t)=0 := by
    intro x hx t ht
    let S : ℝ := max (-3/2:ℝ) t + 1
    have hS : (-3/2:ℝ) ≤ S := by dsimp only [S]; linarith [le_max_left (-3/2:ℝ) t]
    have htS : t ≤ S := by dsimp only [S]; linarith [le_max_right (-3/2:ℝ) t]
    have hxcl : x ∈ closure D := frontier_subset_closure hx
    have hxR : R ≤ PParabolic.spatialLength x := by
      change x ∈ frontier {x : PParabolic.Space n | PParabolic.spatialLength x < R} at hx
      have he := frontier_lt_subset_eq hspatial continuous_const hx
      exact he.ge
    have heq : U (x,t) = V S hS (x,t) :=
      hUagree S hS (show (x,t) ∈ closure D ×ˢ Icc (-5:ℝ) S from ⟨hxcl,ht,htS⟩)
    rw [heq]
    exact hVz S hS t ⟨ht,htS⟩ x hxR
  have hUrange : ∀ y ∈ D ×ˢ Ioi (-5:ℝ), 0 ≤ U y ∧ U y ≤ a := by
    intro y hy
    let S : ℝ := max (-3/2:ℝ) y.2 + 1
    have hS : (-3/2:ℝ) ≤ S := by dsimp only [S]; linarith [le_max_left (-3/2:ℝ) y.2]
    have htS : y.2 ≤ S := by dsimp only [S]; linarith [le_max_right (-3/2:ℝ) y.2]
    have heq : U y = V S hS y := hUagree S hS
      (show y ∈ closure D ×ˢ Icc (-5:ℝ) S from ⟨subset_closure hy.1,hy.2.le,htS⟩)
    rw [heq]
    exact hVbound S hS y.2 ⟨hy.2.le,htS⟩ y.1
  have hUearly : ∀ x ∈ D, ∀ t ∈ Icc (-5:ℝ) (-33/8), U (x,t)=0 := by
    intro x hx t ht
    let S : ℝ := max (-3/2:ℝ) t + 1
    have hS : (-3/2:ℝ) ≤ S := by dsimp only [S]; linarith [le_max_left (-3/2:ℝ) t]
    have htS : t ≤ S := by dsimp only [S]; linarith [le_max_right (-3/2:ℝ) t]
    have hbS : (-5:ℝ) < S := by linarith only [hS]
    let q : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) S := ⟨t,ht.1,htS⟩
    have hfree : ∀ x s, s ∈ Icc (-5:ℝ) t → ψ (x,s)=0 := by
      intro y s hs
      apply image_eq_zero_of_notMem_tsupport
      intro hm
      have htime := (hsψ hm).2.1
      linarith only [ht.2,hs.2,htime]
    have hPzero : P S hbS q = 0 := (hprefix S hbS q hfree).1
    have hae : (fun y => V S hS (y,t)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D] (fun _ => (0:ℝ)) := by
      filter_upwards [hVs S hS q,Lp.coeFn_zero ℝ 2 (PParabolic.FunctionSpaces.spatialMeasure D)] with y hy hz
      rw [hPzero] at hy
      exact hy.trans hz
    have hVcSlice : ContinuousOn (fun y => V S hS (y,t)) D := by
      apply (hVc S hS).comp (continuousOn_id.prodMk continuousOn_const)
      intro y hy
      exact ⟨subset_closure hy,ht.1,htS⟩
    have hVzero := Measure.eqOn_open_of_ae_eq hae (PParabolic.Analysis.isOpen_euclideanBall R)
      hVcSlice continuousOn_const hx
    have heq : U (x,t) = V S hS (x,t) := hUagree S hS
      (show (x,t) ∈ closure D ×ˢ Icc (-5:ℝ) S from ⟨subset_closure hx,ht.1,htS⟩)
    rw [heq]
    exact hVzero
  exact ⟨P,U,hliteral,hUcont,hUshare,hUbottom,hUlateral,hUrange,hUearly⟩


private theorem reception_source_integrable
    {n : ℕ} (R : ℝ) (hR : (9/8:ℝ) < R) (a : ℝ) (ha : 0 ≤ a)
    (N : ℕ) (ψ U : PParabolic.Space n × ℝ → ℝ)
    (hψ : Continuous ψ) (hcψ : HasCompactSupport ψ)
    (hsψ : tsupport ψ ⊆ PParabolic.euclideanBall (9/8) ×ˢ Ioo (-33/8:ℝ) (-15/8))
    (hbψ : ∀ y, 0 ≤ ψ y ∧ ψ y ≤ a)
    (hUcont : ContinuousOn U (closure (PParabolic.euclideanBall R) ×ˢ Ici (-5:ℝ)))
    (hUrange : ∀ y ∈ PParabolic.euclideanBall R ×ˢ Ioi (-5:ℝ), 0 ≤ U y ∧ U y ≤ a) :
    let f : PParabolic.Space n × ℝ → ℝ := fun y => (N:ℝ)*max (ψ y-U y) 0
    Integrable f (volume.restrict (PParabolic.euclideanBall R ×ˢ Ioi (-5:ℝ))) ∧
    (∀ y ∈ PParabolic.euclideanBall R ×ˢ Ioi (-5:ℝ), 0 ≤ f y ∧ f y ≤ (N:ℝ)*a ∧
      (y ∉ tsupport ψ → f y = 0)) := by
  dsimp only
  let D : Set (PParabolic.Space n) := PParabolic.euclideanBall R
  let Q : Set (PParabolic.Space n × ℝ) := D ×ˢ Ioi (-5:ℝ)
  let S : Set (PParabolic.Space n × ℝ) := tsupport ψ
  let f : PParabolic.Space n × ℝ → ℝ := fun y => (N:ℝ)*max (ψ y-U y) 0
  have hSQ : S ⊆ Q := by
    intro y hy
    have hh := hsψ hy
    change PParabolic.spatialLength y.1 < (9/8:ℝ) ∧ (-33/8:ℝ) < y.2 ∧ y.2 < (-15/8:ℝ) at hh
    change PParabolic.spatialLength y.1 < R ∧ (-5:ℝ) < y.2
    exact ⟨hh.1.trans hR,by linarith only [hh.2.1]⟩
  have hQopen : IsOpen Q := (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioi
  have hUopen : ContinuousOn U Q := by
    apply hUcont.mono
    intro y hy
    change y.1 ∈ D ∧ (-5:ℝ) < y.2 at hy
    exact ⟨subset_closure hy.1,hy.2.le⟩
  have hfcont : ContinuousOn f Q := by
    exact continuousOn_const.mul (continuous_max.comp_continuousOn
      ((hψ.continuousOn.sub hUopen).prodMk continuousOn_const))
  have hfvals : ∀ y ∈ Q, 0 ≤ f y ∧ f y ≤ (N:ℝ)*a ∧ (y ∉ S → f y = 0) := by
    intro y hy
    have hu := hUrange y hy
    have hψb := hbψ y
    have hmax : 0 ≤ max (ψ y-U y) 0 ∧ max (ψ y-U y) 0 ≤ a := by
      exact ⟨le_max_right _ _,max_le (by linarith only [hψb.2,hu.1]) ha⟩
    refine ⟨mul_nonneg (Nat.cast_nonneg N) hmax.1,
      mul_le_mul_of_nonneg_left hmax.2 (Nat.cast_nonneg N),?_⟩
    intro hout
    have hz : ψ y = 0 := image_eq_zero_of_notMem_tsupport hout
    dsimp only [f]
    rw [hz,zero_sub,max_eq_right (neg_nonpos.mpr hu.1),mul_zero]
  have hScompact : IsCompact S := hcψ
  have hSmeas : MeasurableSet S := hScompact.measurableSet
  let : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr hScompact.measure_lt_top.ne
  have hfS : AEStronglyMeasurable f (volume.restrict S) :=
    (hfcont.mono hSQ).aestronglyMeasurable hSmeas
  have hfSbound : ∀ᵐ y ∂volume.restrict S, ‖f y‖ ≤ (N:ℝ)*a := by
    filter_upwards [ae_restrict_mem hSmeas] with y hy
    have hh := hfvals y (hSQ hy)
    rw [Real.norm_eq_abs,abs_of_nonneg hh.1]
    exact hh.2.1
  have hfSint : Integrable f (volume.restrict S) :=
    (MemLp.of_bound hfS ((N:ℝ)*a) hfSbound : MemLp f 1 (volume.restrict S)).integrable le_rfl
  have hμ : (volume.restrict Q).restrict S = volume.restrict S := by
    rw [Measure.restrict_restrict hSmeas,Set.inter_eq_left.mpr hSQ]
  have hind : Integrable (S.indicator f) (volume.restrict Q) := by
    apply (integrable_indicator_iff hSmeas).2
    change Integrable f ((volume.restrict Q).restrict S)
    rw [hμ]
    exact hfSint
  have heq : S.indicator f =ᵐ[volume.restrict Q] f := by
    filter_upwards [ae_restrict_mem hQopen.measurableSet] with y hy
    by_cases hys : y ∈ S
    · simp only [Set.indicator_of_mem hys]
    · rw [Set.indicator_of_notMem hys]
      exact ((hfvals y hy).2.2 hys).symm
  exact ⟨hind.congr heq,hfvals⟩


/-- Decreasing compact outer obstacles and their uniquely identified smooth
penalty continuations on the actual reception cylinder. Index j represents
source index ℓ=j+1. -/
theorem _root_.PParabolic.Boundary.Internal.Reception.reception_outer_obstacles_and_penalties
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent)
    (hp : 2*(n:ℝ)/((n:ℝ)+2) < p.val) (L : ℝ) (hL : 4 < L)
    (K : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKsource : K ⊆ closure (PParabolic.euclideanBall 1 ×ˢ Ioo (-4:ℝ) (-2)))
    (a : ℝ) (ha : 0 < a) :
    ∃ (χ : ℕ → PParabolic.Space n × ℝ → ℝ) (F : ℕ → Set (PParabolic.Space n × ℝ))
      (ψ : ℕ → PParabolic.Space n × ℝ → ℝ),
      (∀ j, IsCompact (F j) ∧
        F j ⊆ interior ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ (9/8:ℝ)} ×ˢ
          Icc (-33/8:ℝ) (-15/8)) ∧ K ⊆ interior (F j) ∧
        ContDiff ℝ (⊤ : ℕ∞) (χ j) ∧ HasCompactSupport (χ j) ∧
        tsupport (χ j) ⊆ F j ∧ K ⊆ interior {z | χ j z = 1} ∧
        ∀ z, 0 ≤ χ j z ∧ χ j z ≤ 1) ∧
      Antitone F ∧ (⋂ j, F j) = K ∧
      (∀ V : Set (PParabolic.Space n × ℝ), IsOpen V → K ⊆ V →
        ∀ᶠ j in atTop, F j ⊆ V) ∧
      (∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) ∧ HasCompactSupport (ψ j) ∧
        tsupport (ψ j) ⊆ F j ∧
        tsupport (ψ j) ⊆ {y : PParabolic.Space n × ℝ | PParabolic.spatialLength y.1 ≤ (9/8:ℝ) ∧
          y.2 ∈ Icc (-33/8:ℝ) (-15/8)} ∧
        (∀ z, 0 ≤ ψ j z ∧ ψ j z ≤ a) ∧
        (∀ z ∈ K, ψ j z = a) ∧
        ∀ z, ψ j z = a * ∏ i ∈ Finset.range (j+1), χ i z) ∧
      (∀ z, Antitone (fun j => ψ j z)) ∧
      (∀ z, Tendsto (fun j => ψ j z) atTop (𝓝 (K.indicator (fun _ => a) z))) ∧
      ∀ j (N : ℕ), 1 ≤ N →
        ∃ (P : (T : ℝ) → (hT : (-5:ℝ)<T) → PParabolic.FunctionSpaces.Evolution.HPath (PParabolic.euclideanBall (8*L)) (-5) T)
          (U f : PParabolic.Space n × ℝ → ℝ) (m : ℝ),
          (∀ T hT, PParabolic.Equation.Internal.Legacy.Evolution.IsEvolutionSolution hn p (PParabolic.Analysis.isOpen_euclideanBall (8*L))
            (PParabolic.Analysis.isBounded_euclideanBall (8*L)) hp hT 0
            (fun x t v => (N:ℝ)*max (ψ j (x,t.val)-v) 0) (P T hT)) ∧
          ContinuousOn U (closure (PParabolic.euclideanBall (8*L)) ×ˢ Ici (-5:ℝ)) ∧
          (∀ T hT (t : PParabolic.FunctionSpaces.Evolution.ClosedTime (-5) T),
            (fun x => U (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure (PParabolic.euclideanBall (8*L))]
              (P T hT t : PParabolic.Space n → ℝ)) ∧
          (∀ x ∈ closure (PParabolic.euclideanBall (8*L)), U (x,-5)=0) ∧
          (∀ x ∈ frontier (PParabolic.euclideanBall (8*L)), ∀ t ∈ Ici (-5:ℝ), U (x,t)=0) ∧
          (∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ), 0 ≤ U y ∧ U y ≤ a) ∧
          (∀ x ∈ PParabolic.euclideanBall (8*L), ∀ t ∈ Icc (-5:ℝ) (-33/8), U (x,t)=0) ∧
          f = (fun y => (N:ℝ)*max (ψ j y-U y) 0) ∧
          m = ∫ y, f y ∂volume.restrict (PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ)) ∧
          Integrable f (volume.restrict (PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ))) ∧
          (∀ y ∈ PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ),
            0 ≤ f y ∧ f y ≤ (N:ℝ)*a ∧ (y ∉ tsupport (ψ j) → f y=0)) := by
  let O : Set (PParabolic.Space n × ℝ) := PParabolic.euclideanBall (9/8) ×ˢ Ioo (-33/8:ℝ) (-15/8)
  let B : Set (PParabolic.Space n × ℝ) := {x : PParabolic.Space n | PParabolic.spatialLength x ≤ (9/8:ℝ)} ×ˢ
    Icc (-33/8:ℝ) (-15/8)
  have hOopen : IsOpen O := (PParabolic.Analysis.isOpen_euclideanBall (9/8)).prod isOpen_Ioo
  have hspatial : Continuous (fun x : PParabolic.Space n => PParabolic.spatialLength x) := by
    simpa only [PParabolic.Analysis.spatialLength_eq_norm,PParabolic.HilbertVec.ofVecL_apply] using
      (PParabolic.HilbertVec.ofVecL n).continuous.norm
  have hBclosed : IsClosed ({x : PParabolic.Space n | PParabolic.spatialLength x ≤ (1:ℝ)} ×ˢ
      Icc (-4:ℝ) (-2)) := (isClosed_le hspatial continuous_const).prod isClosed_Icc
  have hsourceClosure : closure (PParabolic.euclideanBall (n := n) 1 ×ˢ Ioo (-4:ℝ) (-2)) ⊆
      {x : PParabolic.Space n | PParabolic.spatialLength x ≤ (1:ℝ)} ×ˢ Icc (-4:ℝ) (-2) := by
    apply closure_minimal ?_ hBclosed
    intro y hy
    change PParabolic.spatialLength y.1 < (1:ℝ) ∧ (-4:ℝ) < y.2 ∧ y.2 < (-2:ℝ) at hy
    exact ⟨hy.1.le,hy.2.1.le,hy.2.2.le⟩
  have hKO : K ⊆ O := by
    intro y hy
    have hh := hsourceClosure (hKsource hy)
    change PParabolic.spatialLength y.1 ≤ (1:ℝ) ∧ (-4:ℝ) ≤ y.2 ∧ y.2 ≤ (-2:ℝ) at hh
    change PParabolic.spatialLength y.1 < (9/8:ℝ) ∧ (-33/8:ℝ) < y.2 ∧ y.2 < (-15/8:ℝ)
    constructor
    · linarith only [hh.1]
    · constructor <;> linarith only [hh.2.1,hh.2.2]
  have hOB : O ⊆ B := by
    intro y hy
    change PParabolic.spatialLength y.1 < (9/8:ℝ) ∧ (-33/8:ℝ) < y.2 ∧ y.2 < (-15/8:ℝ) at hy
    exact ⟨hy.1.le,hy.2.1.le,hy.2.2.le⟩
  have hOinter : O ⊆ interior B := interior_maximal hOB hOopen
  have hR : (9/8:ℝ) < 8*L := by linarith only [hL]
  obtain ⟨χ,F,ψ,hF,hFanti,hFinter,hFevent,hψ,hψanti,hψlimit⟩ :=
    Wiener.Reception.reception_nested_outer_cutoffs O hOopen K hK hKO a ha.le
  refine ⟨χ,F,ψ,?_,hFanti,hFinter,hFevent,?_,hψanti,hψlimit,?_⟩
  · intro j
    obtain ⟨hFc,hFO,hFK,hχsmooth,hχcompact,hχsupp,hχone,hχbounds⟩ := hF j
    exact ⟨hFc,hFO.trans hOinter,hFK,hχsmooth,hχcompact,hχsupp,hχone,hχbounds⟩
  · intro j
    obtain ⟨hψsmooth,hψcompact,hψF,hψbounds,hψone,hψproduct⟩ := hψ j
    have hs : tsupport (ψ j) ⊆ B := hψF.trans ((hF j).2.1.trans hOB)
    exact ⟨hψsmooth,hψcompact,hψF,hs,hψbounds,hψone,hψproduct⟩
  · intro j N hN
    have hsψ : tsupport (ψ j) ⊆ PParabolic.euclideanBall (9/8) ×ˢ Ioo (-33/8:ℝ) (-15/8) :=
      (hψ j).2.2.1.trans (hF j).2.1
    obtain ⟨P,U,hsol,hcont,hshare,hbottom,hlateral,hrange,hearly⟩ :=
      Wiener.Reception.reception_smooth_penalty_halfline hn p hp (8*L) hR a ha.le (ψ j)
        (hψ j).1 (hψ j).2.1 hsψ (hψ j).2.2.2.1 N hN
    obtain ⟨hint,hf⟩ := Wiener.Reception.reception_source_integrable (8*L) hR a ha.le N (ψ j) U
      (hψ j).1.continuous (hψ j).2.1 hsψ (hψ j).2.2.2.1 hcont hrange
    let f : PParabolic.Space n × ℝ → ℝ := fun y => (N:ℝ)*max (ψ j y-U y) 0
    let m : ℝ := ∫ y, f y ∂volume.restrict (PParabolic.euclideanBall (8*L) ×ˢ Ioi (-5:ℝ))
    exact ⟨P,U,f,m,hsol,hcont,hshare,hbottom,hlateral,hrange,hearly,rfl,rfl,hint,hf⟩

end Wiener.Reception
end
