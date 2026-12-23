/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Obstacle.Reduction.OuterCompactApproximation

/-! Outer obstacle approximations with nested compact collars and added-time support. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

private theorem exists_later_plateau_index {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ))
    (ψ : ℕ → PParabolic.Space n × ℝ → ℝ) (a : ℝ) (i : ℕ)
    (hnear : ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
      ∀ᶠ j in atTop, tsupport (ψ j) ⊆ O)
    (hplateau : ∀ j, K ⊆ interior {z | ψ j z = a}) :
    ∃ j, i < j ∧ tsupport (ψ j) ⊆ interior {z | ψ i z = a} := by
  let O := interior {z | ψ i z = a}
  have hO : IsOpen O := isOpen_interior
  have hKO : K ⊆ O := hplateau i
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.1 (hnear O hO hKO)
  refine ⟨max (i + 1) j₀, ?_, ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)
  · exact hj₀ _ (le_max_right _ _)

private theorem exists_later_time_index {n : ℕ}
    (K : Set (PParabolic.Space n × ℝ))
    (K_m : ℕ → Set (PParabolic.Space n × ℝ))
    (tstar : ℝ) (eta : ℕ → ℝ) (i m : ℕ)
    (hnear : ∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
      ∀ᶠ j in atTop, K_m j ⊆ O)
    (hKcollar : ∀ j, K ⊆ interior (K_m j))
    (hKtime : ∀ z ∈ K, z.2 ≤ tstar)
    (heta : ∀ j, 0 < eta j) :
    ∃ j, i < j ∧ K_m j ⊆
      interior (K_m (i + 1)) ∩ {z | z.2 < tstar + eta (m + 1)} := by
  let T : Set (PParabolic.Space n × ℝ) := {z | z.2 < tstar + eta (m + 1)}
  have hT : IsOpen T := by
    change IsOpen ((fun z : PParabolic.Space n × ℝ => z.2) ⁻¹'
      Set.Iio (tstar + eta (m + 1)))
    exact continuous_snd.isOpen_preimage _ isOpen_Iio
  have hKT : K ⊆ T := by
    intro z hz
    exact lt_of_le_of_lt (hKtime z hz) (by linarith [heta (m + 1)])
  have hO : IsOpen (interior (K_m (i + 1)) ∩ T) :=
    isOpen_interior.inter hT
  have hKO : K ⊆ interior (K_m (i + 1)) ∩ T :=
    fun z hz => ⟨hKcollar (i + 1) hz, hKT hz⟩
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.1
    (hnear _ hO hKO)
  refine ⟨max (i + 1) j₀, ?_, ?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)
  · exact hj₀ _ (le_max_right _ _)

/-- For a compact subset of an open continuation neighborhood, one fixed family has common compact support and interlaced compact support collars. (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
theorem outer_obstacles {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (K U : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKU : K ⊆ U) (hU : IsOpen U)
    (hUD : U ⊆ PParabolic.GeneralReference.continuation D b)
    (a : ℝ) (ha : 0 < a) :
    ∃ (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (K_m : ℕ → Set (PParabolic.Space n × ℝ))
      (N : Set (PParabolic.Space n × ℝ)),
      IsCompact N ∧ N ⊆ U ∧
      N ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∀ m, Continuous (ψ m) ∧ HasCompactSupport (ψ m) ∧
        tsupport (ψ m) ⊆ N ∧ K_m m = tsupport (ψ m) ∧
        IsCompact (K_m m) ∧ K ⊆ interior (K_m m) ∧
        ∀ z, 0 ≤ ψ m z ∧ ψ m z ≤ a) ∧
      (∀ m, K_m (m + 1) ⊆ interior (K_m m)) ∧
      (⋂ m, K_m m) = K ∧
      (∀ m z, a * Set.indicator (K_m (m + 1)) (fun _ => (1 : ℝ)) z ≤ ψ m z ∧
        ψ m z ≤ a * Set.indicator (K_m m) (fun _ => (1 : ℝ)) z) ∧
      (∀ z, Antitone (fun m => ψ m z)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
        ∀ᶠ m in atTop, K_m m ⊆ O) ∧
      (∀ z, Tendsto (fun m => ψ m z) atTop
        (𝓝 (a * Set.indicator K (fun _ => (1 : ℝ)) z))) := by
  classical
  obtain ⟨φ, N₀, hN₀, hN₀U, hprops, hKφ, hanti, hstep, hnear, hlim⟩ :=
    PParabolic.GeneralReference.exists_smooth_outer_obstacles_within
      K U hK hU hKU a ha
  have hplateau (j : ℕ) : K ⊆ interior {z | φ j z = a} := (hprops j).2.2.2.1
  have hvalue (j : ℕ) (z : PParabolic.Space n × ℝ) :
      0 ≤ φ j z ∧ φ j z ≤ a := (hprops j).2.2.2.2 z
  have hplateauSupport (j : ℕ) : {z | φ j z = a} ⊆ tsupport (φ j) := by
    intro z hz
    change z ∈ closure (Function.support (φ j))
    apply subset_closure
    apply Function.mem_support.mpr
    rw [hz]
    exact ne_of_gt ha
  have hnext (i : ℕ) :
      ∃ j, i < j ∧ tsupport (φ j) ⊆ interior {z | φ i z = a} :=
    exists_later_plateau_index K φ a i hnear hplateau
  let idx : ℕ → ℕ := fun m => Nat.rec 0 (fun _ i => Classical.choose (hnext i)) m
  have hidxStep (m : ℕ) :
      idx m < idx (m + 1) ∧
        tsupport (φ (idx (m + 1))) ⊆ interior {z | φ (idx m) z = a} := by
    change idx m < Classical.choose (hnext (idx m)) ∧
      tsupport (φ (Classical.choose (hnext (idx m)))) ⊆
        interior {z | φ (idx m) z = a}
    exact Classical.choose_spec (hnext (idx m))
  have hidxMono : Monotone idx := by
    intro i j hij
    induction j with
    | zero =>
        have : i = 0 := Nat.eq_zero_of_le_zero hij
        subst i
        exact le_rfl
    | succ j ih =>
        by_cases h : i ≤ j
        · exact (ih h).trans (Nat.le_of_lt (hidxStep j).1)
        · have hi : i = j + 1 := by omega
          subst i
          exact le_rfl
  have hidxGe : ∀ m, m ≤ idx m := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hidxStep m).1)
  have hidxT : Tendsto idx atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro r
    filter_upwards [Filter.eventually_ge_atTop r] with m hm
    exact le_trans hm (hidxGe m)
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z => φ (idx m) z
  let K_m : ℕ → Set (PParabolic.Space n × ℝ) := fun m => tsupport (ψ m)
  have hprops' (m : ℕ) :
      Continuous (ψ m) ∧ HasCompactSupport (ψ m) ∧ tsupport (ψ m) ⊆ N₀ ∧
        K_m m = tsupport (ψ m) ∧ IsCompact (K_m m) ∧
        K ⊆ interior (K_m m) ∧ ∀ z, 0 ≤ ψ m z ∧ ψ m z ≤ a := by
    have hp := hprops (idx m)
    have hKinterior : K ⊆ interior (tsupport (φ (idx m))) :=
      (hplateau (idx m)).trans (interior_mono (hplateauSupport (idx m)))
    refine ⟨hp.1.continuous, hp.2.1, hp.2.2.1, rfl, hp.2.1, hKinterior, ?_⟩
    exact hvalue (idx m)
  have hcollarStep (m : ℕ) : K_m (m + 1) ⊆ interior (K_m m) := by
    change tsupport (φ (idx (m + 1))) ⊆ interior (tsupport (φ (idx m)))
    exact (hidxStep m).2.trans (interior_mono (hplateauSupport (idx m)))
  have hnear' (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O)
      (hKO : K ⊆ O) : ∀ᶠ m in atTop, K_m m ⊆ O := by
    exact hidxT.eventually (hnear O hO hKO)
  have hinter (z : PParabolic.Space n × ℝ) :
      z ∈ (⋂ m, K_m m) ↔ z ∈ K := by
    simp only [Set.mem_iInter]
    constructor
    · intro hz
      by_contra hzk
      let O : Set (PParabolic.Space n × ℝ) := {y | y ≠ z}
      have hO : IsOpen O := by
        change IsOpen ({z}ᶜ)
        exact isOpen_compl_iff.mpr isClosed_singleton
      have hKO : K ⊆ O := by
        intro y hy
        change y ≠ z
        intro hyz
        exact hzk (hyz ▸ hy)
      obtain ⟨m, hm⟩ := (hnear' O hO hKO).exists
      have hzm : z ∈ K_m m := hz m
      exact (show z ∈ O from hm hzm) rfl
    · intro hz m
      exact hKφ (idx m) hz
  have hlimit (z : PParabolic.Space n × ℝ) :
      Tendsto (fun m => ψ m z) atTop
        (𝓝 (a * Set.indicator K (fun _ => (1 : ℝ)) z)) := by
    change Tendsto (fun m => φ (idx m) z) atTop _
    exact (hlim z).comp hidxT
  have hanti' (z : PParabolic.Space n × ℝ) : Antitone (fun m => ψ m z) := by
    intro i j hij
    exact hanti z (hidxMono hij)
  have hplateauStep (m : ℕ) (z : PParabolic.Space n × ℝ)
      (hz : z ∈ K_m (m + 1)) : ψ m z = a := by
    have hz' : z ∈ interior {y | φ (idx m) y = a} := (hidxStep m).2 hz
    have hzset : z ∈ {y | φ (idx m) y = a} := interior_subset hz'
    exact hzset
  have hsandwich (m : ℕ) (z : PParabolic.Space n × ℝ) :
      a * Set.indicator (K_m (m + 1)) (fun _ => (1 : ℝ)) z ≤ ψ m z ∧
        ψ m z ≤ a * Set.indicator (K_m m) (fun _ => (1 : ℝ)) z := by
    constructor
    · by_cases hz : z ∈ K_m (m + 1)
      · rw [Set.indicator_of_mem hz, hplateauStep m z hz]
        exact le_of_eq (mul_one a)
      · rw [Set.indicator_of_notMem hz]
        simpa only [mul_zero] using ((hprops' m).2.2.2.2.2.2 z).1
    · by_cases hz : z ∈ K_m m
      · rw [Set.indicator_of_mem hz]
        simpa only [mul_one] using ((hprops' m).2.2.2.2.2.2 z).2
      · rw [Set.indicator_of_notMem hz]
        have hzero : ψ m z = 0 := image_eq_zero_of_notMem_tsupport hz
        rw [hzero]
        simp only [mul_zero, le_rfl]
  refine ⟨ψ, K_m, N₀, hN₀, hN₀U, hN₀U.trans hUD, ?_, hcollarStep, ?_, ?_, hanti', ?_, hlimit⟩
  · exact hprops'
  · apply Set.ext
    intro z
    exact hinter z
  · intro m z
    exact hsandwich m z
  · exact hnear'

/-- The strict-before-`T` form of `outer_obstacles`. Compactness of the common support inside the prescribed open time collar preserves a source-free margin. (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
theorem outer_obstacles_before {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b T : ℝ)
    (K U : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKU : K ⊆ U) (hU : IsOpen U)
    (hUD : U ⊆ PParabolic.GeneralReference.continuation D b)
    (hKT : ∀ z ∈ K, z.2 < T) (a : ℝ) (ha : 0 < a) :
    ∃ (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (K_m : ℕ → Set (PParabolic.Space n × ℝ))
      (N : Set (PParabolic.Space n × ℝ)),
      IsCompact N ∧ N ⊆ U ∧
      N ⊆ PParabolic.GeneralReference.continuation D b ∧
      N ⊆ {z | z.2 < T} ∧
      (∀ m, Continuous (ψ m) ∧ HasCompactSupport (ψ m) ∧
        tsupport (ψ m) ⊆ N ∧ K_m m = tsupport (ψ m) ∧
        IsCompact (K_m m) ∧ K ⊆ interior (K_m m) ∧
        ∀ z, 0 ≤ ψ m z ∧ ψ m z ≤ a) ∧
      (∀ m, K_m (m + 1) ⊆ interior (K_m m)) ∧
      (⋂ m, K_m m) = K ∧
      (∀ m z, a * Set.indicator (K_m (m + 1)) (fun _ => (1 : ℝ)) z ≤ ψ m z ∧
        ψ m z ≤ a * Set.indicator (K_m m) (fun _ => (1 : ℝ)) z) ∧
      (∀ z, Antitone (fun m => ψ m z)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
        ∀ᶠ m in atTop, K_m m ⊆ O) ∧
      (∀ z, Tendsto (fun m => ψ m z) atTop
        (𝓝 (a * Set.indicator K (fun _ => (1 : ℝ)) z))) := by
  classical
  let V : Set (PParabolic.Space n × ℝ) := U ∩ {z | z.2 < T}
  have hV : IsOpen V := by
    apply hU.inter
    change IsOpen ((fun z : PParabolic.Space n × ℝ => z.2) ⁻¹' Set.Iio T)
    exact continuous_snd.isOpen_preimage _ isOpen_Iio
  have hKV : K ⊆ V := by
    intro z hz
    exact ⟨hKU hz, hKT z hz⟩
  have hVD : V ⊆ PParabolic.GeneralReference.continuation D b :=
    fun z hz => hUD hz.1
  obtain ⟨ψ, K_m, N, hN, hNV, hND, hprops, hstep, hinter, hsandwich,
      hanti, hnear, hlimit⟩ :=
    outer_obstacles D b K V hK hKV hV hVD a ha
  refine ⟨ψ, K_m, N, hN, ?_, hND, ?_, hprops, hstep, hinter, hsandwich,
    hanti, hnear, hlimit⟩
  · exact hNV.trans inter_subset_left
  · exact fun z hz => (hNV hz).2

/-- The added-support refinement of `outer_obstacles`. If the compact set ends by `tstar`, the same obstacle family has nested compact collars inside shrinking later-time slabs. (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
theorem outer_obstacles_time {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (K U : Set (PParabolic.Space n × ℝ)) (hK : IsCompact K)
    (hKU : K ⊆ U) (hU : IsOpen U)
    (hUD : U ⊆ PParabolic.GeneralReference.continuation D b)
    (a : ℝ) (ha : 0 < a) (tstar : ℝ)
    (hKtime : ∀ z ∈ K, z.2 ≤ tstar) :
    ∃ (ψ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (K_m : ℕ → Set (PParabolic.Space n × ℝ))
      (N : Set (PParabolic.Space n × ℝ)) (eta : ℕ → ℝ),
      IsCompact N ∧ N ⊆ U ∧
      N ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∀ m, Continuous (ψ m) ∧ HasCompactSupport (ψ m) ∧
        tsupport (ψ m) ⊆ N ∧ K_m m = tsupport (ψ m) ∧
        IsCompact (K_m m) ∧ K ⊆ interior (K_m m) ∧
        ∀ z, 0 ≤ ψ m z ∧ ψ m z ≤ a) ∧
      (∀ m, K_m (m + 1) ⊆ interior (K_m m)) ∧
      (⋂ m, K_m m) = K ∧
      (∀ m z, a * Set.indicator (K_m (m + 1)) (fun _ => (1 : ℝ)) z ≤ ψ m z ∧
        ψ m z ≤ a * Set.indicator (K_m m) (fun _ => (1 : ℝ)) z) ∧
      (∀ z, Antitone (fun m => ψ m z)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
        ∀ᶠ m in atTop, K_m m ⊆ O) ∧
      (∀ z, Tendsto (fun m => ψ m z) atTop
        (𝓝 (a * Set.indicator K (fun _ => (1 : ℝ)) z))) ∧
      (∀ m, 0 < eta m ∧ K_m m ⊆ {z | z.2 < tstar + eta m}) ∧
      Antitone eta ∧ Tendsto eta atTop (𝓝 0) := by
  classical
  obtain ⟨ψ₀, K₀, N₀, hN₀, hN₀U, hN₀D, hprops₀, hstep₀, hinter₀,
      hsand₀, hanti₀, hnear₀, hlim₀⟩ :=
    outer_obstacles D b K U hK hKU hU hUD a ha
  let eta : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have heta (m : ℕ) : 0 < eta m := by
    dsimp [eta]
    positivity
  have hetaAnti : Antitone eta := by
    intro i j hij
    dsimp [eta]
    apply one_div_le_one_div_of_le
    · positivity
    · exact_mod_cast Nat.add_le_add_right hij 1
  have hetaT : Tendsto eta atTop (𝓝 0) := by
    simpa only [eta] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hstartEvent : ∀ᶠ j in atTop,
      K₀ j ⊆ {z | z.2 < tstar + eta 0} := by
    apply hnear₀ _
    · change IsOpen ((fun z : PParabolic.Space n × ℝ => z.2) ⁻¹'
        Set.Iio (tstar + eta 0))
      exact continuous_snd.isOpen_preimage _ isOpen_Iio
    · intro z hz
      have heq : eta 0 = 1 := by simp [eta]
      rw [heq]
      exact lt_of_le_of_lt (hKtime z hz) (by linarith)
  obtain ⟨j₀, hj₀⟩ := Filter.eventually_atTop.1 hstartEvent
  have hstart : ∃ j, K₀ j ⊆ {z | z.2 < tstar + eta 0} :=
    ⟨j₀, hj₀ j₀ le_rfl⟩
  have hnext (i m : ℕ) :
      ∃ j, i < j ∧ K₀ j ⊆
        interior (K₀ (i + 1)) ∩ {z | z.2 < tstar + eta (m + 1)} := by
    exact exists_later_time_index K K₀ tstar eta i m hnear₀
      (fun k => (hprops₀ k).2.2.2.2.2.1) hKtime heta
  let idx : ℕ → ℕ := fun m => Nat.rec (Classical.choose hstart)
    (fun m i => Classical.choose (hnext i m)) m
  have hidxStart : K₀ (idx 0) ⊆ {z | z.2 < tstar + eta 0} := by
    change K₀ (Classical.choose hstart) ⊆ _
    exact Classical.choose_spec hstart
  have hidxStep (m : ℕ) :
      idx m < idx (m + 1) ∧ K₀ (idx (m + 1)) ⊆
        interior (K₀ (idx m + 1)) ∩ {z | z.2 < tstar + eta (m + 1)} := by
    change idx m < Classical.choose (hnext (idx m) m) ∧
      K₀ (Classical.choose (hnext (idx m) m)) ⊆
        interior (K₀ (idx m + 1)) ∩ {z | z.2 < tstar + eta (m + 1)}
    exact Classical.choose_spec (hnext (idx m) m)
  have hidxMono : Monotone idx := by
    intro i j hij
    induction j with
    | zero =>
        have : i = 0 := Nat.eq_zero_of_le_zero hij
        subst i
        exact le_rfl
    | succ j ih =>
        by_cases h : i ≤ j
        · exact (ih h).trans (Nat.le_of_lt (hidxStep j).1)
        · have hi : i = j + 1 := by omega
          subst i
          exact le_rfl
  have hidxGe : ∀ m, m ≤ idx m := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hidxStep m).1)
  have hidxT : Tendsto idx atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro r
    filter_upwards [Filter.eventually_ge_atTop r] with m hm
    exact le_trans hm (hidxGe m)
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z => ψ₀ (idx m) z
  let K_m : ℕ → Set (PParabolic.Space n × ℝ) := fun m => K₀ (idx m)
  have hprops (m : ℕ) :
      Continuous (ψ m) ∧ HasCompactSupport (ψ m) ∧ tsupport (ψ m) ⊆ N₀ ∧
        K_m m = tsupport (ψ m) ∧ IsCompact (K_m m) ∧
        K ⊆ interior (K_m m) ∧ ∀ z, 0 ≤ ψ m z ∧ ψ m z ≤ a := by
    have hp := hprops₀ (idx m)
    refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2.1,
      hp.2.2.2.2.2.1, ?_⟩
    · exact hp.2.2.2.1
    · simpa [ψ] using hp.2.2.2.2.2.2
  have hcollarStep (m : ℕ) : K_m (m + 1) ⊆ interior (K_m m) := by
    change K₀ (idx (m + 1)) ⊆ interior (K₀ (idx m))
    have hsource : K₀ (idx (m + 1)) ⊆
        interior (K₀ (idx m + 1)) := by
      intro z hz
      exact ((hidxStep m).2 hz).1
    have hbase : K₀ (idx m + 1) ⊆ interior (K₀ (idx m)) := hstep₀ (idx m)
    exact hsource.trans (interior_mono (hbase.trans interior_subset))
  have hnear (O : Set (PParabolic.Space n × ℝ)) (hO : IsOpen O)
      (hKO : K ⊆ O) : ∀ᶠ m in atTop, K_m m ⊆ O := by
    exact hidxT.eventually (hnear₀ O hO hKO)
  have hinter (z : PParabolic.Space n × ℝ) : z ∈ (⋂ m, K_m m) ↔ z ∈ K := by
    simp only [Set.mem_iInter]
    constructor
    · intro hz
      by_contra hzk
      let O : Set (PParabolic.Space n × ℝ) := {y | y ≠ z}
      have hO : IsOpen O := by
        change IsOpen ({z}ᶜ)
        exact isOpen_compl_iff.mpr isClosed_singleton
      have hKO : K ⊆ O := by
        intro y hy
        change y ≠ z
        intro hyz
        exact hzk (hyz ▸ hy)
      obtain ⟨m, hm⟩ := (hnear O hO hKO).exists
      exact (show z ∈ O from hm (hz m)) rfl
    · intro hz m
      exact ((hprops₀ (idx m)).2.2.2.2.2.1.trans interior_subset) hz
  have hanti (z : PParabolic.Space n × ℝ) : Antitone (fun m => ψ m z) := by
    intro i j hij
    exact hanti₀ z (hidxMono hij)
  have hlimit (z : PParabolic.Space n × ℝ) :
      Tendsto (fun m => ψ m z) atTop
        (𝓝 (a * Set.indicator K (fun _ => (1 : ℝ)) z)) := by
    change Tendsto (fun m => ψ₀ (idx m) z) atTop _
    exact (hlim₀ z).comp hidxT
  have htime (m : ℕ) : K_m m ⊆ {z | z.2 < tstar + eta m} := by
    change K₀ (idx m) ⊆ {z | z.2 < tstar + eta m}
    cases m with
    | zero => exact hidxStart
    | succ m =>
        intro z hz
        exact ((hidxStep m).2 hz).2
  have hsandwich (m : ℕ) (z : PParabolic.Space n × ℝ) :
      a * Set.indicator (K_m (m + 1)) (fun _ => (1 : ℝ)) z ≤ ψ m z ∧
        ψ m z ≤ a * Set.indicator (K_m m) (fun _ => (1 : ℝ)) z := by
    constructor
    · by_cases hz : z ∈ K_m (m + 1)
      · have hzold : z ∈ K₀ (idx m + 1) :=
          interior_subset ((hidxStep m).2 hz).1
        have hplateau : ψ m z = a := by
          have hbase := hsand₀ (idx m) z
          have hle := hbase.1
          rw [Set.indicator_of_mem hzold] at hle
          have hbound := (hprops₀ (idx m)).2.2.2.2.2.2 z
          dsimp [ψ]
          exact le_antisymm hbound.2 (by simpa using hle)
        rw [Set.indicator_of_mem hz, hplateau]
        exact le_of_eq (mul_one a)
      · rw [Set.indicator_of_notMem hz]
        simpa only [mul_zero] using (hprops m).2.2.2.2.2.2 z |>.1
    · by_cases hz : z ∈ K_m m
      · rw [Set.indicator_of_mem hz]
        simpa only [mul_one] using (hprops m).2.2.2.2.2.2 z |>.2
      · rw [Set.indicator_of_notMem hz]
        have hz' : z ∉ tsupport (ψ m) := by
          simpa only [K_m, ψ, hprops m |>.2.2.2.1] using hz
        have hzero : ψ m z = 0 := image_eq_zero_of_notMem_tsupport hz'
        rw [hzero]
        simp only [mul_zero, le_rfl]
  refine ⟨ψ, K_m, N₀, eta, hN₀, hN₀U, hN₀D, hprops, hcollarStep, ?_, ?_, hanti,
    hnear, ?_, ?_, hetaAnti, hetaT⟩
  · apply Set.ext
    intro z
    exact hinter z
  · intro m z
    exact hsandwich m z
  · intro z
    exact hlimit z
  · intro m
    exact ⟨heta m, htime m⟩

/-- The retained and added obstacle sequences are chosen once, and their union approximations are their pointwise maxima. (manuscript, `thm:removal`) (arXiv:2610.26466v1, `lem:capacity-time-slice`) -/
theorem outer_obstacles_pair {n : ℕ}
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (K F U : Set (PParabolic.Space n × ℝ))
    (hK : IsCompact K) (hF : IsCompact F)
    (hKU : K ⊆ U) (hFU : F ⊆ U) (hU : IsOpen U)
    (hUD : U ⊆ PParabolic.GeneralReference.continuation D b)
    (a : ℝ) (ha : 0 < a) (tstar : ℝ)
    (hFtime : ∀ z ∈ F, z.2 ≤ tstar) :
    ∃ (ψ φ ξ : ℕ → PParabolic.Space n × ℝ → ℝ)
      (K_m F_m : ℕ → Set (PParabolic.Space n × ℝ))
      (N : Set (PParabolic.Space n × ℝ)) (eta : ℕ → ℝ),
      IsCompact N ∧ N ⊆ U ∧
      N ⊆ PParabolic.GeneralReference.continuation D b ∧
      (∀ m, Continuous (ψ m) ∧ HasCompactSupport (ψ m) ∧
        tsupport (ψ m) ⊆ N ∧ K_m m = tsupport (ψ m) ∧
        IsCompact (K_m m) ∧ K ⊆ interior (K_m m) ∧
        ∀ z, 0 ≤ ψ m z ∧ ψ m z ≤ a) ∧
      (∀ m, K_m (m + 1) ⊆ interior (K_m m)) ∧
      (⋂ m, K_m m) = K ∧
      (∀ m z, a * Set.indicator (K_m (m + 1)) (fun _ => (1 : ℝ)) z ≤ ψ m z ∧
        ψ m z ≤ a * Set.indicator (K_m m) (fun _ => (1 : ℝ)) z) ∧
      (∀ z, Antitone (fun m => ψ m z)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → K ⊆ O →
        ∀ᶠ m in atTop, K_m m ⊆ O) ∧
      (∀ z, Tendsto (fun m => ψ m z) atTop
        (𝓝 (a * Set.indicator K (fun _ => (1 : ℝ)) z))) ∧
      (∀ m, Continuous (φ m) ∧ HasCompactSupport (φ m) ∧
        tsupport (φ m) ⊆ N ∧ F_m m = tsupport (φ m) ∧
        IsCompact (F_m m) ∧ F ⊆ interior (F_m m) ∧
        ∀ z, 0 ≤ φ m z ∧ φ m z ≤ a) ∧
      (∀ m, F_m (m + 1) ⊆ interior (F_m m)) ∧
      (⋂ m, F_m m) = F ∧
      (∀ m z, a * Set.indicator (F_m (m + 1)) (fun _ => (1 : ℝ)) z ≤ φ m z ∧
        φ m z ≤ a * Set.indicator (F_m m) (fun _ => (1 : ℝ)) z) ∧
      (∀ z, Antitone (fun m => φ m z)) ∧
      (∀ O : Set (PParabolic.Space n × ℝ), IsOpen O → F ⊆ O →
        ∀ᶠ m in atTop, F_m m ⊆ O) ∧
      (∀ z, Tendsto (fun m => φ m z) atTop
        (𝓝 (a * Set.indicator F (fun _ => (1 : ℝ)) z))) ∧
      (∀ m, 0 < eta m ∧ F_m m ⊆ {z | z.2 < tstar + eta m}) ∧
      Antitone eta ∧ Tendsto eta atTop (𝓝 0) ∧
      (∀ m z, ξ m z = max (ψ m z) (φ m z)) ∧
      (∀ m, Continuous (ξ m) ∧ HasCompactSupport (ξ m) ∧
        tsupport (ξ m) ⊆ N ∧ ∀ z, 0 ≤ ξ m z ∧ ξ m z ≤ a) ∧
      (∀ z, Tendsto (fun m => ξ m z) atTop
        (𝓝 (a * Set.indicator (K ∪ F) (fun _ => (1 : ℝ)) z))) := by
  classical
  obtain ⟨ψ₀, K₀, N₀, hN₀, hN₀U, hN₀D, hprops₀, hstep₀, hinter₀,
      hsand₀, hanti₀, hnear₀, hlim₀⟩ :=
    outer_obstacles D b K U hK hKU hU hUD a ha
  obtain ⟨φ₀, F₀, N₁, eta, hN₁, hN₁U, hN₁D, hprops₁, hstep₁, hinter₁,
      hsand₁, hanti₁, hnear₁, hlim₁, htime₁, hetaAnti, hetaT⟩ :=
    outer_obstacles_time D b F U hF hFU hU hUD a ha tstar hFtime
  let N : Set (PParabolic.Space n × ℝ) := N₀ ∪ N₁
  let ψ : ℕ → PParabolic.Space n × ℝ → ℝ := ψ₀
  let φ : ℕ → PParabolic.Space n × ℝ → ℝ := φ₀
  let ξ : ℕ → PParabolic.Space n × ℝ → ℝ := fun m z => max (ψ m z) (φ m z)
  let K_m : ℕ → Set (PParabolic.Space n × ℝ) := K₀
  let F_m : ℕ → Set (PParabolic.Space n × ℝ) := F₀
  have hN : IsCompact N := by
    exact (hN₀.union hN₁)
  have hNU : N ⊆ U := union_subset hN₀U hN₁U
  have hND : N ⊆ PParabolic.GeneralReference.continuation D b :=
    union_subset hN₀D hN₁D
  have hpropsK (m : ℕ) :
      Continuous (ψ m) ∧ HasCompactSupport (ψ m) ∧ tsupport (ψ m) ⊆ N ∧
        K_m m = tsupport (ψ m) ∧ IsCompact (K_m m) ∧
        K ⊆ interior (K_m m) ∧ ∀ z, 0 ≤ ψ m z ∧ ψ m z ≤ a := by
    have hp := hprops₀ m
    refine ⟨hp.1, hp.2.1, ?_, hp.2.2.2.1, hp.2.2.2.2.1,
      hp.2.2.2.2.2.1, ?_⟩
    · exact hp.2.2.1.trans (subset_union_left)
    · simpa [ψ] using hp.2.2.2.2.2.2
  have hpropsF (m : ℕ) :
      Continuous (φ m) ∧ HasCompactSupport (φ m) ∧ tsupport (φ m) ⊆ N ∧
        F_m m = tsupport (φ m) ∧ IsCompact (F_m m) ∧
        F ⊆ interior (F_m m) ∧ ∀ z, 0 ≤ φ m z ∧ φ m z ≤ a := by
    have hp := hprops₁ m
    refine ⟨hp.1, hp.2.1, ?_, hp.2.2.2.1, hp.2.2.2.2.1,
      hp.2.2.2.2.2.1, ?_⟩
    · exact hp.2.2.1.trans subset_union_right
    · simpa [φ] using hp.2.2.2.2.2.2
  have hxiProps (m : ℕ) :
      Continuous (ξ m) ∧ HasCompactSupport (ξ m) ∧ tsupport (ξ m) ⊆ N ∧
        ∀ z, 0 ≤ ξ m z ∧ ξ m z ≤ a := by
    have hsupport : tsupport (ξ m) ⊆ tsupport (ψ m) ∪ tsupport (φ m) := by
      change tsupport (fun z => max (ψ m z) (φ m z)) ⊆ _
      exact tsupport_binop_subset max (max_self 0) _ _
    have hsupportN : tsupport (ξ m) ⊆ N :=
      hsupport.trans (union_subset (hpropsK m).2.2.1 (hpropsF m).2.2.1)
    refine ⟨(hpropsK m).1.max (hpropsF m).1, ?_, hsupportN, ?_⟩
    · exact hN.of_isClosed_subset (isClosed_tsupport _) hsupportN
    · intro z
      constructor
      · exact le_trans ((hpropsK m).2.2.2.2.2.2 z).1 (le_max_left _ _)
      · exact max_le ((hpropsK m).2.2.2.2.2.2 z).2
          ((hpropsF m).2.2.2.2.2.2 z).2
  have hxiLimit (z : PParabolic.Space n × ℝ) :
      Tendsto (fun m => ξ m z) atTop
        (𝓝 (a * Set.indicator (K ∪ F) (fun _ => (1 : ℝ)) z)) := by
    have hmax := (hlim₀ z).max (hlim₁ z)
    have hlimMax : Tendsto (fun m => max (ψ₀ m z) (φ₀ m z)) atTop
        (𝓝 (max (a * Set.indicator K (fun _ => (1 : ℝ)) z)
          (a * Set.indicator F (fun _ => (1 : ℝ)) z))) := by
      simpa [ψ, φ] using hmax
    have htarget : max (a * Set.indicator K (fun _ => (1 : ℝ)) z)
        (a * Set.indicator F (fun _ => (1 : ℝ)) z) =
          a * Set.indicator (K ∪ F) (fun _ => (1 : ℝ)) z := by
      by_cases hKz : z ∈ K <;> by_cases hFz : z ∈ F <;>
        simp [Set.indicator, hKz, hFz, ha.le]
    exact htarget ▸ hlimMax
  refine ⟨ψ, φ, ξ, K_m, F_m, N, eta, hN, hNU, hND, hpropsK, hstep₀,
    hinter₀, ?_, hanti₀, hnear₀, ?_, hpropsF, hstep₁, hinter₁, ?_, hanti₁,
    hnear₁, ?_, htime₁, hetaAnti, hetaT, ?_, hxiProps, hxiLimit⟩
  · intro m z
    exact hsand₀ m z
  · intro z
    exact hlim₀ z
  · intro m z
    exact hsand₁ m z
  · intro z
    exact hlim₁ z
  · intro m z
    rfl

end PParabolic.Internal.TierC.CapacityAddedTimeSlice
