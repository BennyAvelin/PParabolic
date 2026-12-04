/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.Geometry.NestedSpaceTimeBoxes
public import PParabolic.GeneralReference.ReferenceDomain
public import PParabolic.GeneralReference.Continuation
public import PParabolic.GeneralReference.ObstacleDatum
public import PParabolic.Supersolutions.Classes
import PParabolic.GeneralReference.Obstacle.Balayage.BalayageContinuousOn.ContactSandwich
import Mathlib.Tactic

/-! The finite-box assembly of the uniform contact estimate for balayage continuity. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric
open scoped Topology

namespace PParabolic.Internal.TierC.BalayageContinuousOn

private theorem isOpen_openSpaceTimeBox {n : ℕ} (z : PParabolic.Analysis.Internal.Comparison.SpaceTime n) (r : ℝ) :
    IsOpen (PParabolic.Analysis.Internal.Comparison.openSpaceTimeBox z r) := by
  change IsOpen
    (PParabolic.Analysis.Comparison.spatialBox (fun i => z.1 i - r) (fun i => z.1 i + r) ×ˢ
      Ioo (z.2 - r) (z.2 + r))
  exact (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen _ _).prod isOpen_Ioo

private theorem isClosed_innerClosedSpaceTimeBox {n : ℕ} (z : PParabolic.Analysis.Internal.Comparison.SpaceTime n) (q : ℝ) :
    IsClosed (PParabolic.Analysis.Internal.Comparison.innerClosedSpaceTimeBox z q) := by
  have hEq : PParabolic.Analysis.Internal.Comparison.innerClosedSpaceTimeBox z q =
      (⋂ i : Fin n, {w : PParabolic.Analysis.Internal.Comparison.SpaceTime n |
        z.1 i - q ≤ w.1 i ∧ w.1 i ≤ z.1 i + q}) ∩
        {w : PParabolic.Analysis.Internal.Comparison.SpaceTime n | z.2 - q ≤ w.2 ∧ w.2 ≤ z.2 + q} := by
    ext w
    simp [PParabolic.Analysis.Internal.Comparison.innerClosedSpaceTimeBox]
  rw [hEq]
  have hspace : IsClosed (⋂ i : Fin n, {w : PParabolic.Analysis.Internal.Comparison.SpaceTime n |
      z.1 i - q ≤ w.1 i ∧ w.1 i ≤ z.1 i + q}) :=
    isClosed_iInter fun i =>
      isClosed_Icc.preimage ((continuous_apply i).comp continuous_fst)
  have htime : IsClosed {w : PParabolic.Analysis.Internal.Comparison.SpaceTime n |
      z.2 - q ≤ w.2 ∧ w.2 ≤ z.2 + q} :=
    isClosed_Icc.preimage continuous_snd
  exact hspace.inter htime

private theorem isCompact_innerClosedSpaceTimeBox {n : ℕ} (z : PParabolic.Analysis.Internal.Comparison.SpaceTime n) {q : ℝ}
    (hq : 0 < q) : IsCompact (PParabolic.Analysis.Internal.Comparison.innerClosedSpaceTimeBox z q) := by
  apply (isCompact_closedBall z q).of_isClosed_subset (isClosed_innerClosedSpaceTimeBox z q)
  intro w hw
  change (∀ i, z.1 i - q ≤ w.1 i ∧ w.1 i ≤ z.1 i + q) ∧
    z.2 - q ≤ w.2 ∧ w.2 ≤ z.2 + q at hw
  simp only [Metric.mem_closedBall, dist_comm]
  rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq]
  apply max_le
  · apply (pi_norm_le_iff_of_nonneg hq.le).2
    intro i
    rw [Real.norm_eq_abs]
    have habs : |z.1 i - w.1 i| ≤ q := by
      rw [abs_le]
      exact ⟨by linarith [(hw.1 i).2], by linarith [(hw.1 i).1]⟩
    simpa only [Pi.sub_apply] using habs
  · rw [abs_le]
    exact ⟨by linarith [hw.2.2], by linarith [hw.2.1]⟩

private theorem mem_innerClosedSpaceTimeBox_of_euclideanSpaceTimeDistance_lt {n : ℕ}
    {c y : PParabolic.Analysis.Internal.Comparison.SpaceTime n} {q : ℝ}
    (hcy : PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance c y < q) : y ∈ PParabolic.Analysis.Internal.Comparison.innerClosedSpaceTimeBox c q := by
  have hprod : dist c y < q :=
    (PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance_le_and_ge c y).1.trans_lt hcy
  rw [Prod.dist_eq, dist_eq_norm, Real.dist_eq] at hprod
  have hsp : ‖c.1 - y.1‖ < q := (le_max_left _ _).trans_lt hprod
  have htime : |c.2 - y.2| < q := (le_max_right _ _).trans_lt hprod
  change (∀ i, c.1 i - q ≤ y.1 i ∧ y.1 i ≤ c.1 i + q) ∧
    c.2 - q ≤ y.2 ∧ y.2 ≤ c.2 + q
  constructor
  · intro i
    have hcoord : |c.1 i - y.1 i| < q := by
      have hnorm := norm_le_pi_norm (c.1 - y.1) i
      have hi : ‖(c.1 - y.1) i‖ < q := lt_of_le_of_lt hnorm hsp
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using hi
    rw [abs_lt] at hcoord
    exact ⟨by linarith [hcoord.2], by linarith [hcoord.1]⟩
  · rw [abs_lt] at htime
    exact ⟨by linarith [htime.2], by linarith [htime.1]⟩

private theorem euclideanSpaceTimeDistance_lt_of_mem_spaceTimeBall {n : ℕ}
    (c z : PParabolic.Analysis.Internal.Comparison.SpaceTime n) {r : ℝ}
    (hz : z ∈ PParabolic.Analysis.Internal.Comparison.spaceTimeBall c r) :
    PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance c z < r := by
  rw [PParabolic.Analysis.Internal.Comparison.spaceTimeBall_eq_preimage] at hz
  change dist
    (PParabolic.Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n z)
    (PParabolic.Analysis.Internal.Comparison.spaceTimeEuclideanHomeomorph n c) < r at hz
  simpa only [PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance, dist_comm] using hz

private theorem exists_pos_common_lower_bound {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℝ) (hf : ∀ x ∈ s, 0 < f x) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ s, d ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert x s hx ih =>
      have hfx : 0 < f x := hf x (Finset.mem_insert_self x s)
      have hfs : ∀ y ∈ s, 0 < f y := fun y hy =>
        hf y (Finset.mem_insert_of_mem hy)
      obtain ⟨d, hd, hle⟩ := ih hfs
      refine ⟨min (f x) d, lt_min hfx hd, ?_⟩
      intro y hy
      simp only [Finset.mem_insert] at hy
      rcases hy with rfl | hy
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hle y hy)

private theorem obstacle_oscillation_mono {n : ℕ}
    (ψ : PParabolic.Analysis.Internal.Comparison.SpaceTime n → ℝ) (a : ℝ) (hψlo : ∀ z, 0 ≤ ψ z)
    (hψhi : ∀ z, ψ z ≤ a) {A B : Set (PParabolic.Analysis.Internal.Comparison.SpaceTime n)}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : A ⊆ B) :
    sSup (ψ '' A) - sInf (ψ '' A) ≤ sSup (ψ '' B) - sInf (ψ '' B) := by
  have hvalsA : (ψ '' A).Nonempty := hA.image ψ
  have hvalsB : (ψ '' B).Nonempty := hB.image ψ
  have hAupper : BddAbove (ψ '' A) := ⟨a, by
    rintro v ⟨z, hz, rfl⟩
    exact hψhi z⟩
  have hAlower : BddBelow (ψ '' A) := ⟨0, by
    rintro v ⟨z, hz, rfl⟩
    exact hψlo z⟩
  have hBupper : BddAbove (ψ '' B) := ⟨a, by
    rintro v ⟨z, hz, rfl⟩
    exact hψhi z⟩
  have hBlower : BddBelow (ψ '' B) := ⟨0, by
    rintro v ⟨z, hz, rfl⟩
    exact hψlo z⟩
  have hsup : sSup (ψ '' A) ≤ sSup (ψ '' B) := by
    apply csSup_le hvalsA
    rintro v ⟨z, hz, rfl⟩
    exact le_csSup hBupper ⟨z, hAB hz, rfl⟩
  have hinf : sInf (ψ '' B) ≤ sInf (ψ '' A) := by
    apply le_csInf hvalsA
    rintro v ⟨z, hz, rfl⟩
    exact csInf_le hBlower ⟨z, hAB hz, rfl⟩
  linarith

/-- For each prescribed scale choose one radius from the finite family of actual
box moduli, uniformly before choosing the continuous obstacle and its
characterized envelope. -/
theorem contact_uniform_single_scale_estimate {n : ℕ}
    (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val)
    (D : PParabolic.GeneralReference.ReferenceDomain n) (b : ℝ)
    (K₀ : Set (PParabolic.Analysis.Internal.Comparison.SpaceTime n))
    (G : PParabolic.Analysis.Internal.Comparison.NestedSpaceTimeBoxCover
      (PParabolic.GeneralReference.continuation D b) K₀)
    (a : ℝ) (ha : 0 ≤ a) (j : ℕ) :
    ∃ d : ℝ, 0 < d ∧ d ≤ G.q j / 2 ∧
      ∀ (ψ : PParabolic.GeneralReference.ObstacleDatum D b),
        Continuous ψ.function →
        (∀ z, ψ.function z ≤ a) →
        ∀ U : PParabolic.Analysis.Internal.Comparison.SpaceTime n → ℝ,
          PParabolic.IsSuperparabolic p
            (PParabolic.GeneralReference.continuation D b)
            (fun z => (U z : EReal)) →
          (∀ z ∈ PParabolic.GeneralReference.continuation D b,
            0 ≤ U z ∧ U z ≤ a) →
          (∀ z ∈ PParabolic.GeneralReference.continuation D b,
            (U z : EReal) =
              PParabolic.Analysis.Comparison.lowerRegularization
                (PParabolic.GeneralReference.continuation D b)
                (PParabolic.Supersolutions.Comparison.pointwiseReduction p
                  (PParabolic.GeneralReference.continuation D b) ψ.function) z) →
          ∀ z ∈ K₀, ∀ y,
            PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance y z < d →
              U y - U z ≤
                (sSup (ψ.function ''
                    PParabolic.Analysis.Internal.Comparison.euclideanClosedSpaceTimeBall z
                      (G.rho j)) -
                  sInf (ψ.function ''
                    PParabolic.Analysis.Internal.Comparison.euclideanClosedSpaceTimeBall z
                      (G.rho j))) +
                2 ^ (-(j : ℤ)) := by
  classical
  let Ω := PParabolic.GeneralReference.continuation D b
  have hΩ : IsOpen Ω := D.geometry.1.prod isOpen_Ioi
  let q := G.q j
  have hq : 0 < q := G.q_pos j
  by_cases hK₀ne : K₀.Nonempty
  · have hcenters : (G.centers j).Nonempty := by
      obtain ⟨z, hz⟩ := hK₀ne
      have hzcover := G.cover j hz
      simp only [mem_iUnion] at hzcover
      obtain ⟨c, hc, _⟩ := hzcover
      exact ⟨c, hc⟩
    have hmoduli : ∀ c ∈ (G.centers j : Set (PParabolic.Analysis.Internal.Comparison.SpaceTime n)),
        ∃ δ : ℝ, 0 < δ ∧
          ∀ H : PParabolic.Analysis.Internal.Comparison.SpaceTime n → ℝ,
            PParabolic.IsPParabolic p (PParabolic.Analysis.Internal.Comparison.middleOpenSpaceTimeBox c q) H →
            (∀ w ∈ PParabolic.Analysis.Internal.Comparison.middleOpenSpaceTimeBox c q, |H w| ≤ a) →
            ∀ x ∈ PParabolic.Analysis.Internal.Comparison.innerClosedSpaceTimeBox c q, ∀ y ∈ PParabolic.Analysis.Internal.Comparison.innerClosedSpaceTimeBox c q,
              dist x y < δ → |H x - H y| < 2 ^ (-(j : ℤ)) := by
      intro c hc
      have hQopen : IsOpen (PParabolic.Analysis.Internal.Comparison.middleOpenSpaceTimeBox c q) := by
        exact isOpen_openSpaceTimeBox c (2 * q)
      have hEcompact : IsCompact (PParabolic.Analysis.Internal.Comparison.innerClosedSpaceTimeBox c q) :=
        isCompact_innerClosedSpaceTimeBox c hq
      have hEQ : PParabolic.Analysis.Internal.Comparison.innerClosedSpaceTimeBox c q ⊆ PParabolic.Analysis.Internal.Comparison.middleOpenSpaceTimeBox c q :=
        G.E_subset_Q j c hc
      exact PParabolic.Internal.TierC.BalayageContinuousOn.contact_same_homogeneous_modulus hn p hp
        (PParabolic.Analysis.Internal.Comparison.middleOpenSpaceTimeBox c q) (PParabolic.Analysis.Internal.Comparison.innerClosedSpaceTimeBox c q) hQopen hEcompact hEQ
        a ha (2 ^ (-(j : ℤ))) (by positivity)
    choose δ hδ hmod using hmoduli
    let δbar : PParabolic.Analysis.Internal.Comparison.SpaceTime n → ℝ := fun c =>
      if hc : c ∈ (G.centers j : Set (PParabolic.Analysis.Internal.Comparison.SpaceTime n)) then δ c hc else 1
    have hδbar : ∀ c ∈ (G.centers j : Set (PParabolic.Analysis.Internal.Comparison.SpaceTime n)), 0 < δbar c := by
      intro c hc
      simp only [δbar, dif_pos hc]
      exact hδ c hc
    have hmodbar : ∀ c ∈ (G.centers j : Set (PParabolic.Analysis.Internal.Comparison.SpaceTime n)),
        ∀ H : PParabolic.Analysis.Internal.Comparison.SpaceTime n → ℝ,
          PParabolic.IsPParabolic p (PParabolic.Analysis.Internal.Comparison.middleOpenSpaceTimeBox c q) H →
          (∀ w ∈ PParabolic.Analysis.Internal.Comparison.middleOpenSpaceTimeBox c q, |H w| ≤ a) →
          ∀ x ∈ PParabolic.Analysis.Internal.Comparison.innerClosedSpaceTimeBox c q, ∀ y ∈ PParabolic.Analysis.Internal.Comparison.innerClosedSpaceTimeBox c q,
            dist x y < δbar c → |H x - H y| < 2 ^ (-(j : ℤ)) := by
      intro c hc H hH hbound x hx y hy hxy
      have hxy' : dist x y < δ c hc := by
        simpa only [δbar, dif_pos hc] using hxy
      exact hmod c hc H hH hbound x hx y hy hxy'
    obtain ⟨d₀, hd₀, hδlower⟩ :=
      exists_pos_common_lower_bound (G.centers j) δbar hδbar
    let d := min (q / 2) d₀
    have hdpos : 0 < d := lt_min (half_pos hq) hd₀
    have hdq : d ≤ q / 2 := min_le_left _ _
    have hddelta : ∀ c ∈ (G.centers j : Set (PParabolic.Analysis.Internal.Comparison.SpaceTime n)), d ≤ δbar c := by
      intro c hc
      exact (min_le_right _ _).trans (hδlower c hc)
    refine ⟨d, hdpos, hdq, ?_⟩
    intro ψ hψ hψa U hU hUrange hchar z hz y hy
    have hzcover := G.cover j hz
    simp only [mem_iUnion] at hzcover
    obtain ⟨c, hc, hzcball⟩ := hzcover
    have hcz : PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance c z < q / 2 :=
      euclideanSpaceTimeDistance_lt_of_mem_spaceTimeBall c z hzcball
    have hzy : PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance z y < q / 2 := by
      calc
        PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance z y = PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance y z := by
          simp [PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance, dist_comm]
        _ < d := hy
        _ ≤ q / 2 := hdq
    have hcy : PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance c y < q := by
      calc
        PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance c y ≤
            PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance c z + PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance z y :=
          dist_triangle _ _ _
        _ < q / 2 + q / 2 := add_lt_add hcz hzy
        _ = q := by ring
    have hzE : z ∈ PParabolic.Analysis.Internal.Comparison.innerClosedSpaceTimeBox c q :=
      mem_innerClosedSpaceTimeBox_of_euclideanSpaceTimeDistance_lt (hcz.trans (by linarith))
    have hyE : y ∈ PParabolic.Analysis.Internal.Comparison.innerClosedSpaceTimeBox c q :=
      mem_innerClosedSpaceTimeBox_of_euclideanSpaceTimeDistance_lt hcy
    have hEsubsetQ : PParabolic.Analysis.Internal.Comparison.innerClosedSpaceTimeBox c q ⊆ PParabolic.Analysis.Internal.Comparison.middleOpenSpaceTimeBox c q :=
      G.E_subset_Q j c hc
    have hzQ : z ∈ PParabolic.Analysis.Internal.Comparison.middleOpenSpaceTimeBox c q := hEsubsetQ hzE
    have hyQ : y ∈ PParabolic.Analysis.Internal.Comparison.middleOpenSpaceTimeBox c q := hEsubsetQ hyE
    have hOopen : IsOpen (PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q) :=
      isOpen_openSpaceTimeBox c (4 * q)
    have hOcompact := G.O_compact_contained j c hc
    have hOΩ : PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q ⊆ Ω := fun w hw =>
      hOcompact.2 (subset_closure hw)
    have hlohi : ∀ i, c.1 i - 2 * q < c.1 i + 2 * q := by
      intro i
      linarith
    let lo : PParabolic.Space n := fun i => c.1 i - 2 * q
    let hi : PParabolic.Space n := fun i => c.1 i + 2 * q
    let s : ℝ := c.2 - 2 * q
    let t : ℝ := c.2 + 2 * q
    let top : ℝ := c.2 + 3 * q
    have hst : s < t := by dsimp [s, t]; linarith
    have htop : t < top := by dsimp [t, top]; linarith
    have hCO : closure
        (PParabolic.Analysis.Comparison.comparisonBox lo hi s top) ⊆ PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q := by
      simpa only [lo, hi, s, top, PParabolic.Analysis.Internal.Comparison.skewedMiddleSpaceTimeBox] using
        G.closure_C_subset_O j c hc
    obtain ⟨H, hHp, hHsandwich⟩ :=
      PParabolic.Internal.TierC.BalayageContinuousOn.contact_one_scale_poisson_sandwich hn p hp Ω
        (PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q) hΩ hOopen hOΩ lo hi s t top hlohi hst htop hCO
        ψ.function U a 0 a hψ (le_rfl) (by
          intro w hw
          exact ⟨ψ.nonneg w, hψa w⟩) hU hUrange hchar
    have hcO : c ∈ PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q := by
      change (∀ i, c.1 i - 4 * q < c.1 i ∧ c.1 i < c.1 i + 4 * q) ∧
        c.2 - 4 * q < c.2 ∧ c.2 < c.2 + 4 * q
      constructor
      · intro i
        constructor <;> linarith
      · constructor <;> linarith
    have hcclO : c ∈ closure (PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q) := subset_closure hcO
    have hvaluesNe :
        (ψ.function '' closure (PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q)).Nonempty :=
      ⟨ψ.function c, c, hcclO, rfl⟩
    have hzeroInf : 0 ≤ sInf (ψ.function '' closure (PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q)) := by
      apply le_csInf hvaluesNe
      rintro v ⟨w, hw, rfl⟩
      exact ψ.nonneg w
    have hHbound : ∀ w ∈ PParabolic.Analysis.Internal.Comparison.middleOpenSpaceTimeBox c q, |H w| ≤ a := by
      intro w hw
      have hsand := hHsandwich w hw
      have hHnonneg : 0 ≤ H w := hzeroInf.trans hsand.1
      rw [abs_of_nonneg hHnonneg]
      exact hsand.2.2.2
    have hzyprod : dist z y ≤ PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance z y :=
      (PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance_le_and_ge z y).1
    have hy' : PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance z y < d := by
      simpa only [PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance, dist_comm] using hy
    have hzyδ : dist z y < δbar c := by
      exact hzyprod.trans_lt (hy'.trans_le (hddelta c hc))
    have hmodH := hmodbar c hc H hHp hHbound z hzE y hyE hzyδ
    have hUy : U y ≤ H y +
        (sSup (ψ.function '' closure (PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q)) -
          sInf (ψ.function '' closure (PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q))) :=
      (hHsandwich y hyQ).2.2.1
    have hHz : H z ≤ U z := (hHsandwich z hzQ).2.1
    have hOinBall : closure (PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q) ⊆
        PParabolic.Analysis.Internal.Comparison.euclideanClosedSpaceTimeBall z (G.rho j) :=
      G.O_closure_in_cover_ball j c hc z hzcball
    have hBallNonempty :
        (PParabolic.Analysis.Internal.Comparison.euclideanClosedSpaceTimeBall z (G.rho j)).Nonempty := by
      refine ⟨z, ?_⟩
      change PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance z z ≤ G.rho j
      simpa [PParabolic.Analysis.Internal.Comparison.euclideanSpaceTimeDistance] using (G.rho_pos j).le
    have hosc := obstacle_oscillation_mono ψ.function a
      ψ.nonneg hψa ⟨c, hcclO⟩ hBallNonempty hOinBall
    calc
      U y - U z ≤ (H y +
          (sSup (ψ.function '' closure (PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q)) -
            sInf (ψ.function '' closure (PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q)))) - H z :=
        sub_le_sub hUy hHz
      _ = (H y - H z) +
          (sSup (ψ.function '' closure (PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q)) -
            sInf (ψ.function '' closure (PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q))) := by ring
      _ ≤ 2 ^ (-(j : ℤ)) +
          (sSup (ψ.function '' closure (PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q)) -
            sInf (ψ.function '' closure (PParabolic.Analysis.Internal.Comparison.outerOpenSpaceTimeBox c q))) := by
        have : H y - H z ≤ |H z - H y| := by
          calc
            H y - H z = -(H z - H y) := by ring
            _ ≤ |H z - H y| := neg_le_abs _
        have hdiff : H y - H z ≤ 2 ^ (-(j : ℤ)) :=
          le_of_lt (this.trans_lt hmodH)
        linarith
      _ ≤ 2 ^ (-(j : ℤ)) +
          (sSup (ψ.function '' PParabolic.Analysis.Internal.Comparison.euclideanClosedSpaceTimeBall z (G.rho j)) -
            sInf (ψ.function '' PParabolic.Analysis.Internal.Comparison.euclideanClosedSpaceTimeBall z (G.rho j))) :=
        by linarith [hosc]
      _ = (sSup (ψ.function '' PParabolic.Analysis.Internal.Comparison.euclideanClosedSpaceTimeBall z (G.rho j)) -
            sInf (ψ.function '' PParabolic.Analysis.Internal.Comparison.euclideanClosedSpaceTimeBall z (G.rho j))) +
          2 ^ (-(j : ℤ)) := by ring
  · refine ⟨q / 2, half_pos hq, le_rfl, ?_⟩
    intro ψ hψ hψa U hU hUrange hchar z hz y hy
    exact (hK₀ne ⟨z, hz⟩).elim

end PParabolic.Internal.TierC.BalayageContinuousOn
