/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module
public import PParabolic.Equation.Weak.OpenDomain
import Mathlib.Tactic
import PParabolic.Obstacle.Resolutivity.Perron.CommonCompactModulus
import PParabolic.Obstacle.Resolutivity.Perron.HomogeneousStability
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Perron
end Wiener.Resolutivity.Perron

public section
noncomputable section

open Set MeasureTheory Filter Topology
open Wiener.LocalEnergy.Weak

namespace Wiener.Resolutivity.Perron

private theorem dp12_limit_modulus {n : ℕ} {V : Set (PParabolic.Space n × ℝ)}
    {seq : ℕ → PParabolic.Space n × ℝ → ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hpoint : ∀ z, z ∈ V → Tendsto (fun j => seq j z) atTop (𝓝 (u z)))
    (hmod : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ V →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ j x, x ∈ E → ∀ y, y ∈ E → dist x y < δ →
          |seq j x - seq j y| < ε)
    (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hEV : E ⊆ V)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x, x ∈ E → ∀ y, y ∈ E → dist x y < δ →
        |u x - u y| ≤ ε := by
  obtain ⟨δ, hδ, hseq⟩ := hmod E hE hEV ε hε
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hy hxy
  have hdiff := (hpoint x (hEV hx)).sub (hpoint y (hEV hy))
  have habs := hdiff.abs
  have hEventually : ∀ᶠ j : ℕ in atTop, |seq j x - seq j y| ≤ ε :=
    Filter.Eventually.of_forall (fun j => (hseq j x hx y hy hxy).le)
  exact le_of_tendsto habs hEventually

private theorem dp12_limit_continuousOn {n : ℕ} {V : Set (PParabolic.Space n × ℝ)}
    (hV : IsOpen V) (u : PParabolic.Space n × ℝ → ℝ)
    (hmod : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ V →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x, x ∈ E → ∀ y, y ∈ E → dist x y < δ →
          |u x - u y| ≤ ε) :
    ContinuousOn u V := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff.mp hV) x hx
  let E : Set (PParabolic.Space n × ℝ) := Metric.closedBall x (r / 2)
  have hE : IsCompact E := isCompact_closedBall x (r / 2)
  have hEV : E ⊆ V := by
    intro y hy
    apply hball
    apply Metric.mem_ball.mpr
    have hy' : dist y x ≤ r / 2 := Metric.mem_closedBall.mp hy
    linarith
  have hxE : x ∈ E := by
    change dist x x ≤ r / 2
    simp only [dist_self]
    linarith
  obtain ⟨δ, hδ, hlim⟩ := hmod E hE hEV (ε / 2) (by linarith)
  refine ⟨min (r / 2) δ, lt_min (by linarith) hδ, ?_⟩
  intro y _hyV hydist
  have hyE : y ∈ E := Metric.mem_closedBall.mpr <|
    le_of_lt (lt_of_lt_of_le hydist (min_le_left _ _))
  have hdist : dist y x < δ := hydist.trans_le (min_le_right _ _)
  have hxy := hlim y hyE x hxE hdist
  calc
    dist (u y) (u x) = |u y - u x| := Real.dist_eq _ _
    _ ≤ ε / 2 := hxy
    _ < ε := by linarith

private theorem dp12_limit_uniformOn {n : ℕ} {V : Set (PParabolic.Space n × ℝ)}
    {seq : ℕ → PParabolic.Space n × ℝ → ℝ} {u : PParabolic.Space n × ℝ → ℝ}
    (hpoint : ∀ z, z ∈ V → Tendsto (fun j => seq j z) atTop (𝓝 (u z)))
    (hseqmod : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ V →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ j x, x ∈ E → ∀ y, y ∈ E → dist x y < δ →
          |seq j x - seq j y| < ε)
    (hlimmod : ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ V →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x, x ∈ E → ∀ y, y ∈ E → dist x y < δ →
          |u x - u y| ≤ ε)
    (E : Set (PParabolic.Space n × ℝ)) (hE : IsCompact E) (hEV : E ⊆ V) :
    TendstoUniformlyOn seq u atTop E := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := hseqmod E hE hEV (ε / 3) (by linarith)
  let ι := {x : PParabolic.Space n × ℝ // x ∈ E}
  obtain ⟨δlim, hδlim, hlim⟩ := hlimmod E hE hEV (ε / 3) (by linarith)
  let ρ : ℝ := min δ δlim
  have hρ : 0 < ρ := lt_min hδ hδlim
  have hρseq : ρ ≤ δ := min_le_left _ _
  have hρlim : ρ ≤ δlim := min_le_right _ _
  let balls : ι → Set (PParabolic.Space n × ℝ) := fun x => Metric.ball x.1 ρ
  have hballsOpen (x : ι) : IsOpen (balls x) := Metric.isOpen_ball
  have hcover : E ⊆ ⋃ x : ι, balls x := by
    intro z hz
    apply Set.mem_iUnion.mpr
    refine ⟨⟨z, hz⟩, Metric.mem_ball.mpr ?_⟩
    simpa using hρ
  obtain ⟨s, hs⟩ := hE.elim_finite_subcover balls hballsOpen hcover
  have hcenterNear (x : ι) : ∃ N : ℕ,
      ∀ j, N ≤ j → dist (seq j x.1) (u x.1) < ε / 3 := by
    have hpointx := hpoint x.1 (hEV x.2)
    rw [Metric.tendsto_nhds] at hpointx
    have hev : ∀ᶠ j : ℕ in atTop,
        dist (seq j x.1) (u x.1) < ε / 3 := hpointx (ε / 3) (by linarith)
    exact Filter.eventually_atTop.mp hev
  let N : ι → ℕ := fun x => Classical.choose (hcenterNear x)
  have hN (x : ι) (j : ℕ) (hj : N x ≤ j) :
      dist (seq j x.1) (u x.1) < ε / 3 :=
    (Classical.choose_spec (hcenterNear x)) j hj
  let J : ℕ := s.sup N
  have hNJ (x : ι) (hx : x ∈ s) : N x ≤ J :=
    Finset.le_sup (f := N) hx
  apply Filter.eventually_atTop.mpr
  refine ⟨J, ?_⟩
  intro j hj z hz
  obtain ⟨x, hxS, hzx⟩ := Set.mem_iUnion₂.mp (hs hz)
  have hJx : N x ≤ j := (hNJ x hxS).trans hj
  have hcenter : dist (u x.1) (seq j x.1) < ε / 3 := by
    simpa [dist_comm] using hN x j hJx
  have hdistXZ : dist x.1 z < ρ := by
    simpa [dist_comm] using (Metric.mem_ball.mp hzx)
  have hdistXZseq : dist x.1 z < δ := hdistXZ.trans_le hρseq
  have hdistXZE : dist x.1 z < δlim := hdistXZ.trans_le hρlim
  have hlimit : |u x.1 - u z| ≤ ε / 3 :=
    hlim x.1 x.2 z hz hdistXZE
  have hfirst : dist (u z) (u x.1) ≤ ε / 3 := by
    calc
      dist (u z) (u x.1) = |u z - u x.1| := Real.dist_eq _ _
      _ = |u x.1 - u z| := abs_sub_comm _ _
      _ ≤ ε / 3 := hlimit
  have hlast : dist (seq j x.1) (seq j z) < ε / 3 := by
    simpa [Real.dist_eq] using hmod j x.1 x.2 z hz hdistXZseq
  calc
    dist (u z) (seq j z) ≤ dist (u z) (u x.1) + dist (u x.1) (seq j z) :=
      dist_triangle _ _ _
    _ ≤ dist (u z) (u x.1) +
        (dist (u x.1) (seq j x.1) + dist (seq j x.1) (seq j z)) := by
      have htri := dist_triangle (u x.1) (seq j x.1) (seq j z)
      linarith
    _ < ε := by linarith

private theorem dp12_limit_properties {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) {V : Set (PParabolic.Space n × ℝ)} (hV : IsOpen V)
    (seq : ℕ → PParabolic.Space n × ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hseq : ∀ j, PParabolic.IsPParabolic p V (seq j))
    (hbound : ∀ j z, z ∈ V → |seq j z| ≤ M)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hpoint : ∀ z, z ∈ V → Tendsto (fun j => seq j z) atTop (𝓝 (u z))) :
    PParabolic.IsPParabolic p V u ∧
      (∀ z, z ∈ V → |u z| ≤ M) ∧
      ∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ V →
        TendstoUniformlyOn seq u atTop E := by
  have hboundAE (j : ℕ) : ∀ᵐ z ∂volume.restrict V, |seq j z| ≤ M := by
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    exact hbound j z hz
  obtain ⟨_, _, _, hseqmod⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Perron.dp12_common_compact_modulus_and_representatives hn p hV M hM seq hseq hbound
  have hlimmod := dp12_limit_modulus hpoint hseqmod
  have hcont := dp12_limit_continuousOn hV u hlimmod
  have huniform := dp12_limit_uniformOn hpoint hseqmod hlimmod
  have hlimBound : ∀ z, z ∈ V → |u z| ≤ M := by
    intro z hz
    have hupt : u z ≤ M :=
      le_of_tendsto (hpoint z hz) (Filter.Eventually.of_forall fun j =>
        (abs_le.mp (hbound j z hz)).2)
    have hneg : -u z ≤ M := by
      apply le_of_tendsto (hpoint z hz).neg
      filter_upwards with j
      have := (abs_le.mp (hbound j z hz)).1
      linarith
    exact abs_le.mpr ⟨by linarith, hupt⟩
  have hbounded : ∃ C : ℝ, 0 ≤ C ∧
      ∀ j, ∀ᵐ z ∂volume.restrict V, ‖seq j z‖ ≤ C := by
    refine ⟨M, hM, ?_⟩
    intro j
    filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
    simpa only [Real.norm_eq_abs] using hbound j z hz
  obtain ⟨_, hweak, _⟩ :=
    PParabolic.Obstacle.Internal.Resolutivity.Perron.dd5_homogeneous_stability hn p hV seq (fun j => (hseq j).2)
      hbounded u huniform
  exact ⟨⟨hcont, hweak⟩, hlimBound, huniform⟩

/-- A bounded pointwise monotone sequence of continuous weak solutions has a
continuous weak-solution limit, with compact-uniform convergence and the
pointwise supremum or infimum prescribed by its monotonicity direction. -/
theorem _root_.PParabolic.Obstacle.Internal.Resolutivity.Perron.bounded_monotone_solution_limit {n : ℕ} (hn : 1 ≤ n)
    (p : PParabolic.Exponent) (V : Set (PParabolic.Space n × ℝ)) (hV : IsOpen V)
    (seq : ℕ → PParabolic.Space n × ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hseq : ∀ j, PParabolic.IsPParabolic p V (seq j))
    (hbound : ∀ j z, z ∈ V → |seq j z| ≤ M)
    (hmono :
      (∀ j z, z ∈ V → seq j z ≤ seq (j + 1) z) ∨
      (∀ j z, z ∈ V → seq (j + 1) z ≤ seq j z)) :
    ∃ u : PParabolic.Space n × ℝ → ℝ,
      PParabolic.IsPParabolic p V u ∧
      (∀ z, z ∈ V → |u z| ≤ M) ∧
      (∀ E : Set (PParabolic.Space n × ℝ), IsCompact E → E ⊆ V →
        TendstoUniformlyOn seq u atTop E) ∧
      (((∀ j z, z ∈ V → seq j z ≤ seq (j + 1) z) ∧
          (∀ z, z ∈ V → u z = ⨆ j : ℕ, seq j z)) ∨
        ((∀ j z, z ∈ V → seq (j + 1) z ≤ seq j z) ∧
          (∀ z, z ∈ V → u z = ⨅ j : ℕ, seq j z))) := by
  rcases hmono with hinc | hdec
  · let u : PParabolic.Space n × ℝ → ℝ := fun z => ⨆ j : ℕ, seq j z
    have hpoint (z : PParabolic.Space n × ℝ) (hz : z ∈ V) :
        Tendsto (fun j => seq j z) atTop (𝓝 (u z)) := by
      have hmono' : Monotone (fun j => seq j z) :=
        monotone_nat_of_le_succ (fun j => hinc j z hz)
      have hupper : BddAbove (Set.range (fun j => seq j z)) := by
        refine ⟨M, ?_⟩
        rintro y ⟨j, rfl⟩
        exact (abs_le.mp (hbound j z hz)).2
      simpa [u] using tendsto_atTop_ciSup hmono' hupper
    obtain ⟨hparabolic, hlimitBound, huniform⟩ :=
      Wiener.Resolutivity.Perron.dp12_limit_properties hn p hV seq M hM hseq hbound u hpoint
    refine ⟨u, hparabolic, hlimitBound, huniform, Or.inl ⟨hinc, ?_⟩⟩
    intro z hz
    rfl
  · let u : PParabolic.Space n × ℝ → ℝ := fun z => ⨅ j : ℕ, seq j z
    have hpoint (z : PParabolic.Space n × ℝ) (hz : z ∈ V) :
        Tendsto (fun j => seq j z) atTop (𝓝 (u z)) := by
      have hanti : Antitone (fun j => seq j z) :=
        antitone_nat_of_succ_le (fun j => hdec j z hz)
      have hlower : BddBelow (Set.range (fun j => seq j z)) := by
        refine ⟨-M, ?_⟩
        rintro y ⟨j, rfl⟩
        exact (abs_le.mp (hbound j z hz)).1
      simpa [u] using tendsto_atTop_ciInf hanti hlower
    obtain ⟨hparabolic, hlimitBound, huniform⟩ :=
      Wiener.Resolutivity.Perron.dp12_limit_properties hn p hV seq M hM hseq hbound u hpoint
    refine ⟨u, hparabolic, hlimitBound, huniform, Or.inr ⟨hdec, ?_⟩⟩
    intro z hz
    rfl

end Wiener.Resolutivity.Perron
end
