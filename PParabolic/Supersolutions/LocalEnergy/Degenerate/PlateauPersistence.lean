/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Regularity.Degenerate.PersistenceComposition
public import PParabolic.Regularity.Degenerate.PersistenceRightTrace
public import PParabolic.Regularity.Degenerate.PlateauPersistenceDegenerate
public import PParabolic.Supersolutions.LocalEnergy.Singular.PlateauComparison
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.HasPlateauDeficitTrace
end Wiener.LocalEnergy.HasPlateauDeficitTrace

public section
noncomputable section
open Set MeasureTheory Filter Wiener Wiener.Evolution
open scoped Topology ENNReal
namespace Wiener.LocalEnergy

private theorem exists_ae_restriction_of_initialTrace (s S : ℝ) (f : ℝ → ℝ≥0∞)
    (hf : Tendsto f (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0)) :
    ∃ A : Set ℝ, volume Aᶜ = 0 ∧
      Tendsto f (𝓝[A ∩ Ioo s S] s) (𝓝 0) := by
  let eps : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal (1 / ((k : ℝ) + 1))
  have heps_positive (k : ℕ) : 0 < eps k := by
    apply ENNReal.ofReal_pos.mpr
    positivity
  have heps_cofinal (e : ℝ≥0∞) (he : 0 < e) : ∃ k : ℕ, eps k ≤ e := by
    by_cases htop : e = ⊤
    · exact ⟨0, by simp [eps, htop]⟩
    have hreal : 0 < e.toReal := ENNReal.toReal_pos (ne_of_gt he) htop
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / e.toReal)
    have hmul : 1 < (k : ℝ) * e.toReal := (div_lt_iff₀ hreal).mp hk
    have hden : 0 < (k : ℝ) + 1 := by positivity
    have hfrac : 1 / ((k : ℝ) + 1) < e.toReal := by
      apply (div_lt_iff₀ hden).2
      nlinarith
    refine ⟨k, ?_⟩
    rw [ENNReal.ofReal_le_iff_le_toReal htop]
    exact hfrac.le
  have hparts : ∀ k : ℕ, ∃ U ∈ 𝓝[Ioo s S] s, ∃ V ∈ ae volume,
      {t | f t ≤ eps k} = U ∩ V := by
    intro k
    have hev : ∀ᶠ t in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S, f t ≤ eps k :=
      (ENNReal.tendsto_nhds_zero.mp hf) (eps k) (heps_positive k)
    exact Filter.mem_inf_iff.mp hev
  choose U hU V hV hEq using hparts
  let A : Set ℝ := ⋂ k, V k
  have hA : volume Aᶜ = 0 := by
    have hnull : volume (⋃ k, (V k)ᶜ) = 0 :=
      MeasureTheory.measure_iUnion_null (fun k => MeasureTheory.mem_ae_iff.mp (hV k))
    apply MeasureTheory.measure_mono_null ?_ hnull
    intro t ht
    have hnot : ¬ ∀ k, t ∈ V k := by
      simpa only [A, Set.mem_iInter, Set.mem_compl_iff] using ht
    by_contra hnotUnion
    apply hnot
    intro k
    by_contra hnotVk
    exact hnotUnion (Set.mem_iUnion.mpr ⟨k, hnotVk⟩)
  refine ⟨A, hA, ?_⟩
  apply ENNReal.tendsto_nhds_zero.mpr
  intro e he
  obtain ⟨k, hk⟩ := heps_cofinal e he
  obtain ⟨N, hN, hNsub⟩ :=
    (mem_nhdsWithin_iff_exists_mem_nhds_inter).mp (hU k)
  apply (mem_nhdsWithin_iff_exists_mem_nhds_inter).mpr
  refine ⟨N, hN, ?_⟩
  intro t ht
  have htU : t ∈ U k := hNsub ⟨ht.1, ht.2.2⟩
  have htV : t ∈ V k := (Set.mem_iInter.mp ht.2.1) k
  have htEps : t ∈ {t | f t ≤ eps k} := by
    rw [hEq k]
    exact ⟨htU, htV⟩
  exact (show f t ≤ eps k from htEps).trans hk


private theorem exists_cofinal_radius (R r : ℝ) (hR : 0 < R) (hrR : r < R) :
    ∃ k : ℕ, r < R * (1 - 1 / ((k : ℝ) + 2)) := by
  let d : ℝ := 1 - r / R
  have hquot : r / R < 1 := (div_lt_iff₀ hR).2 (by linarith)
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / d)
  have hmul : 1 < (k : ℝ) * d := (div_lt_iff₀ hd).mp hk
  have hden : 0 < (k : ℝ) + 2 := by positivity
  have hfrac : 1 / ((k : ℝ) + 2) < d := by
    apply (div_lt_iff₀ hden).2
    nlinarith
  have hquot' : r / R < 1 - 1 / ((k : ℝ) + 2) := by
    dsimp [d] at hfrac
    linarith
  have hmul' : r < (1 - 1 / ((k : ℝ) + 2)) * R :=
    (div_lt_iff₀ hR).mp hquot'
  refine ⟨k, ?_⟩
  calc
    r < (1 - 1 / ((k : ℝ) + 2)) * R := hmul'
    _ = R * (1 - 1 / ((k : ℝ) + 2)) := by ring

private theorem HasPlateauDeficitTrace.of_initialTraceFilter {n : ℕ} {R b s S : ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} (hR : 0 < R)
    (htrace : ∀ r : ℝ, 0 < r → r < R →
      Tendsto (fun t => eLpNorm (fun x => max (b-v (x,t)) 0) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) r)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0)) :
    PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v := by
  let ρ : ℕ → ℝ := fun k => R * (1 - 1 / ((k : ℝ) + 2))
  have hρpos (k : ℕ) : 0 < ρ k := by
    have hden : 0 < (k : ℝ) + 2 := by positivity
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
    have hfrac : 1 / ((k : ℝ) + 2) < 1 := by
      apply (div_lt_iff₀ hden).2
      nlinarith
    dsimp [ρ]
    exact mul_pos hR (sub_pos.mpr hfrac)
  have hρlt (k : ℕ) : ρ k < R := by
    have hfrac : 0 < 1 / ((k : ℝ) + 2) := one_div_pos.mpr (by positivity)
    dsimp [ρ]
    calc
      R * (1 - 1 / ((k : ℝ) + 2)) < R * 1 :=
        mul_lt_mul_of_pos_left (by linarith) hR
      _ = R := by ring
  have hextract (k : ℕ) :
      ∃ A : Set ℝ, volume Aᶜ = 0 ∧
        Tendsto (fun t => eLpNorm (fun x => max (b-v (x,t)) 0) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) (ρ k))))
          (𝓝[A ∩ Ioo s S] s) (𝓝 0) := by
    exact exists_ae_restriction_of_initialTrace s S _ (htrace (ρ k) (hρpos k) (hρlt k))
  choose A hA hAtrace using hextract
  let Aall : Set ℝ := ⋂ k, A k
  have hAall : volume Aallᶜ = 0 := by
    have hnull : volume (⋃ k, (A k)ᶜ) = 0 :=
      MeasureTheory.measure_iUnion_null (fun k => hA k)
    apply MeasureTheory.measure_mono_null ?_ hnull
    intro t ht
    have hnot : ¬ ∀ k, t ∈ A k := by
      simpa only [Aall, Set.mem_iInter, Set.mem_compl_iff] using ht
    by_contra hnotUnion
    apply hnot
    intro k
    by_contra hnotAk
    exact hnotUnion (Set.mem_iUnion.mpr ⟨k, hnotAk⟩)
  refine ⟨Aall, hAall, ?_⟩
  intro r hr hrR
  obtain ⟨k, hrρ⟩ := exists_cofinal_radius R r hR hrR
  have hsubset : Aall ∩ Ioo s S ⊆ A k ∩ Ioo s S := by
    intro t ht
    exact ⟨(Set.mem_iInter.mp ht.1) k, ht.2⟩
  have hfilter : 𝓝[Aall ∩ Ioo s S] s ≤ 𝓝[A k ∩ Ioo s S] s :=
    nhdsWithin_mono s hsubset
  have hlarge := (hAtrace k).mono_left hfilter
  have hmeasure : volume.restrict (PParabolic.euclideanBall (n := n) r) ≤
      volume.restrict (PParabolic.euclideanBall (n := n) (ρ k)) :=
    Measure.restrict_mono (fun x hx => lt_trans hx hrρ) le_rfl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlarge
  · intro t
    exact bot_le
  · intro t
    exact eLpNorm_mono_measure _ hmeasure


private theorem ae_property_on_ball_of_inner_balls {n : ℕ} {R : ℝ}
    {P : PParabolic.Space n → Prop} (hR : 0 < R)
    (hP : ∀ r : ℝ, 0 < r → r < R →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r), P x) :
    ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) R), P x := by
  let ρ : ℕ → ℝ := fun k => R * (1 - 1 / ((k : ℝ) + 2))
  have hρpos (k : ℕ) : 0 < ρ k := by
    have hden : 0 < (k : ℝ) + 2 := by positivity
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
    have hfrac : 1 / ((k : ℝ) + 2) < 1 := by
      apply (div_lt_iff₀ hden).2
      nlinarith
    dsimp [ρ]
    exact mul_pos hR (sub_pos.mpr hfrac)
  have hρlt (k : ℕ) : ρ k < R := by
    have hfrac : 0 < 1 / ((k : ℝ) + 2) := one_div_pos.mpr (by positivity)
    dsimp [ρ]
    calc
      R * (1 - 1 / ((k : ℝ) + 2)) < R * 1 :=
        mul_lt_mul_of_pos_left (by linarith) hR
      _ = R := by ring
  have horderAmbient (k : ℕ) : ∀ᵐ x ∂volume,
      x ∈ PParabolic.euclideanBall (n := n) (ρ k) → P x := by
    exact (ae_restrict_iff' (PParabolic.Analysis.isOpen_euclideanBall (ρ k)).measurableSet).mp
      (hP (ρ k) (hρpos k) (hρlt k))
  have hall : ∀ᵐ x ∂volume, ∀ k : ℕ,
      x ∈ PParabolic.euclideanBall (n := n) (ρ k) → P x :=
    ae_all_iff.mpr horderAmbient
  have hcover : ∀ x : PParabolic.Space n, x ∈ PParabolic.euclideanBall (n := n) R →
      ∃ k : ℕ, x ∈ PParabolic.euclideanBall (n := n) (ρ k) := by
    intro x hx
    obtain ⟨k,hxk⟩ := exists_cofinal_radius R (PParabolic.spatialLength x) hR hx
    exact ⟨k,hxk⟩
  have hpoint : ∀ᵐ x ∂volume, x ∈ PParabolic.euclideanBall (n := n) R → P x := by
    filter_upwards [hall] with x hx hxR
    obtain ⟨k,hxk⟩ := hcover x hxR
    exact hx k hxk
  exact (ae_restrict_iff' (PParabolic.Analysis.isOpen_euclideanBall R).measurableSet).mpr hpoint

theorem _root_.PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace.of_ae_initial_trace {n : ℕ} {R b s S : ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} {G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    {v0 : PParabolic.Space n → ℝ} (p : PParabolic.Exponent) (hR : 0 < R) (hb : 0 < b) (hsS : s < S)
    (hraw : PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo s S) v G)
    (hnonneg : ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S), 0 ≤ v y)
    (A : Set ℝ) (hA : volume Aᶜ = 0)
    (hlimit : ∀ r : ℝ, 0 < r → r < R →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r),
        Tendsto (fun t => v (x,t)) (𝓝[A ∩ Ioo s S] s) (𝓝 (v0 x)))
    (horder : ∀ r : ℝ, 0 < r → r < R →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r), b ≤ v0 x) :
    PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v := by
  have horderR := Wiener.LocalEnergy.ae_property_on_ball_of_inner_balls hR horder
  have hlimitR := Wiener.LocalEnergy.ae_property_on_ball_of_inner_balls hR hlimit
  have hcomp := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.persistence_complement_from_source
    p R b s S hR hb hsS v G hraw hnonneg v0 A hA (Or.inl hlimitR) horderR
  have hfilter : ∀ r : ℝ, 0 < r → r < R →
      Tendsto (fun t => eLpNorm (fun x => max (b-v (x,t)) 0) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) r)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
    intro r hr hrR
    have h := hcomp.2.2.2 r hr hrR
    have hfun (t : ℝ) : (fun x => b - min (v (x,t)) b) =
        (fun x => max (b-v (x,t)) 0) := by
      funext x
      by_cases hx : v (x,t) ≤ b
      · simp [min_eq_left hx, max_eq_left (sub_nonneg.mpr hx)]
      · have hx' : b ≤ v (x,t) := le_of_not_ge hx
        simp [min_eq_right hx', max_eq_right (sub_nonpos.mpr hx')]
    simpa only [hfun] using h
  exact Wiener.LocalEnergy.HasPlateauDeficitTrace.of_initialTraceFilter hR hfilter

private theorem HasPlateauDeficitTrace.of_l2_initial_trace {n : ℕ} {R b s S : ℝ}
    {v : PParabolic.Space n × ℝ → ℝ} {v0 : PParabolic.Space n → ℝ} (hR : 0 < R)
    (htrace : ∀ r : ℝ, 0 < r → r < R →
      Tendsto (fun t => eLpNorm (fun x => v (x,t)-v0 x) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) r)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0))
    (hvmeas : ∀ r : ℝ, 0 < r → r < R →
      ∀ᶠ t in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S,
        AEStronglyMeasurable (fun x => v (x,t)) (volume.restrict (PParabolic.euclideanBall (n := n) r)))
    (horder : ∀ r : ℝ, 0 < r → r < R →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r), b ≤ v0 x) :
    PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v := by
  have hfilter := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.persistence_l2_right_limit_deficit R b s S v v0 htrace hvmeas horder
  exact HasPlateauDeficitTrace.of_initialTraceFilter hR (by simpa only [max_comm] using hfilter)

theorem _root_.PParabolic.Supersolutions.Internal.LocalEnergy.exists_suff_persistence_from_deficit_trace
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hpne2 : p.val ≠ 2) :
    ((2 < p.val) ∧
      ∃ κ : ℝ, 0 < κ ∧
        ∀ (R b s S : ℝ) (hR : 0 < R) (_hb : 0 < b) (_hsS : s < S)
          (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo s S) v G →
          (∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
            0 ≤ v y ∧ v y ≤ M) →
          PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v G →
          PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v →
          (∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) (R/2) ×ˢ
            Ioo s (min S (s+κ*b^(2-p.val)*R^p.val))), b ≤ v y) ∧
          (∀ y : PParabolic.euclideanBall (n := n) (R/2) ×ˢ
              Ioo s (min S (s+κ*b^(2-p.val)*R^p.val)),
            (b : EReal) ≤ PParabolic.essLiminf (PParabolic.euclideanBall R ×ˢ Ioo s S) v
              ⟨y.val, ⟨lt_trans y.property.1 (by linarith : R/2 < R),
                y.property.2.1, lt_of_lt_of_le y.property.2.2 (min_le_left _ _)⟩⟩)) ∨
    ((p.val < 2) ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ (R b s S : ℝ) (_hR : 0 < R) (_hb : 0 < b) (_hsS : s < S)
          (v : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
          PParabolic.IsWeakSupersolutionWith p (PParabolic.euclideanBall R ×ˢ Ioo s S) v G →
          (∃ M : ℝ, ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall R ×ˢ Ioo s S),
            0 ≤ v y ∧ v y ≤ M) →
          PParabolic.Regularity.Internal.LocalEnergy.HasPlateauSourceEnergy hn p R s S v G →
          PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v →
          ∀ x : PParabolic.Space n, PParabolic.spatialLength x ≤ R/2 → ∀ t ∈ Ioo s S,
            ∀ hx : (x,t) ∈ PParabolic.euclideanBall R ×ˢ Ioo s S,
              ((b-C*((t-s)/R^p.val)^(1/(2-p.val)) : ℝ) : EReal) ≤
                PParabolic.essLiminf (PParabolic.euclideanBall R ×ˢ Ioo s S) v
                  ⟨(x,t),hx⟩) := by
  rcases lt_or_gt_of_ne hpne2 with hpLow | hpHigh
  · let pp : {p : PParabolic.Exponent // p.val < 2} := ⟨p,hpLow⟩
    obtain ⟨C,Cbar,hC,hCbar,hbody⟩ := PParabolic.Supersolutions.Internal.LocalEnergy.exists_singular_plateau_comparison n hn pp
    refine Or.inr ⟨hpLow,C,hC,?_⟩
    intro R b s S hR hb hsS v G hraw hbounded hsource htrace
    have hresult := hbody R b s S hR hb hsS v G hraw hbounded hsource htrace
    exact hresult.2.2.2.2
  · let pp : {p : PParabolic.Exponent // 2 < p.val} := ⟨p,hpHigh⟩
    obtain ⟨κ,hκ,hbody⟩ := PParabolic.Regularity.Internal.LocalEnergy.exists_plateau_every_energy_slice n hn pp
    refine Or.inl ⟨hpHigh,κ,hκ,?_⟩
    intro R b s S hR hb hsS v G hraw hbounded hsource htrace
    have hresult := hbody R b s S hR hb hsS v G hraw hbounded hsource htrace
    exact ⟨hresult.1,hresult.2.2.2⟩

end Wiener.LocalEnergy
end
