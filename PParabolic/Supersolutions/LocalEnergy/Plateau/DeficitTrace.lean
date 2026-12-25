/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Supersolutions.LocalEnergy.Degenerate.PlateauPersistence
public import PParabolic.Supersolutions.API.HasInitialTraceAtLeast
public import PParabolic.FunctionSpaces.Sobolev.QuantitativeSobolev.Balls
import PParabolic.Equation.Weak.Trace.InitialTraceAverages
import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Equation.Weak.TraceFilter
import PParabolic.Regularity.Continuity.LocalSourceBounds

/-! Local L² initial trace and its physical-ball translation.-/

public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Regularity.Internal.LocalEnergy

private theorem exists_ae_restriction_of_initial_trace (s S : ℝ) (f : ℝ → ℝ≥0∞)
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
    have hev : ∀ᶠ t in PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S,
        f t ≤ eps k :=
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

private theorem has_plateau_deficit_trace_of_initial_trace_filter {n : ℕ} {R b s S : ℝ}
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
    exact exists_ae_restriction_of_initial_trace s S _ (htrace (ρ k) (hρpos k) (hρlt k))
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

/-- For a weak supersolution nonnegative almost everywhere on the ball cylinder, a local L²
initial trace at or above the floor on each smaller centered ball gives one common full-measure
time set for the deficit trace. -/
theorem HasPlateauDeficitTrace.of_l2_initial_trace {n : ℕ} (p : PParabolic.Exponent)
    (R b s S : ℝ) (hR : 0 < R) (_hb : 0 < b) (_hsS : s < S)
    (v : PParabolic.Space n × ℝ → ℝ)
    (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (_hraw : PParabolic.IsWeakSupersolutionWith p
      (PParabolic.euclideanBall R ×ˢ Ioo s S) v G)
    (_hnonneg : ∀ᵐ y ∂volume.restrict
      (PParabolic.euclideanBall R ×ˢ Ioo s S), 0 ≤ v y)
    (v0 : PParabolic.Space n → ℝ)
    (horder : ∀ r : ℝ, 0 < r → r < R →
      ∀ᵐ x ∂volume.restrict (PParabolic.euclideanBall (n := n) r), b ≤ v0 x)
    (htrace : ∀ r : ℝ, 0 < r → r < R →
      MemLp v0 2 (volume.restrict (PParabolic.euclideanBall (n := n) r)) ∧
      Tendsto (fun t => eLpNorm (fun x => v (x,t)-v0 x) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) r)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0)) :
    PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v := by
  have hfilter : ∀ r : ℝ, 0 < r → r < R →
      Tendsto (fun t => eLpNorm (fun x => max (b-v (x,t)) 0) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) r)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
    intro r hr hrR
    have h := PParabolic.Regularity.Internal.LocalEnergy.Degenerate.persistence_l2_right_limit_deficit
      R b s S v v0 (fun r hr hrR => (htrace r hr hrR).2) (by
        intro r hr hrR
        obtain ⟨hv0, ht⟩ := htrace r hr hrR
        filter_upwards [(tendsto_order.1 ht).2 ∞ ENNReal.zero_lt_top] with t h
        have hm := (aestronglyMeasurable_of_eLpNorm_lt_top h).add hv0.aestronglyMeasurable
        exact hm.congr (Eventually.of_forall fun x => sub_add_cancel (v (x,t)) (v0 x)))
        (fun r hr hrR => horder r hr hrR)
    have h' := h r hr hrR
    simpa only [max_comm] using h'
  exact has_plateau_deficit_trace_of_initial_trace_filter hR hfilter

private theorem preimage_addLeft_physicalBall {n : ℕ} (x0 : PParabolic.Space n)
    (r : ℝ) :
    (fun y : PParabolic.Space n => x0 + y) ⁻¹'
      PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r =
        PParabolic.euclideanBall r := by
  ext y
  simp only [Set.mem_preimage, PParabolic.FunctionSpaces.quantitativePhysicalBall,
    PParabolic.euclideanBall, Set.mem_ofPred_eq]
  rw [add_sub_cancel_left]

private theorem measurePreserving_addLeft_physicalBall {n : ℕ}
    (x0 : PParabolic.Space n) (r : ℝ) :
    MeasurePreserving (fun y : PParabolic.Space n => x0 + y)
      (volume.restrict (PParabolic.euclideanBall (n := n) r))
      (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)) := by
  have hball : MeasurableSet (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r) :=
    (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 r).measurableSet
  simpa only [preimage_addLeft_physicalBall] using
    (measurePreserving_add_left (volume : Measure (PParabolic.Space n)) x0).restrict_preimage hball

private theorem eLpNorm_comp_addLeft_physicalBall {n : ℕ}
    (x0 : PParabolic.Space n) (r : ℝ) (f : PParabolic.Space n → ℝ)
    (hf : AEStronglyMeasurable f
      (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r))) :
    eLpNorm (fun y => f (x0 + y)) 2 (volume.restrict (PParabolic.euclideanBall (n := n) r)) =
      eLpNorm f 2
        (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)) := by
  exact eLpNorm_comp_measurePreserving hf
    (measurePreserving_addLeft_physicalBall x0 r)


/-- The full source initial trace gives the local positive-part `L²` deficit limit on
every physical inner ball, for every shortened horizon.
-/
theorem tendsto_plateau_deficit_on_physicalBall_of_initialTraceAtLeast {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (R b s S : ℝ) (hR : 0 < R) (hb : 0 < b)
    (hsS : s < S) (v : PParabolic.Space n × ℝ → ℝ)
    (hv : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder
        (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s S) v)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.spaceTimeCylinder
        (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s S), 0 ≤ v z)
    (htrace : PParabolic.HasInitialTraceAtLeast x0 R b s S v) :
    ∀ S1 : ℝ, s < S1 → S1 ≤ S → ∀ r : ℝ, 0 < r → r < R →
      Tendsto (fun t => eLpNorm (fun x => max (b - v (x, t)) 0) 2
        (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)))
        (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S1) (𝓝 0) := by
  let Qx : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder
      (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R) s S
  let Q0 : Set (PParabolic.Space n × ℝ) :=
    PParabolic.euclideanBall R ×ˢ Ioo s S
  let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    fun z => (x0, 0) + z
  let v0 : PParabolic.Space n × ℝ → ℝ := fun z => v (x0 + z.1, z.2)
  have hQx : IsOpen Qx := by
    dsimp [Qx, PParabolic.spaceTimeCylinder]
    exact (PParabolic.FunctionSpaces.Internal.isOpen_quantitativePhysicalBall x0 R).prod isOpen_Ioo
  have hQ0 : IsOpen Q0 := by
    dsimp [Q0]
    exact (PParabolic.Analysis.isOpen_euclideanBall R).prod isOpen_Ioo
  have hpreQ : T ⁻¹' Qx = Q0 := by
    ext z
    rcases z with ⟨y, t⟩
    simp [T, Qx, Q0, PParabolic.spaceTimeCylinder,
      PParabolic.FunctionSpaces.quantitativePhysicalBall, PParabolic.euclideanBall]
  obtain ⟨G, hraw⟩ :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p Qx hQx v).mp hv
  have hT : T = fun z : PParabolic.Space n × ℝ => (x0 + z.1, z.2) := by
    funext z
    rcases z with ⟨y, t⟩
    simp [T]
  have hraw0 : PParabolic.IsWeakSupersolutionWith p Q0 v0 (fun z => G (x0 + z.1, z.2)) := by
    have hTpoint (z : PParabolic.Space n × ℝ) :
        (x0, 0) + z = (x0 + z.1, z.2) := by
      simpa only [T] using congrFun hT z
    have ht := PParabolic.IsWeakSupersolutionWith.Internal.translate (hu := hraw) (x0, 0)
    rw [hpreQ] at ht
    have hvfun : (fun z => v ((x0, 0) + z)) = v0 := by
      funext z
      dsimp only [v0]
      exact congrArg v (hTpoint z)
    have hGfun : (fun z => G ((x0, 0) + z)) = fun z => G (x0 + z.1, z.2) := by
      funext z
      exact congrArg G (hTpoint z)
    rw [hvfun, hGfun] at ht
    exact ht
  have hmpQ : MeasurePreserving T (volume.restrict Q0) (volume.restrict Qx) := by
    let : (volume : Measure (PParabolic.Space n × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]
      infer_instance
    have hglobal : MeasurePreserving T (volume : Measure (PParabolic.Space n × ℝ)) volume := by
      simpa only [T] using measurePreserving_add_left
        (volume : Measure (PParabolic.Space n × ℝ)) (x0, 0)
    simpa only [hpreQ] using hglobal.restrict_preimage hQx.measurableSet
  have hnonneg0 : ∀ᵐ z ∂volume.restrict Q0, 0 ≤ v0 z := by
    have h := hmpQ.quasiMeasurePreserving.ae hnonneg
    simpa only [v0, hT] using h
  have hballMP (r : ℝ) :
      MeasurePreserving (fun y : PParabolic.Space n => x0 + y)
        (volume.restrict (PParabolic.euclideanBall (n := n) r))
        (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)) :=
    measurePreserving_addLeft_physicalBall x0 r
  have hjoint : AEStronglyMeasurable v
      ((volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)).prod
        (volume.restrict (Ioo s S))) := by
    have hmeasure :
        (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)).prod
          (volume.restrict (Ioo s S)) = volume.restrict Qx := by
      change (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)).prod
          (volume.restrict (Ioo s S)) = volume.restrict
            (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R ×ˢ Ioo s S)
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    rw [hmeasure]
    exact hraw.1.1
  have hsectionsR : ∀ᵐ t ∂volume.restrict (Ioo s S),
      AEStronglyMeasurable (fun x => v (x, t))
        (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 R)) :=
    hjoint.prodMk_right
  rcases htrace with ⟨vInit, horder, htrace⟩
  let vInit0 : PParabolic.Space n → ℝ := fun y => vInit (x0 + y)
  have horder0 : ∀ r : ℝ, 0 < r → r < R →
      ∀ᵐ y ∂volume.restrict
        (PParabolic.FunctionSpaces.quantitativePhysicalBall (0 : PParabolic.Space n) r),
        b ≤ vInit0 y := by
    intro r hr hrR
    have h := (hballMP r).quasiMeasurePreserving.ae (horder r hr hrR)
    simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero, vInit0] using h
  have htrace0 : PParabolic.HasInitialTraceAtLeast (0 : PParabolic.Space n) R b s S v0 := by
    refine ⟨vInit0, horder0, ?_⟩
    rcases htrace with hL2 | ⟨A, hA, hpoint⟩
    · apply Or.inl
      intro r hr hrR
      have hmem : MemLp vInit0 2 (volume.restrict (PParabolic.euclideanBall (n := n) r)) :=
        (hL2 r hr hrR).1.comp_measurePreserving (hballMP r)
      have hsections : ∀ᵐ t ∂volume.restrict (Ioo s S),
            AEStronglyMeasurable (fun x => v (x, t))
              (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)) := by
        filter_upwards [hsectionsR] with t ht
        exact ht.mono_measure (Measure.restrict_mono
          (fun x hx => lt_trans hx hrR) le_rfl)
      have hnorm : ∀ᵐ t ∂volume.restrict (Ioo s S),
            eLpNorm (fun y => v0 (y, t) - vInit0 y) 2
                (volume.restrict (PParabolic.euclideanBall (n := n) r)) =
              eLpNorm (fun x => v (x, t) - vInit x) 2
                (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)) := by
        filter_upwards [hsections] with t ht
        have hdiff : AEStronglyMeasurable (fun x => v (x, t) - vInit x)
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)) :=
          ht.sub (hL2 r hr hrR).1.aestronglyMeasurable
        simpa only [v0, vInit0] using
          eLpNorm_comp_addLeft_physicalBall x0 r (fun x => v (x, t) - vInit x) hdiff
      have hnormAE : ∀ᵐ t ∂volume,
          t ∈ Ioo s S →
            eLpNorm (fun y => v0 (y, t) - vInit0 y) 2
                (volume.restrict (PParabolic.euclideanBall (n := n) r)) =
              eLpNorm (fun x => v (x, t) - vInit x) 2
                (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)) :=
        (ae_restrict_iff' measurableSet_Ioo).mp hnorm
      have hnormFilter : ∀ᶠ t in
          PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S,
          t ∈ Ioo s S →
            eLpNorm (fun y => v0 (y, t) - vInit0 y) 2
                (volume.restrict (PParabolic.euclideanBall (n := n) r)) =
              eLpNorm (fun x => v (x, t) - vInit x) 2
                (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)) :=
        hnormAE.filter_mono
          (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae s S)
      have hinterval : ∀ᶠ t in
          PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S, t ∈ Ioo s S :=
        (show ∀ᶠ t in 𝓝[Ioo s S] s, t ∈ Ioo s S from self_mem_nhdsWithin).filter_mono
          (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s S)
      have heq :
          (fun t => eLpNorm (fun y => v0 (y, t) - vInit0 y) 2
            (volume.restrict (PParabolic.euclideanBall (n := n) r))) =ᶠ[
                PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S]
          (fun t => eLpNorm (fun x => v (x, t) - vInit x) 2
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r))) := by
        filter_upwards [hnormFilter, hinterval] with t hnormt ht
        exact hnormt ht
      have hlimit : Tendsto
          (fun t => eLpNorm (fun y => v0 (y, t) - vInit0 y) 2
            (volume.restrict (PParabolic.euclideanBall (n := n) r)))
          (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) :=
        (tendsto_congr' heq).mpr (hL2 r hr hrR).2
      exact ⟨by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hmem,
        by simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using hlimit⟩
    · exact Or.inr ⟨A, hA, by
        intro r hr hrR
        have h := (hballMP r).quasiMeasurePreserving.ae (hpoint r hr hrR)
        simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero, v0, vInit0] using h⟩
  rcases htrace0 with ⟨vInit, horder, htrace0⟩
  have horder0 : ∀ r : ℝ, 0 < r → r < R →
      ∀ᵐ y ∂volume.restrict (PParabolic.euclideanBall (n := n) r),
        b ≤ vInit y := by
    intro r hr hrR
    simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
      horder r hr hrR
  have hdeficit : PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace R b s S v0 := by
    rcases htrace0 with hL2 | ⟨A, hA, hlimit⟩
    · have hL2' : ∀ r : ℝ, 0 < r → r < R →
          MemLp vInit 2 (volume.restrict (PParabolic.euclideanBall (n := n) r)) ∧
          Tendsto (fun t => eLpNorm (fun x => v0 (x,t) - vInit x) 2
            (volume.restrict (PParabolic.euclideanBall (n := n) r)))
            (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S) (𝓝 0) := by
        intro r hr hrR
        simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
          hL2 r hr hrR
      exact PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace.of_l2_initial_trace
        p R b s S hR hb hsS v0 (fun z => G (x0 + z.1, z.2)) hraw0 hnonneg0
        vInit horder0 hL2'
    · have hlimit' : ∀ r : ℝ, 0 < r → r < R →
          ∀ᵐ y ∂volume.restrict
            (PParabolic.euclideanBall (n := n) r),
            Tendsto (fun t => v0 (y,t)) (𝓝[A ∩ Ioo s S] s) (𝓝 (vInit y)) := by
        intro r hr hrR
        simpa only [PParabolic.FunctionSpaces.Internal.quantitativePhysicalBall_zero] using
          hlimit r hr hrR
      exact PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace.of_ae_initial_trace
        p hR hb hsS hraw0 hnonneg0 A hA hlimit' horder0
  intro S1 hs1 hS1 r hr hrR
  have hcenter := PParabolic.Regularity.Internal.LocalEnergy.HasPlateauDeficitTrace.initialTrace
    hdeficit r hr hrR
  have hsections : ∀ᵐ t ∂volume.restrict (Ioo s S),
      AEStronglyMeasurable (fun x => v (x, t))
        (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)) := by
    filter_upwards [hsectionsR] with t ht
    exact ht.mono_measure (Measure.restrict_mono
      (fun x hx => lt_trans hx hrR) le_rfl)
  have hdeficitEq : ∀ᵐ t ∂volume.restrict (Ioo s S),
      eLpNorm (fun y => max (b - v0 (y, t)) 0) 2
          (volume.restrict (PParabolic.euclideanBall (n := n) r)) =
        eLpNorm (fun x => max (b - v (x, t)) 0) 2
          (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)) := by
    filter_upwards [hsections] with t ht
    have hclip : Continuous (fun a : ℝ => max (b - a) 0) :=
      (continuous_const.sub continuous_id).max continuous_const
    have hmeas := hclip.comp_aestronglyMeasurable ht
    simpa only [v0] using
      eLpNorm_comp_addLeft_physicalBall x0 r (fun x => max (b - v (x, t)) 0) hmeas
  have hdeficitAE : ∀ᵐ t ∂volume,
      t ∈ Ioo s S →
        eLpNorm (fun y => max (b - v0 (y, t)) 0) 2
            (volume.restrict (PParabolic.euclideanBall (n := n) r)) =
          eLpNorm (fun x => max (b - v (x, t)) 0) 2
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)) :=
    (ae_restrict_iff' measurableSet_Ioo).mp hdeficitEq
  have hdeficitFilter : ∀ᶠ t in
      PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S,
      t ∈ Ioo s S →
        eLpNorm (fun y => max (b - v0 (y, t)) 0) 2
            (volume.restrict (PParabolic.euclideanBall (n := n) r)) =
          eLpNorm (fun x => max (b - v (x, t)) 0) 2
            (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r)) :=
    hdeficitAE.filter_mono
      (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_ae s S)
  have hinterval : ∀ᶠ t in
      PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S, t ∈ Ioo s S :=
    (show ∀ᶠ t in 𝓝[Ioo s S] s, t ∈ Ioo s S from self_mem_nhdsWithin).filter_mono
      (PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_le_nhdsWithin s S)
  have heq :
      (fun t => eLpNorm (fun y => max (b - v0 (y, t)) 0) 2
        (volume.restrict (PParabolic.euclideanBall (n := n) r))) =ᶠ[
          PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter s S]
      (fun t => eLpNorm (fun x => max (b - v (x, t)) 0) 2
        (volume.restrict (PParabolic.FunctionSpaces.quantitativePhysicalBall x0 r))) := by
    filter_upwards [hdeficitFilter, hinterval] with t hnormt ht
    exact hnormt ht
  have hphysical := (tendsto_congr' heq).mp hcenter
  rw [PParabolic.Equation.Internal.LocalEnergy.Weak.initialTraceFilter_eq_of_shortened hs1 hS1]
  exact hphysical

end PParabolic.Regularity.Internal.LocalEnergy
