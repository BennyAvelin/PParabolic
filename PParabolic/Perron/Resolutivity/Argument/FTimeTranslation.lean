/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Perron.Resolutivity.Argument.FCorrectionInterface
import PParabolic.Perron.Perron.EnvelopeOrderAndFiniteness
import PParabolic.Equation.Weak.OpenDomain
import PParabolic.Supersolutions.Comparison.IntrinsicTransport
import PParabolic.Obstacle.Reduction.BoundedReduction
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Argument
end Wiener.Resolutivity.Argument

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Wiener Wiener.PotentialTheory Wiener.LocalEnergy.Weak
open scoped Topology
namespace Wiener.Resolutivity.Argument

private theorem pParabolic_preimage_affine_time {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (hU : IsOpen U) (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsPParabolic p U u) (b : ℝ) :
    PParabolic.IsPParabolic p
      ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b 1 1) ⁻¹' U)
      (fun y => u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b 1 1 y)) := by
  rcases hu with ⟨hcont, hsol⟩
  rcases hsol with ⟨hloc, G, hG, heq⟩
  have hsolution : PParabolic.IsWeakSolution p U u := ⟨hloc, G, hG, heq⟩
  have hweak : PParabolic.IsWeakSupersolution p U u := by
    refine ⟨hloc, ⟨G, hG, ?_⟩⟩
    intro φ _
    rw [heq φ]
  have hmeasure : ∀ φ : PParabolic.Analysis.smoothTestSubmodule U,
      (∫ y in U, PParabolic.Equation.LocalEnergy.Weak.weakIntegrand p u G φ y) =
        ∫ y : U, φ.val y.val ∂(0 : Measure U) := by
    intro φ
    rw [heq φ]
    simp
  have htranslated := PParabolic.Equation.Internal.LocalEnergy.Weak.intrinsic_scaling_open_measure
    p U hU u hweak G hG (0 : Measure U) hmeasure 1 1 b
      (by norm_num : (0 : ℝ) < (1 : ℝ)) (by norm_num : (0 : ℝ) < (1 : ℝ))
  let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) b 1 1
  have hsol' : PParabolic.IsWeakSolution p (T ⁻¹' U) (fun y => u (T y)) := by
    have h := htranslated.2.1 hsolution
    simpa [T, PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime] using h
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph
    (0 : PParabolic.Space n) b (by norm_num : (0 : ℝ) < (1 : ℝ))
      (by norm_num : (0 : ℝ) < (1 : ℝ))
  have hTcont : Continuous T := by
    change Continuous (⇑e)
    exact e.continuous
  refine ⟨hcont.comp hTcont.continuousOn (by intro y hy; exact hy), hsol'⟩

private theorem shift_nhdsWithin {α β : Type} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) (x : α) (s : Set α) :
    Filter.map e (𝓝[s] x) = 𝓝[e '' s] (e x) := by
  rw [map_nhdsWithin, nhdsWithin_eq]
  apply le_antisymm
  · apply le_iInf
    intro t
    apply le_iInf
    intro ht
    let t' := e ⁻¹' t
    have ht' : x ∈ t' ∧ IsOpen t' := ⟨by simpa [t'] using ht.1, ht.2.preimage e.continuous⟩
    have himage : e '' (t' ∩ s) = t ∩ e '' s := by
      ext y
      constructor
      · rintro ⟨a, ⟨ha, has⟩, rfl⟩
        exact ⟨by simpa [t'] using ha, ⟨a, has, rfl⟩⟩
      · rintro ⟨hy, a, has, rfl⟩
        exact ⟨a, ⟨by simpa [t'] using hy, has⟩, rfl⟩
    calc
      (⨅ a ∈ {a | x ∈ a ∧ IsOpen a}, Filter.principal (e '' (a ∩ s))) ≤
          Filter.principal (e '' (t' ∩ s)) := iInf_le_of_le t' (iInf_le_of_le ht' le_rfl)
      _ = Filter.principal (t ∩ e '' s) := by rw [himage]
  · apply le_iInf
    intro t
    apply le_iInf
    intro ht
    let t' := e '' t
    have ht' : e x ∈ t' ∧ IsOpen t' := ⟨⟨x, ht.1, rfl⟩, e.isOpenMap t ht.2⟩
    have himage : t' ∩ e '' s = e '' (t ∩ s) := by
      ext y
      constructor
      · rintro ⟨⟨a, ha, hay⟩, b, hb, hby⟩
        have hab : a = b := e.injective (hay.trans hby.symm)
        subst b
        exact ⟨a, ⟨ha, hb⟩, hby⟩
      · rintro ⟨a, ⟨ha, has⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, a, has, rfl⟩
    calc
      (⨅ a ∈ {a | e x ∈ a ∧ IsOpen a}, Filter.principal (a ∩ e '' s)) ≤
          Filter.principal (t' ∩ e '' s) := iInf_le_of_le t' (iInf_le_of_le ht' le_rfl)
      _ = Filter.principal (e '' (t ∩ s)) := by rw [himage]

private theorem limsup_map_homeomorph {α β : Type} (e : α ≃ β)
    (f : β → EReal) (F : Filter α) :
    Filter.limsup f (Filter.map e F) = Filter.limsup (fun x => f (e x)) F := by
  rw [Filter.limsup_eq_iInf_iSup, Filter.limsup_eq_iInf_iSup]
  apply le_antisymm
  · apply le_iInf
    intro t
    apply le_iInf
    intro ht
    have hs : e '' t ∈ Filter.map e F := by
      rw [Filter.mem_map]
      simpa using ht
    have hinner : (⨆ y ∈ e '' t, f y) = ⨆ x ∈ t, f (e x) := by
      apply le_antisymm
      · apply iSup_le
        intro y
        apply iSup_le
        intro hy
        rcases hy with ⟨x, hx, rfl⟩
        exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
      · apply iSup_le
        intro x
        apply iSup_le
        intro hx
        exact le_iSup_of_le (e x) (le_iSup_of_le ⟨x, hx, rfl⟩ le_rfl)
    calc
      (⨅ s ∈ Filter.map e F, ⨆ y ∈ s, f y) ≤ ⨆ y ∈ e '' t, f y :=
        iInf_le_of_le (e '' t) (iInf_le_of_le hs le_rfl)
      _ = ⨆ x ∈ t, f (e x) := hinner
  · apply le_iInf
    intro s
    apply le_iInf
    intro hs
    have ht : e ⁻¹' s ∈ F := by
      rw [← Filter.mem_map]
      simpa using hs
    have hinner : (⨆ y ∈ s, f y) = ⨆ x ∈ e ⁻¹' s, f (e x) := by
      apply le_antisymm
      · apply iSup_le
        intro y
        apply iSup_le
        intro hy
        exact le_iSup_of_le (e.symm y) (le_iSup_of_le (by simpa using hy) (by simp))
      · apply iSup_le
        intro x
        apply iSup_le
        intro hx
        exact le_iSup_of_le (e x) (le_iSup_of_le hx (by simp))
    calc
      (⨅ t ∈ F, ⨆ x ∈ t, f (e x)) ≤ ⨆ x ∈ e ⁻¹' s, f (e x) :=
        iInf_le_of_le (e ⁻¹' s) (iInf_le_of_le ht le_rfl)
      _ = ⨆ y ∈ s, f y := hinner.symm

private theorem liminf_map_homeomorph {α β : Type} (e : α ≃ β)
    (f : β → EReal) (F : Filter α) :
    Filter.liminf f (Filter.map e F) = Filter.liminf (fun x => f (e x)) F := by
  rw [Filter.liminf_eq_iSup_iInf, Filter.liminf_eq_iSup_iInf]
  apply le_antisymm
  · apply iSup_le
    intro s
    apply iSup_le
    intro hs
    have ht : e ⁻¹' s ∈ F := by
      rw [← Filter.mem_map]
      simpa using hs
    have hinner : (⨅ y ∈ s, f y) = ⨅ x ∈ e ⁻¹' s, f (e x) := by
      apply le_antisymm
      · apply le_iInf
        intro x
        apply le_iInf
        intro hx
        exact iInf_le_of_le (e x) (iInf_le_of_le hx le_rfl)
      · apply le_iInf
        intro y
        apply le_iInf
        intro hy
        exact iInf_le_of_le (e.symm y) (iInf_le_of_le (by simpa using hy) (by simp))
    calc
      (⨅ y ∈ s, f y) = ⨅ x ∈ e ⁻¹' s, f (e x) := hinner
      _ ≤ ⨆ t ∈ F, ⨅ x ∈ t, f (e x) :=
        le_iSup_of_le (e ⁻¹' s) (le_iSup_of_le ht le_rfl)
  · apply iSup_le
    intro t
    apply iSup_le
    intro ht
    have hs : e '' t ∈ Filter.map e F := by
      rw [Filter.mem_map]
      simpa using ht
    have hinner : (⨅ y ∈ e '' t, f y) = ⨅ x ∈ t, f (e x) := by
      apply le_antisymm
      · apply le_iInf
        intro x
        apply le_iInf
        intro hx
        exact iInf_le_of_le (e x) (iInf_le_of_le ⟨x, hx, rfl⟩ le_rfl)
      · apply le_iInf
        intro y
        apply le_iInf
        intro hy
        rcases hy with ⟨x, hx, hxy⟩
        calc
          (⨅ x ∈ t, f (e x)) ≤ f (e x) := iInf_le_of_le x (iInf_le_of_le hx le_rfl)
          _ = f y := by rw [hxy]
    calc
      (⨅ x ∈ t, f (e x)) = ⨅ y ∈ e '' t, f y := hinner.symm
      _ ≤ ⨆ s ∈ Filter.map e F, ⨅ y ∈ s, f y :=
        le_iSup_of_le (e '' t) (le_iSup_of_le hs le_rfl)

private theorem shift_superparabolic_preimage {n : ℕ} (p : PParabolic.Exponent)
    (U : Set (PParabolic.Space n × ℝ)) (v : PParabolic.Space n × ℝ → EReal) (τ : ℝ)
    (hv : PParabolic.IsSuperparabolic p U v) :
    PParabolic.IsSuperparabolic p
    ((PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) τ 1 1) ⁻¹' U)
      (fun z => v (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) τ 1 1 z)) := by
  classical
  let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) τ 1 1
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) τ
    (by norm_num : (0 : ℝ) < (1 : ℝ)) (by norm_num : (0 : ℝ) < (1 : ℝ))
  let V := T ⁻¹' U
  change LowerSemicontinuousOn v U ∧
    (∀ z ∈ U, v z ≠ ⊥) ∧
    U ⊆ closure {z | z ∈ U ∧ v z ≠ ⊤} ∧
    (∀ a b s t, (∀ i, a i < b i) → s < t →
      closure (PParabolic.Analysis.Comparison.comparisonBox a b s t) ⊆ U →
      ∀ h, ContinuousOn h (closure (PParabolic.Analysis.Comparison.comparisonBox a b s t)) →
        PParabolic.IsPParabolic p
          (PParabolic.Analysis.Comparison.comparisonBox a b s t) h →
        (∀ z ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b s t, (h z : EReal) ≤ v z) →
        ∀ z ∈ PParabolic.Analysis.Comparison.comparisonBox a b s t, (h z : EReal) ≤ v z) at hv
  rcases hv with ⟨hls, hbot, hfinite, hcompare⟩
  have hTmaps : Set.MapsTo T V U := fun _ hz => hz
  have hls' : LowerSemicontinuousOn (fun z => v (T z)) V :=
    hls.comp e.continuous.continuousOn hTmaps
  let S : Set (PParabolic.Space n × ℝ) := {y | y ∈ U ∧ v y ≠ ⊤}
  let S' : Set (PParabolic.Space n × ℝ) := {z | z ∈ V ∧ v (T z) ≠ ⊤}
  have hS : S' = e ⁻¹' S := by
    ext z
    simp [S, S', V, T, e, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime]
  have himageS : e '' S' = S := by
    rw [hS]
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      rw [← hxy]
      exact hx
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      simpa using hy
  have himageClosure : e '' closure S' = closure S := by
    rw [e.image_closure, himageS]
  refine ⟨hls', ?_, ?_, ?_⟩
  · intro z hz hbotz
    exact hbot (T z) hz hbotz
  · intro z hz
    have hzU : T z ∈ U := by change z ∈ V at hz; exact hz
    have hzS : T z ∈ closure S := hfinite hzU
    have hzimage : T z ∈ e '' closure S' := by rw [himageClosure]; exact hzS
    rcases hzimage with ⟨y, hy, hzy⟩
    have heq : e y = e z := by simpa [T, e] using hzy
    have hyz : y = z := e.injective heq
    change z ∈ closure S'
    simpa [hyz] using hy
  · intro a b s t hab hst hQincl h hcont hpar hbd z hz
    let Q := PParabolic.Analysis.Comparison.comparisonBox a b s t
    let Q' := PParabolic.Analysis.Comparison.comparisonBox a b (s + τ) (t + τ)
    have hspace : ∀ i, a i < b i := hab
    have htime : s + τ < t + τ := by linarith
    have hgeom := PParabolic.Supersolutions.Internal.Comparison.intrinsic_box_boundary_transport_source
      p 1 1 τ (by norm_num) (by norm_num) a b hab s t hst
    have hbox : e '' Q = Q' := by
      simpa [Q, Q', e, T, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime,
        add_comm] using hgeom.1
    have hbdry : e '' PParabolic.Analysis.Comparison.comparisonBoundary a b s t =
        PParabolic.Analysis.Comparison.comparisonBoundary a b (s + τ) (t + τ) := by
      simpa [e, T, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime,
        add_comm] using hgeom.2
    have hclosure : e '' closure Q = closure Q' := by
      rw [e.image_closure, hbox]
    have hQ'U : closure Q' ⊆ U := by
      intro y hy
      have hyimage : y ∈ e '' closure Q := by rw [hclosure]; exact hy
      rcases hyimage with ⟨x, hx, hxy⟩
      have hxV : x ∈ V := hQincl hx
      change T x ∈ U at hxV
      have heq : e x = T x := by simp [e, T]
      rw [← heq, hxy] at hxV
      exact hxV
    let h' : PParabolic.Space n × ℝ → ℝ := fun y => h (e.symm y)
    have h'cont : ContinuousOn h' (closure Q') := by
      apply hcont.comp e.symm.continuous.continuousOn
      intro y hy
      have hyimage : y ∈ e '' closure Q := by rw [hclosure]; exact hy
      rcases hyimage with ⟨x, hx, hxy⟩
      have : e.symm y = x := e.injective (by rw [e.apply_symm_apply, hxy])
      simpa [this] using hx
    have h'par : PParabolic.IsPParabolic p Q' h' := by
      have hQopen : IsOpen Q := (PParabolic.Equation.Internal.Comparison.spatialBox_isOpen a b).prod isOpen_Ioo
      have htrans := pParabolic_preimage_affine_time p Q hQopen h hpar (-τ)
      -- The time-shifted box is the preimage under the inverse translation.
      have hpre :
          (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) (-τ) 1 1) ⁻¹' Q = Q' := by
        ext y
        rcases y with ⟨x, r⟩
        simp only [Set.mem_preimage, Q, Q', PParabolic.Analysis.Comparison.comparisonBox,
          PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
          PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime,
          zero_add, one_smul, one_mul]
        constructor
        · rintro ⟨hx, h1, h2⟩
          exact ⟨hx, by linarith, by linarith⟩
        · rintro ⟨hx, h1, h2⟩
          exact ⟨hx, by linarith, by linarith⟩
      rw [hpre] at htrans
      have hfun :
          (fun y => h (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime
            (0 : PParabolic.Space n) (-τ) 1 1 y)) = h' := by
        funext ⟨x, r⟩
        simp only [h', e, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply,
          PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
          PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime,
          zero_add, sub_zero, one_smul, one_mul, inv_one]
        congr 1
        all_goals ring_nf
      rw [← hfun]
      exact htrans
    have h'bd : ∀ y ∈ PParabolic.Analysis.Comparison.comparisonBoundary a b (s + τ) (t + τ),
        (h' y : EReal) ≤ v y := by
      intro y hy
      have hyimage : y ∈ e '' PParabolic.Analysis.Comparison.comparisonBoundary a b s t := by
        rw [hbdry]
        exact hy
      rcases hyimage with ⟨x, hx, hxy⟩
      have hval : h' y = h x := by
        dsimp [h']
        rw [← hxy, e.symm_apply_apply]
      have hbound := hbd x hx
      change (h x : EReal) ≤ v (T x) at hbound
      calc
        (h' y : EReal) = (h x : EReal) := by rw [hval]
        _ ≤ v (T x) := hbound
        _ = v y := by rw [← hxy]; simp [e, T]
    have hresult := hcompare a b (s + τ) (t + τ) hab htime hQ'U h' h'cont h'par h'bd
    have hzy : e z ∈ Q' := by
      have hz' : z ∈ Q := by simpa [Q] using hz
      rw [← hbox]
      exact ⟨z, hz', rfl⟩
    have hle : (h' (e z) : EReal) ≤ v (e z) := hresult (e z) hzy
    have hval : h' (e z) = h z := by simp [h']
    rw [hval] at hle
    simpa [e, T] using hle

/-- Exact covariance of the literal full-boundary envelopes under a time shift. -/
theorem _root_.PParabolic.Perron.Internal.Resolutivity.Argument.source_time_translation {n : ℕ} (_hn : 1 ≤ n) (p : PParabolic.Exponent)
    (Θ : Set (PParabolic.Space n × ℝ)) (_hΘne : Θ.Nonempty) (_hΘ : IsOpen Θ)
    (_hΘb : Bornology.IsBounded Θ) (τ : ℝ) (f : C(frontier Θ, ℝ)) :
    ∃ g : C(frontier (PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ), ℝ),
      (∀ ζ : frontier Θ,
        (ζ.val.1, ζ.val.2 + τ) ∈ frontier (PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ)) ∧
      (∀ (ζ : frontier Θ) (hz : (ζ.val.1, ζ.val.2 + τ) ∈
          frontier (PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ)),
        g ⟨(ζ.val.1, ζ.val.2 + τ), hz⟩ = f ζ) ∧
      (∀ z ∈ Θ,
        PParabolic.lowerPerronEnvelope p (PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ) g
          (z.1, z.2 + τ) = PParabolic.lowerPerronEnvelope p Θ f z ∧
        PParabolic.upperPerronEnvelope p (PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ) g
          (z.1, z.2 + τ) = PParabolic.upperPerronEnvelope p Θ f z) := by
  classical
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph (0 : PParabolic.Space n) τ
    (by norm_num : (0 : ℝ) < (1 : ℝ)) (by norm_num : (0 : ℝ) < (1 : ℝ))
  let V := PParabolic.Perron.Internal.Resolutivity.Argument.translatedSourceDomain τ Θ
  have himage : e '' Θ = V := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z, hz, ?_⟩
      simp [e,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime, add_comm]
    · rintro ⟨z, hz, hzy⟩
      refine ⟨z, hz, ?_⟩
      simpa [e,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime, add_comm] using hzy
  have hfront : e '' frontier Θ = frontier V := by
    rw [← himage]
    exact e.image_frontier Θ
  have hfrontPointE (ζ : frontier Θ) : e ζ.val ∈ frontier V := by
    rw [← hfront]
    exact ⟨ζ.val, ζ.property, rfl⟩
  have hTminus (y : PParabolic.Space n × ℝ) :
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) (-τ) 1 1 y = e.symm y := by
    rcases y with ⟨x, t⟩
    simp [e, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime]
    ring_nf
  have hpreimage :
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) (-τ) 1 1) ⁻¹' Θ = V := by
    rw [← himage]
    ext y
    constructor
    · intro hy
      have hy' : e.symm y ∈ Θ := by simpa [hTminus] using hy
      exact ⟨e.symm y, hy', e.apply_symm_apply y⟩
    · rintro ⟨x, hx, hxy⟩
      have hs : e.symm y = x := by rw [← hxy, e.symm_apply_apply]
      have : PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) (-τ) 1 1 y = x :=
        (hTminus y).trans hs
      simpa [this] using hx
  have hpreimageBack :
      (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) τ 1 1) ⁻¹' V = Θ := by
    ext y
    change e y ∈ V ↔ y ∈ Θ
    rw [← himage]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have hxy' : x = y := e.injective hxy
      exact hxy'.symm ▸ hx
    · intro hy
      exact ⟨y, hy, rfl⟩
  let sourceFront : frontier V → frontier Θ := fun ζ =>
    ⟨e.symm ζ.val, by
      have hz : ζ.val ∈ e '' frontier Θ := by rw [hfront]; exact ζ.property
      rcases hz with ⟨x, hx, hxeq⟩
      have heq : e.symm ζ.val = x := by rw [← hxeq, e.symm_apply_apply]
      simpa [heq] using hx⟩
  have hsourceFrontCont : Continuous sourceFront := by
    apply Continuous.subtype_mk
    exact e.symm.continuous.comp continuous_subtype_val
  let sourceFrontMap : C(frontier V, frontier Θ) := ⟨sourceFront, hsourceFrontCont⟩
  let g : C(frontier V, ℝ) := f.comp sourceFrontMap
  let shiftFun : (PParabolic.Space n × ℝ → EReal) → (PParabolic.Space n × ℝ → EReal) :=
    fun u y => u (e.symm y)
  have hsourceForward (u : PParabolic.Space n × ℝ → EReal)
      (hu : PParabolic.IsSuperparabolic p Θ u) :
      PParabolic.IsSuperparabolic p V (shiftFun u) := by
    have h := Wiener.Resolutivity.Argument.shift_superparabolic_preimage p Θ u (-τ) hu
    rw [hpreimage] at h
    have hfun : (fun y => u (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime
        (0 : PParabolic.Space n) (-τ) 1 1 y)) = shiftFun u := by
      funext y
      simp [shiftFun, hTminus]
    rw [hfun] at h
    exact h
  have htargetBackward (u : PParabolic.Space n × ℝ → EReal)
      (hu : PParabolic.IsSuperparabolic p V (shiftFun u)) :
      PParabolic.IsSuperparabolic p Θ u := by
    have h := Wiener.Resolutivity.Argument.shift_superparabolic_preimage p V (shiftFun u) τ hu
    rw [hpreimageBack] at h
    have hfun : (fun z => shiftFun u
        (PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime (0 : PParabolic.Space n) τ 1 1 z)) = u := by
      funext z
      simp [shiftFun, e, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTimeHomeomorph_symm_apply,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
        PParabolic.Equation.LocalEnergy.Scaling.affineTime]
    rw [hfun] at h
    exact h
  have hfrontPoint (ζ : frontier Θ) :
      (ζ.val.1, ζ.val.2 + τ) ∈ frontier V := by
    have hmap : e ζ.val ∈ frontier V := hfrontPointE ζ
    simpa [e,
      PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime, PParabolic.Equation.LocalEnergy.Scaling.affineSpace,
      PParabolic.Equation.LocalEnergy.Scaling.affineTime, add_comm] using hmap
  have hboundaryValue (ζ : frontier Θ)
      (hz : (ζ.val.1, ζ.val.2 + τ) ∈ frontier V) :
      g ⟨(ζ.val.1, ζ.val.2 + τ), hz⟩ = f ζ := by
    have heq : e ζ.val = (ζ.val.1, ζ.val.2 + τ) := by
      ext <;> simp [e, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime, add_comm]
    change f (sourceFront ⟨(ζ.val.1, ζ.val.2 + τ), hz⟩) = f ζ
    congr 1
    apply Subtype.ext
    change e.symm (ζ.val.1, ζ.val.2 + τ) = ζ.val
    rw [← heq]
    exact e.symm_apply_apply ζ.val
  have hboundaryValueE (ζ : frontier Θ) :
      g ⟨e ζ.val, hfrontPointE ζ⟩ = f ζ := by
    have heq : e ζ.val = (ζ.val.1, ζ.val.2 + τ) := by
      ext <;> simp [e, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime, add_comm]
    have hp : (⟨e ζ.val, hfrontPointE ζ⟩ : frontier V) =
        ⟨(ζ.val.1, ζ.val.2 + τ), hfrontPoint ζ⟩ := by
      apply Subtype.ext
      exact heq
    rw [hp]
    exact hboundaryValue ζ (hfrontPoint ζ)
  have hlimsupShift (u : PParabolic.Space n × ℝ → EReal) (ζ : frontier Θ) :
      Filter.limsup (shiftFun u) (𝓝[V] (e ζ.val)) =
        Filter.limsup u (𝓝[Θ] ζ.val) := by
    have hfilt : Filter.map e (𝓝[Θ] ζ.val) = 𝓝[V] (e ζ.val) := by
      rw [Wiener.Resolutivity.Argument.shift_nhdsWithin, himage]
    calc
      Filter.limsup (shiftFun u) (𝓝[V] (e ζ.val)) =
          Filter.limsup (shiftFun u) (Filter.map e (𝓝[Θ] ζ.val)) := by rw [← hfilt]
      _ = Filter.limsup (fun x => shiftFun u (e x)) (𝓝[Θ] ζ.val) :=
        Wiener.Resolutivity.Argument.limsup_map_homeomorph e.toEquiv (shiftFun u) (𝓝[Θ] ζ.val)
      _ = Filter.limsup u (𝓝[Θ] ζ.val) := by congr 1; funext x; simp [shiftFun]
  have hliminfShift (u : PParabolic.Space n × ℝ → EReal) (ζ : frontier Θ) :
      Filter.liminf (shiftFun u) (𝓝[V] (e ζ.val)) =
        Filter.liminf u (𝓝[Θ] ζ.val) := by
    have hfilt : Filter.map e (𝓝[Θ] ζ.val) = 𝓝[V] (e ζ.val) := by
      rw [Wiener.Resolutivity.Argument.shift_nhdsWithin, himage]
    calc
      Filter.liminf (shiftFun u) (𝓝[V] (e ζ.val)) =
          Filter.liminf (shiftFun u) (Filter.map e (𝓝[Θ] ζ.val)) := by rw [← hfilt]
      _ = Filter.liminf (fun x => shiftFun u (e x)) (𝓝[Θ] ζ.val) :=
        Wiener.Resolutivity.Argument.liminf_map_homeomorph e.toEquiv (shiftFun u) (𝓝[Θ] ζ.val)
      _ = Filter.liminf u (𝓝[Θ] ζ.val) := by congr 1; funext x; simp [shiftFun]
  have hlowerForward (u : PParabolic.Space n × ℝ → EReal)
      (hu : u ∈ PParabolic.lowerPerronClass p Θ f) :
      shiftFun u ∈ PParabolic.lowerPerronClass p V g := by
    rcases hu with ⟨hsub, ⟨c, hc⟩, hbd⟩
    change PParabolic.IsSuperparabolic p Θ (fun z => -u z) at hsub
    have hsub' := hsourceForward (fun z => -u z) hsub
    refine ⟨?_, ⟨c, ?_⟩, ?_⟩
    · change PParabolic.IsSuperparabolic p V (fun z => -(shiftFun u) z)
      simpa [shiftFun] using hsub'
    · intro y hy
      have hx : e.symm y ∈ Θ := by
        have hym : y ∈ e '' Θ := by
          have hh := hy
          rw [← himage] at hh
          exact hh
        rcases hym with ⟨x, hx, hxy⟩
        have : e.symm y = x := by rw [← hxy, e.symm_apply_apply]
        simpa [this] using hx
      simpa [shiftFun] using hc (e.symm y) hx
    · intro η
      let ζ : frontier Θ := sourceFront η
      have heq : e ζ.val = η.val := by
        dsimp [ζ, sourceFront]
        exact e.apply_symm_apply η.val
      have hlim := hlimsupShift u ζ
      rw [heq] at hlim
      have hval : g η = f ζ := by
        simp [g, sourceFrontMap, sourceFront, ζ, e]
      rw [hlim, hval]
      exact hbd ζ
  have hlowerBackward (u : PParabolic.Space n × ℝ → EReal)
      (hu : shiftFun u ∈ PParabolic.lowerPerronClass p V g) :
      u ∈ PParabolic.lowerPerronClass p Θ f := by
    rcases hu with ⟨hsub, ⟨c, hc⟩, hbd⟩
    change PParabolic.IsSuperparabolic p V (fun z => -(shiftFun u) z) at hsub
    have hsub' := htargetBackward (fun z => -u z) (by simpa [shiftFun] using hsub)
    refine ⟨?_, ⟨c, ?_⟩, ?_⟩
    · simpa only [PParabolic.IsSubparabolic] using hsub'
    · intro x hx
      have hy : e x ∈ V := by
        rw [← himage]
        exact ⟨x, hx, rfl⟩
      have hbound := hc (e x) hy
      simpa [shiftFun] using hbound
    · intro ζ
      have hlim := hlimsupShift u ζ
      have hval : g ⟨e ζ.val, hfrontPointE ζ⟩ = f ζ := hboundaryValueE ζ
      rw [← hlim, ← hval]
      exact hbd ⟨e ζ.val, hfrontPointE ζ⟩
  have hupperForward (u : PParabolic.Space n × ℝ → EReal)
      (hu : u ∈ PParabolic.upperPerronClass p Θ f) :
      shiftFun u ∈ PParabolic.upperPerronClass p V g := by
    rcases hu with ⟨hsup, ⟨c, hc⟩, hbd⟩
    have hsup' := hsourceForward u hsup
    refine ⟨hsup', ⟨c, ?_⟩, ?_⟩
    · intro y hy
      have hx : e.symm y ∈ Θ := by
        have hym : y ∈ e '' Θ := by
          have hh := hy
          rw [← himage] at hh
          exact hh
        rcases hym with ⟨x, hx, hxy⟩
        have : e.symm y = x := by rw [← hxy, e.symm_apply_apply]
        simpa [this] using hx
      simpa [shiftFun] using hc (e.symm y) hx
    · intro η
      let ζ : frontier Θ := sourceFront η
      have heq : e ζ.val = η.val := by
        dsimp [ζ, sourceFront]
        exact e.apply_symm_apply η.val
      have hlim := hliminfShift u ζ
      rw [heq] at hlim
      have hval : g η = f ζ := by simp [g, sourceFrontMap, sourceFront, ζ, e]
      rw [hlim, hval]
      exact hbd ζ
  have hupperBackward (u : PParabolic.Space n × ℝ → EReal)
      (hu : shiftFun u ∈ PParabolic.upperPerronClass p V g) :
      u ∈ PParabolic.upperPerronClass p Θ f := by
    rcases hu with ⟨hsup, ⟨c, hc⟩, hbd⟩
    have hsup' := htargetBackward u hsup
    refine ⟨hsup', ⟨c, ?_⟩, ?_⟩
    · intro x hx
      have hbound := hc (e x) (by
        rw [← himage]
        exact ⟨x, hx, rfl⟩)
      simpa [shiftFun] using hbound
    · intro ζ
      have hlim := hliminfShift u ζ
      have hval : g ⟨e ζ.val, hfrontPointE ζ⟩ = f ζ := hboundaryValueE ζ
      rw [← hlim, ← hval]
      exact hbd ⟨e ζ.val, hfrontPointE ζ⟩
  refine ⟨g, ?_, ?_, ?_⟩
  · intro ζ
    exact hfrontPoint ζ
  · intro ζ hz
    exact hboundaryValue ζ hz
  · intro z hz
    have hpoint : e z = (z.1, z.2 + τ) := by
      rcases z with ⟨x, t⟩
      simp [e, PParabolic.Equation.LocalEnergy.Scaling.affineSpaceTime,
        PParabolic.Equation.LocalEnergy.Scaling.affineSpace, PParabolic.Equation.LocalEnergy.Scaling.affineTime, add_comm]
    rw [← hpoint]
    constructor
    · change PParabolic.lowerPerronEnvelope p V g (e z) =
        PParabolic.lowerPerronEnvelope p Θ f z
      simp only [PParabolic.lowerPerronEnvelope,
        PParabolic.lowerPerronClass]
      apply le_antisymm
      · apply iSup_le
        intro w
        let uval := fun x => w.1 (e x)
        have hw := w.2
        change (fun y => w.1 y) ∈ PParabolic.lowerPerronClass p V g at hw
        have hshift : shiftFun uval ∈ PParabolic.lowerPerronClass p V g := by
          have heq : shiftFun uval = fun y => w.1 y := by
            funext y
            simp [uval, shiftFun]
          rw [heq]
          exact hw
        let u : PParabolic.lowerPerronClass p Θ f :=
          ⟨uval, hlowerBackward uval hshift⟩
        calc
          w.1 (e z) = u.1 z := rfl
          _ ≤ ⨆ q : PParabolic.lowerPerronClass p Θ f, q.1 z :=
            le_iSup_of_le u le_rfl
      · apply iSup_le
        intro u
        let wval := shiftFun u.1
        have hw : wval ∈ PParabolic.lowerPerronClass p V g :=
          hlowerForward u.1 u.2
        exact le_iSup_of_le (⟨wval, hw⟩ : PParabolic.lowerPerronClass p V g)
          (by simp [wval, shiftFun])
    · change PParabolic.upperPerronEnvelope p V g (e z) =
        PParabolic.upperPerronEnvelope p Θ f z
      simp only [PParabolic.upperPerronEnvelope,
        PParabolic.upperPerronClass]
      apply le_antisymm
      · apply le_iInf
        intro u
        let wval := shiftFun u.1
        have hw : wval ∈ PParabolic.upperPerronClass p V g :=
          hupperForward u.1 u.2
        let w : PParabolic.upperPerronClass p V g := ⟨wval, hw⟩
        calc
          (⨅ q : PParabolic.upperPerronClass p V g, q.1 (e z)) ≤ w.1 (e z) :=
            iInf_le_of_le w le_rfl
          _ = u.1 z := by simp [w, wval, shiftFun]
      · apply le_iInf
        intro w
        let uval := fun x => w.1 (e x)
        have hw := w.2
        change (fun y => w.1 y) ∈ PParabolic.upperPerronClass p V g at hw
        have hshift : shiftFun uval ∈ PParabolic.upperPerronClass p V g := by
          have heq : shiftFun uval = fun y => w.1 y := by
            funext y
            simp [uval, shiftFun]
          rw [heq]
          exact hw
        let u : PParabolic.upperPerronClass p Θ f :=
          ⟨uval, hupperBackward uval hshift⟩
        calc
          (⨅ q : PParabolic.upperPerronClass p Θ f, q.1 z) ≤ u.1 z :=
            iInf_le_of_le u le_rfl
          _ = w.1 (e z) := rfl

end Wiener.Resolutivity.Argument
end
