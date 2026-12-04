/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Scaling.SpatialGradient
public import PParabolic.Equation.Scaling.Norms
public import PParabolic.Equation.Weak.RawOpen
public import Mathlib.MeasureTheory.Measure.WithDensity
namespace Wiener
end Wiener

public section
noncomputable section
open Set MeasureTheory
open Classical
open scoped ENNReal
namespace Wiener

private theorem affine_slice_weak_gradient_transport {n : ℕ}
    (D : Set (PParabolic.Space n)) (y : PParabolic.Space n) (ρ A τ : ℝ)
    (hρ : 0 < ρ) (hA : 0 < A)
    (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
    (hweak : PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u (x, τ))
      (fun x i => G (x, τ) i)) :
    PParabolic.FunctionSpaces.HasWeakGradientOn ((fun z : PParabolic.Space n => y + ρ • z) ⁻¹' D)
      (fun z => A * u (y + ρ • z, τ))
      (fun z i => (ρ * A) * G (y + ρ • z, τ) i) := by
  have hs := PParabolic.Equation.Internal.LocalEnergy.Scaling.hasWeakGradientOn_scaled hweak y
    (R := ρ) (K := A⁻¹) hρ (inv_pos.mpr hA)
  simpa [div_eq_mul_inv, mul_assoc] using hs

private theorem affine_compact_time_bounds {a b : ℝ} (hab : a ≤ b)
    (dt A : ℝ → ℝ)
    (hdt : ContinuousOn dt (Icc a b))
    (hdtpos : ∀ τ ∈ Icc a b, 0 < dt τ)
    (hA : ContinuousOn A (Icc a b))
    (hApos : ∀ τ ∈ Icc a b, 0 < A τ) :
    ∃ m Astar : ℝ, 0 < m ∧ 0 < Astar ∧
      (∃ τm τM, τm ∈ Icc a b ∧ τM ∈ Icc a b ∧
        m = dt τm ∧ Astar = A τM) ∧
      (∀ τ ∈ Icc a b, m ≤ dt τ ∧ A τ ≤ Astar) := by
  have hI : IsCompact (Icc a b) := isCompact_Icc
  have hInonempty : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
  obtain ⟨τm, hτm, hmin⟩ := hI.exists_isMinOn hInonempty hdt
  obtain ⟨τM, hτM, hmax⟩ := hI.exists_isMaxOn hInonempty hA
  refine ⟨dt τm, A τM, hdtpos τm hτm, hApos τM hτM,
    ⟨⟨τm, τM, hτm, hτM, rfl, rfl⟩, ?_⟩⟩
  intro τ hτ
  exact ⟨hmin hτ, hmax hτ⟩

private theorem map_time_interval_with_derivative {a b : ℝ} (f f' : ℝ → ℝ)
    (hder : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hmono : StrictMonoOn f (Ioo a b)) :
    Measure.map f ((volume.restrict (Ioo a b)).withDensity
      (fun x => ENNReal.ofReal |f' x|)) = volume.restrict (f '' Ioo a b) := by
  have hinj : Set.InjOn f (Ioo a b) := by
    intro x hx y hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (ne_of_lt (hmono hx hy hlt)) hxy
    · exact (ne_of_lt (hmono hy hx hgt)) hxy.symm
  simpa only [ContinuousLinearMap.det_toSpanSingleton] using
    MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar volume
      measurableSet_Ioo.nullMeasurableSet
      (fun x (_hx : x ∈ Ioo a b) => (hder x _hx).hasDerivWithinAt.hasFDerivWithinAt)
      hinj

private theorem time_interval_quasiMeasurePreserving {a b : ℝ} (f f' : ℝ → ℝ)
    (hf : Measurable f)
    (hder : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hmono : StrictMonoOn f (Ioo a b))
    (hweight : AEMeasurable (fun x => ENNReal.ofReal |f' x|)
      (volume.restrict (Ioo a b)))
    (hweightpos : ∀ᵐ x ∂volume.restrict (Ioo a b),
      ENNReal.ofReal |f' x| ≠ 0) :
    Measure.QuasiMeasurePreserving f (volume.restrict (Ioo a b))
      (volume.restrict (f '' Ioo a b)) := by
  have hAC := (withDensity_absolutelyContinuous' hweight hweightpos).map hf
  rw [map_time_interval_with_derivative f f' hder hmono] at hAC
  exact ⟨hf, hAC⟩

private theorem map_time_set_with_derivative {I : Set ℝ} (hI : MeasurableSet I)
    (f f' : ℝ → ℝ) (hder : ∀ x ∈ I, HasDerivAt f (f' x) x)
    (hinj : Set.InjOn f I) :
    Measure.map f ((volume.restrict I).withDensity
      (fun x => ENNReal.ofReal |f' x|)) = volume.restrict (f '' I) := by
  simpa only [ContinuousLinearMap.det_toSpanSingleton] using
    MeasureTheory.map_withDensity_abs_det_fderiv_eq_addHaar volume hI.nullMeasurableSet
      (fun x (_hx : x ∈ I) => (hder x _hx).hasDerivWithinAt.hasFDerivWithinAt) hinj

private theorem time_set_quasiMeasurePreserving {I : Set ℝ} (hI : MeasurableSet I)
    (f f' : ℝ → ℝ) (hf : Measurable f)
    (hder : ∀ x ∈ I, HasDerivAt f (f' x) x)
    (hinj : Set.InjOn f I)
    (hweight : AEMeasurable (fun x => ENNReal.ofReal |f' x|)
      (volume.restrict I))
    (hweightpos : ∀ᵐ x ∂volume.restrict I,
      ENNReal.ofReal |f' x| ≠ 0) :
    Measure.QuasiMeasurePreserving f (volume.restrict I)
      (volume.restrict (f '' I)) := by
  have hAC := (withDensity_absolutelyContinuous' hweight hweightpos).map hf
  rw [map_time_set_with_derivative hI f f' hder hinj] at hAC
  exact ⟨hf, hAC⟩

theorem _root_.PParabolic.Regularity.Internal.affine_space_time_quasiMeasurePreserving_on_sets {n : ℕ}
    (y : PParabolic.Space n) {ρ : ℝ} (hρ : 0 < ρ)
    {I J : Set ℝ} (hI : MeasurableSet I)
    (f df : ℝ → ℝ) (hf : Measurable f)
    (hinj : Set.InjOn f I) (himage : f '' I = J)
    (hder : ∀ τ ∈ I, HasDerivAt f (df τ) τ)
    (hweight : AEMeasurable (fun τ => ENNReal.ofReal |df τ|)
      (volume.restrict I))
    (hweightpos : ∀ᵐ τ ∂volume.restrict I,
      ENNReal.ofReal |df τ| ≠ 0)
    (D : Set (PParabolic.Space n)) :
    Measure.QuasiMeasurePreserving
      (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, f z.2))
      ((volume.restrict D).prod (volume.restrict I))
      ((volume.restrict ((fun x : PParabolic.Space n => y + ρ • x) '' D)).prod
        (volume.restrict J)) := by
      let s : PParabolic.Space n → PParabolic.Space n := PParabolic.Equation.LocalEnergy.Scaling.affineSpace y ρ
      let D' := s '' D
      have hpre : s ⁻¹' D' = D := by
        ext x
        constructor
        · rintro ⟨z, hz, hzx⟩
          have hcoord : ρ • z = ρ • x := add_left_cancel hzx
          have hzx' : z = x := by
            have := congrArg (fun w : PParabolic.Space n => ρ⁻¹ • w) hcoord
            simpa [smul_smul, inv_mul_cancel₀ hρ.ne'] using this
          simpa [hzx'] using hz
        · intro hx
          exact ⟨x, hx, rfl⟩
      have hspaceMap0 := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict y hρ D'
      have hspaceMap : Measure.map s (volume.restrict D) =
          ENNReal.ofReal ((ρ ^ n)⁻¹) • volume.restrict D' := by
        change Measure.map s (volume.restrict (s ⁻¹' D')) = _ at hspaceMap0
        rw [hpre] at hspaceMap0
        exact hspaceMap0
      have hspace : Measure.QuasiMeasurePreserving s (volume.restrict D)
          (volume.restrict D') := by
        refine ⟨PParabolic.Equation.LocalEnergy.Scaling.measurable_affineSpace y ρ, ?_⟩
        rw [hspaceMap]
        exact Measure.smul_absolutelyContinuous
      have htime := Wiener.time_set_quasiMeasurePreserving hI f df hf hder hinj
        hweight hweightpos
      have htime' : Measure.QuasiMeasurePreserving f (volume.restrict I)
          (volume.restrict J) := by simpa only [himage] using htime
      have hprod := MeasureTheory.QuasiMeasurePreserving.prodMap hspace htime'
      change Measure.QuasiMeasurePreserving (Prod.map s f)
        ((volume.restrict D).prod (volume.restrict I))
        ((volume.restrict D').prod (volume.restrict J)) at hprod
      change Measure.QuasiMeasurePreserving (Prod.map s f)
        ((volume.restrict D).prod (volume.restrict I))
        ((volume.restrict D').prod (volume.restrict J))
      exact hprod

    theorem _root_.PParabolic.Regularity.Internal.map_time_interval_le {a b c d : ℝ} {f f' : ℝ → ℝ}
        (hf : Measurable f) (hmono : StrictMonoOn f (Ioo a b))
        (himage : f '' Ioo a b = Ioo c d)
        (hder : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
        (hpos : ∀ x ∈ Ioo a b, 0 < f' x)
        (m : ℝ) (hm : 0 < m)
        (hlower : ∀ x ∈ Ioo a b, m ≤ f' x) :
        Measure.map f (volume.restrict (Ioo a b)) ≤
          (ENNReal.ofReal m)⁻¹ • volume.restrict (Ioo c d) := by
      let μ := volume.restrict (Ioo a b)
      let ν := volume.restrict (Ioo c d)
      let w := fun x : ℝ => ENNReal.ofReal |f' x|
      have hweighted : Measure.map f (μ.withDensity w) = ν := by
        have h := Wiener.map_time_interval_with_derivative f f' hder hmono
        simpa only [μ, ν, w, himage] using h
      have hden : (fun _ : ℝ => ENNReal.ofReal m) ≤ᵐ[μ] w := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
        exact ENNReal.ofReal_le_ofReal ((hlower x hx).trans_eq
          (congrArg id (abs_of_pos (hpos x hx))).symm)
      have hle := Measure.map_mono (withDensity_mono hden) hf
      rw [withDensity_const, Measure.map_smul, hweighted] at hle
      have hc : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
      refine Measure.le_iff.mpr fun E hE => ?_
      have hi := Measure.le_iff.mp hle E hE
      simp only [Measure.smul_apply, smul_eq_mul] at hi ⊢
      have hinv := mul_le_mul_right hi (ENNReal.ofReal m)⁻¹
      simpa only [← mul_assoc, ENNReal.inv_mul_cancel hc ENNReal.ofReal_ne_top, one_mul]
        using hinv



    theorem _root_.PParabolic.Regularity.Internal.affine_space_time_inverse_quasiMeasurePreserving_on_sets {n : ℕ}
        (Ω : Set (PParabolic.Space n)) (y : PParabolic.Space n) {ρ : ℝ} (hρ : 0 < ρ)
        {I J : Set ℝ} (hJ : IsOpen J) (f g dg : ℝ → ℝ)
        (hgC1 : ContDiffOn ℝ 1 g J) (himage : f '' I = J)
        (hgf : ∀ τ ∈ I, g (f τ) = τ)
        (hfg : ∀ τ ∈ J, f (g τ) = τ)
        (hgder : ∀ τ ∈ J, HasDerivAt g (dg τ) τ)
        (hdgcont : ContinuousOn dg J)
        (hdgpos : ∀ τ ∈ J, 0 < dg τ)
        (D : Set (PParabolic.Space n))
        (hD : D = (fun x : PParabolic.Space n => y + ρ • x) '' Ω) :
        Measure.QuasiMeasurePreserving
          (fun z : PParabolic.Space n × ℝ => (-ρ⁻¹ • y + ρ⁻¹ • z.1,
            J.piecewise g 0 z.2))
          ((volume.restrict D).prod (volume.restrict J))
          ((volume.restrict Ω).prod (volume.restrict I)) := by
      classical
      let ghat : ℝ → ℝ := J.piecewise g 0
      let ρi : ℝ := ρ⁻¹
      let yi : PParabolic.Space n := -ρi • y
      let si : PParabolic.Space n → PParabolic.Space n := fun x => yi + ρi • x
      have hρi : 0 < ρi := inv_pos.mpr hρ
      have hcont : ContinuousOn g J := hgC1.continuousOn
      have hmeas : Measurable ghat := by
        change Measurable (J.piecewise g 0)
        exact ContinuousOn.measurable_piecewise hcont continuous_zero.continuousOn
          hJ.measurableSet
      have hEq : Set.EqOn ghat g J := by
        intro τ hτ
        simp [ghat, hτ]
      have hderhat : ∀ τ ∈ J, HasDerivAt ghat (dg τ) τ := by
        intro τ hτ
        have hevent : ghat =ᶠ[nhds τ] g := by
          filter_upwards [hJ.mem_nhds hτ] with s hs
          exact hEq hs
        exact (hgder τ hτ).congr_of_eventuallyEq hevent
      have hinj : Set.InjOn ghat J := by
        intro a ha b hb hab
        have hab' : g a = g b := by
          rw [← hEq ha, ← hEq hb]
          exact hab
        calc
          a = f (g a) := (hfg a ha).symm
          _ = f (g b) := congrArg f hab'
          _ = b := hfg b hb
      have himageg : ghat '' J = I := by
        have himageg' : g '' J = I := by
          ext x
          constructor
          · rintro ⟨t, ht, rfl⟩
            obtain ⟨s, hs, hst⟩ := (himage.symm ▸ ht)
            rw [← hst, hgf s hs]
            exact hs
          · intro hx
            refine ⟨f x, himage ▸ ⟨x, hx, rfl⟩, ?_⟩
            exact hgf x hx
        calc
          ghat '' J = g '' J := Set.image_congr hEq
          _ = I := himageg'
      have hweight : AEMeasurable (fun τ => ENNReal.ofReal |dg τ|)
          (volume.restrict J) := by
        have hwt : ContinuousOn (fun τ => ENNReal.ofReal |dg τ|) J :=
          ENNReal.continuous_ofReal.continuousOn.comp hdgcont.abs
            (fun _ _ => Set.mem_univ _)
        exact hwt.aemeasurable hJ.measurableSet
      have hweightpos : ∀ᵐ τ ∂volume.restrict J,
          ENNReal.ofReal |dg τ| ≠ 0 := by
        filter_upwards [ae_restrict_mem hJ.measurableSet] with τ hτ
        exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (ne_of_gt (hdgpos τ hτ)))).ne'
      have hq := PParabolic.Regularity.Internal.affine_space_time_quasiMeasurePreserving_on_sets yi hρi
        hJ.measurableSet ghat dg hmeas hinj himageg hderhat hweight hweightpos D
      have hspaceInv : si '' D = Ω := by
        have hcomp : si ∘ (fun x : PParabolic.Space n => y + ρ • x) = id := by
          funext x
          dsimp [si, yi, ρi]
          simp [smul_add, smul_smul, inv_mul_cancel₀ hρ.ne']
        calc
          si '' D = si '' ((fun x : PParabolic.Space n => y + ρ • x) '' Ω) := by rw [hD]
          _ = (si ∘ (fun x : PParabolic.Space n => y + ρ • x)) '' Ω := by exact Set.image_image si (fun x : PParabolic.Space n => y + ρ • x) Ω
          _ = id '' Ω := by rw [hcomp]
          _ = Ω := by simp
      rw [hspaceInv] at hq
      change Measure.QuasiMeasurePreserving
          (fun z : PParabolic.Space n × ℝ => (yi + ρi • z.1, ghat z.2))
          ((volume.restrict D).prod (volume.restrict J))
          ((volume.restrict Ω).prod (volume.restrict I))
      exact hq


    theorem _root_.PParabolic.Regularity.Internal.affine_inverse_time_interval_bundle
        (I J : Set ℝ) (hJopen : IsOpen J)
        (hJbetween : ∀ x z y : ℝ, x ∈ J → y ∈ J → x ≤ z → z ≤ y → z ∈ J)
        (f g dg : ℝ → ℝ) (himage : f '' I = J)
        (hmono : StrictMonoOn f I)
        (hgf : ∀ τ ∈ I, g (f τ) = τ)
        (hfg : ∀ τ ∈ J, f (g τ) = τ)
        (hgC1 : ContDiffOn ℝ 1 g J)
        (hginI : ∀ τ ∈ J, g τ ∈ I)
        (hgder : ∀ τ ∈ J, HasDerivAt g (dg τ) τ)
        (hdgcont : ContinuousOn dg J) (hdgpos : ∀ τ ∈ J, 0 < dg τ) :
        ∀ a b : ℝ, a < b → Icc a b ⊆ I →
          ∃ M : ℝ, 0 < M ∧
            (∀ τ ∈ Icc (f a) (f b), |dg τ| ≤ M) ∧
            (∀ τ ∈ Icc (f a) (f b), J.piecewise g 0 τ = g τ) ∧
            Measure.QuasiMeasurePreserving (J.piecewise g 0)
              (volume.restrict (Icc (f a) (f b))) (volume.restrict (Icc a b)) ∧
            Measure.QuasiMeasurePreserving (J.piecewise g 0)
              (volume.restrict (Ioo (f a) (f b))) (volume.restrict (Ioo a b)) := by
      classical
      intro a b hab habI
      have haI : a ∈ I := habI (left_mem_Icc.mpr hab.le)
      have hbI : b ∈ I := habI (right_mem_Icc.mpr hab.le)
      have hfaJ : f a ∈ J := himage ▸ ⟨a, haI, rfl⟩
      have hfbJ : f b ∈ J := himage ▸ ⟨b, hbI, rfl⟩
      have hfab : f a < f b := hmono haI hbI hab
      have hrangeJ : Icc (f a) (f b) ⊆ J := by
        intro τ hτ
        exact hJbetween (f a) τ (f b) hfaJ hfbJ hτ.1 hτ.2
      let ghat : ℝ → ℝ := J.piecewise g 0
      have hmeas : Measurable ghat := by
        change Measurable (J.piecewise g 0)
        exact ContinuousOn.measurable_piecewise hgC1.continuousOn
          continuous_zero.continuousOn hJopen.measurableSet
      have hEq : Set.EqOn ghat g J := by
        intro τ hτ
        simp [ghat, hτ]
      have hderHat : ∀ τ ∈ J, HasDerivAt ghat (dg τ) τ := by
        intro τ hτ
        have hevent : ghat =ᶠ[nhds τ] g := by
          filter_upwards [hJopen.mem_nhds hτ] with s hs
          exact hEq hs
        exact (hgder τ hτ).congr_of_eventuallyEq hevent
      have hmonoInv : StrictMonoOn ghat (Ioo (f a) (f b)) := by
        intro s hs t ht hst
        have hsJ : s ∈ J := hrangeJ ⟨hs.1.le, hs.2.le⟩
        have htJ : t ∈ J := hrangeJ ⟨ht.1.le, ht.2.le⟩
        rw [hEq hsJ, hEq htJ]
        by_contra hnot
        have hle : g t ≤ g s := le_of_not_gt hnot
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hstEq : s = t := by
            calc
              s = f (g s) := (hfg s hsJ).symm
              _ = f (g t) := congrArg f heq.symm
              _ = t := hfg t htJ
          exact (ne_of_lt hst) hstEq
        · have hts : t < s := by
            calc
              t = f (g t) := (hfg t htJ).symm
              _ < f (g s) := hmono (hginI t htJ) (hginI s hsJ) hlt
              _ = s := hfg s hsJ
          exact (not_lt_of_ge hts.le) hst
      have himageInvOpen : ghat '' Ioo (f a) (f b) = Ioo a b := by
        ext x
        constructor
        · rintro ⟨τ, hτ, hx⟩
          have hτJ : τ ∈ J := hrangeJ ⟨hτ.1.le, hτ.2.le⟩
          have hxg : g τ = x := (hEq hτJ).symm.trans hx
          have hfx : f x = τ := by
            rw [← hxg]
            exact hfg τ hτJ
          have hleft : a < x := by
            by_contra hn
            have hle : x ≤ a := le_of_not_gt hn
            rcases eq_or_lt_of_le hle with heq | hlt
            · have hτeq : τ = f a := by simpa [heq] using hfx.symm
              exact (ne_of_lt hτ.1) hτeq.symm
            · have hgτa : g τ < a := by rw [hxg]; exact hlt
              have hbad : f (g τ) < f a := hmono (hginI τ hτJ) haI hgτa
              rw [hfg τ hτJ] at hbad
              exact (not_lt_of_ge hτ.1.le) hbad
          have hright : x < b := by
            by_contra hn
            have hle : b ≤ x := le_of_not_gt hn
            rcases eq_or_lt_of_le hle with heq | hlt
            · have hτeq : τ = f b := by simpa [heq] using hfx.symm
              exact (ne_of_lt hτ.2) hτeq
            · have hbgτ : b < g τ := by rw [hxg]; exact hlt
              have hbad : f b < f (g τ) := hmono hbI (hginI τ hτJ) hbgτ
              rw [hfg τ hτJ] at hbad
              exact (not_lt_of_ge hτ.2.le) hbad
          exact ⟨hleft, hright⟩
        · intro hx
          have hxI : x ∈ I := habI ⟨hx.1.le, hx.2.le⟩
          have hleft : f a < f x := hmono haI hxI hx.1
          have hright : f x < f b := hmono hxI hbI hx.2
          have hfxJ : f x ∈ J := himage ▸ ⟨x, hxI, rfl⟩
          refine ⟨f x, ⟨hleft, hright⟩, ?_⟩
          calc
            ghat (f x) = g (f x) := hEq hfxJ
            _ = x := hgf x hxI
      have himageInvClosed : ghat '' Icc (f a) (f b) = Icc a b := by
        ext x
        constructor
        · rintro ⟨τ, hτ, hx⟩
          have hτJ : τ ∈ J := hrangeJ hτ
          have hxg : g τ = x := (hEq hτJ).symm.trans hx
          have hfx : f x = τ := by
            rw [← hxg]
            exact hfg τ hτJ
          have hleft : a ≤ x := by
            by_contra hn
            have hlt : x < a := lt_of_not_ge hn
            have hgτa : g τ < a := by rw [hxg]; exact hlt
            have hbad : f (g τ) < f a := hmono (hginI τ hτJ) haI hgτa
            rw [hfg τ hτJ] at hbad
            exact (not_lt_of_ge hτ.1) hbad
          have hright : x ≤ b := by
            by_contra hn
            have hlt : b < x := lt_of_not_ge hn
            have hbgτ : b < g τ := by rw [hxg]; exact hlt
            have hbad : f b < f (g τ) := hmono hbI (hginI τ hτJ) hbgτ
            rw [hfg τ hτJ] at hbad
            exact (not_lt_of_ge hτ.2) hbad
          exact ⟨hleft, hright⟩
        · intro hx
          have hxI : x ∈ I := habI hx
          have hleft : f a ≤ f x := by
            rcases eq_or_lt_of_le hx.1 with heq | hlt
            · simp [heq]
            · exact (hmono haI hxI hlt).le
          have hright : f x ≤ f b := by
            rcases eq_or_lt_of_le hx.2 with heq | hlt
            · simp [heq]
            · exact (hmono hxI hbI hlt).le
          have hfxJ : f x ∈ J := himage ▸ ⟨x, hxI, rfl⟩
          refine ⟨f x, ⟨hleft, hright⟩, ?_⟩
          calc
            ghat (f x) = g (f x) := hEq hfxJ
            _ = x := hgf x hxI
      have hinjInvClosed : Set.InjOn ghat (Icc (f a) (f b)) := by
        intro s hs t ht hst
        have hsJ : s ∈ J := hrangeJ hs
        have htJ : t ∈ J := hrangeJ ht
        have hgs : g s = g t := by
          calc
            g s = ghat s := (hEq hsJ).symm
            _ = ghat t := hst
            _ = g t := hEq htJ
        calc
          s = f (g s) := (hfg s hsJ).symm
          _ = f (g t) := congrArg f hgs
          _ = t := hfg t htJ
      have hweightfun : ContinuousOn (fun τ => ENNReal.ofReal |dg τ|)
          (Icc (f a) (f b)) :=
        ENNReal.continuous_ofReal.continuousOn.comp
          (hdgcont.abs.mono hrangeJ) (fun _ _ => Set.mem_univ _)
      have hweight : AEMeasurable (fun τ => ENNReal.ofReal |dg τ|)
          (volume.restrict (Icc (f a) (f b))) :=
        hweightfun.aemeasurable measurableSet_Icc
      have hweightpos : ∀ᵐ τ ∂volume.restrict (Icc (f a) (f b)),
          ENNReal.ofReal |dg τ| ≠ 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
        exact (ENNReal.ofReal_pos.mpr
          (abs_pos.mpr (ne_of_gt (hdgpos τ (hrangeJ hτ))))).ne'
      have hqClosed0 := Wiener.time_set_quasiMeasurePreserving measurableSet_Icc
        ghat dg hmeas (fun τ hτ => hderHat τ (hrangeJ hτ))
        hinjInvClosed hweight hweightpos
      have hqClosed : Measure.QuasiMeasurePreserving ghat
          (volume.restrict (Icc (f a) (f b))) (volume.restrict (Icc a b)) := by
        simpa only [himageInvClosed] using hqClosed0
      have hweightfunOpen : ContinuousOn (fun τ => ENNReal.ofReal |dg τ|)
          (Ioo (f a) (f b)) :=
        ENNReal.continuous_ofReal.continuousOn.comp
          (hdgcont.abs.mono (fun τ hτ => hrangeJ ⟨hτ.1.le, hτ.2.le⟩))
          (fun _ _ => Set.mem_univ _)
      have hweightOpen : AEMeasurable (fun τ => ENNReal.ofReal |dg τ|)
          (volume.restrict (Ioo (f a) (f b))) :=
        hweightfunOpen.aemeasurable measurableSet_Ioo
      have hweightPosOpen : ∀ᵐ τ ∂volume.restrict (Ioo (f a) (f b)),
          ENNReal.ofReal |dg τ| ≠ 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        exact (ENNReal.ofReal_pos.mpr
          (abs_pos.mpr (ne_of_gt (hdgpos τ
            (hrangeJ ⟨hτ.1.le, hτ.2.le⟩))))).ne'
      have hderOpen : ∀ τ ∈ Ioo (f a) (f b), HasDerivAt ghat (dg τ) τ := by
        intro τ hτ
        exact hderHat τ (hrangeJ ⟨hτ.1.le, hτ.2.le⟩)
      have hqOpen0 := Wiener.time_interval_quasiMeasurePreserving
        (a := f a) (b := f b) ghat dg hmeas hderOpen hmonoInv
        hweightOpen hweightPosOpen
      have hqOpen : Measure.QuasiMeasurePreserving ghat
          (volume.restrict (Ioo (f a) (f b))) (volume.restrict (Ioo a b)) := by
        simpa only [himageInvOpen] using hqOpen0
      have hcontAbs : ContinuousOn (fun τ => |dg τ|) (Icc (f a) (f b)) :=
        hdgcont.abs.mono hrangeJ
      have hKne : (Icc (f a) (f b)).Nonempty :=
        ⟨f a, left_mem_Icc.mpr hfab.le⟩
      obtain ⟨τM, hτM, hmax⟩ := isCompact_Icc.exists_isMaxOn hKne hcontAbs
      have hMpos : 0 < |dg τM| + 1 := by positivity
      have hbound : ∀ τ ∈ Icc (f a) (f b), |dg τ| ≤ |dg τM| + 1 := by
        intro τ hτ
        exact le_trans (hmax hτ) (le_add_of_nonneg_right (by norm_num))
      refine ⟨|dg τM| + 1, hMpos, hbound, ?_, hqClosed, hqOpen⟩
      intro τ hτ
      exact hEq (hrangeJ hτ)

    theorem _root_.PParabolic.Regularity.Internal.affine_space_time_C1_diffeomorphism {n : ℕ}
        (Ω : Set (PParabolic.Space n)) (U : Set (PParabolic.Space n × ℝ)) (y : PParabolic.Space n)
        {ρ : ℝ} (hρ : 0 < ρ) (I J : Set ℝ)
        (f g df : ℝ → ℝ)
        (hfC1 : ContDiffOn ℝ 1 f I) (hgC1 : ContDiffOn ℝ 1 g J)
        (himage : f '' I = J)
        (hder : ∀ τ ∈ I, HasDerivAt f (df τ) τ)
        (hdfpos : ∀ τ ∈ I, 0 < df τ)
        (hgf : ∀ τ ∈ I, g (f τ) = τ)
        (hfg : ∀ τ ∈ J, f (g τ) = τ)
        (hU : U = (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, f z.2)) '' (Ω ×ˢ I)) :
        let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (y + ρ • z.1, f z.2)
        let FInv : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (ρ⁻¹ • (z.1-y), g z.2)
        Set.MapsTo F (Ω ×ˢ I) U ∧ Set.MapsTo FInv U (Ω ×ˢ I) ∧
          (∀ z ∈ Ω ×ˢ I, FInv (F z) = z) ∧ (∀ z ∈ U, F (FInv z) = z) ∧
          ContDiffOn ℝ 1 F (Ω ×ˢ I) ∧ ContDiffOn ℝ 1 FInv U ∧
          (∀ z ∈ Ω ×ˢ I, (fderiv ℝ F z).det = ρ ^ n * df z.2) ∧
          (∀ z ∈ Ω ×ˢ I, 0 < (fderiv ℝ F z).det) := by
      dsimp
      let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (y + ρ • z.1, f z.2)
      let FInv : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (ρ⁻¹ • (z.1-y), g z.2)
      have hU' : U = F '' (Ω ×ˢ I) := by simpa [F] using hU
      have hsp1 : ∀ x : PParabolic.Space n, ρ⁻¹ • ((y + ρ • x) - y) = x := by
        intro x
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
      have hsp2 : ∀ x : PParabolic.Space n, y + ρ • (ρ⁻¹ • (x-y)) = x := by
        intro x
        calc
          y + ρ • (ρ⁻¹ • (x-y)) = y + (ρ * ρ⁻¹) • (x-y) := by rw [smul_smul]
          _ = y + (x-y) := by rw [mul_inv_cancel₀ hρ.ne', one_smul]
          _ = x := by abel
      have hFmaps : Set.MapsTo F (Ω ×ˢ I) U := by
        intro z hz
        rw [hU']
        exact ⟨z, hz, rfl⟩
      have hGmaps : Set.MapsTo FInv U (Ω ×ˢ I) := by
        intro z hz
        rw [hU'] at hz
        obtain ⟨w, hw, rfl⟩ := hz
        change ρ⁻¹ • ((y + ρ • w.1) - y) ∈ Ω ∧ g (f w.2) ∈ I
        constructor
        · simpa only [hsp1] using hw.1
        · simpa only [hgf w.2 hw.2] using hw.2
      have hGF : ∀ z ∈ Ω ×ˢ I, FInv (F z) = z := by
        rintro ⟨x,t⟩ ⟨hx,ht⟩
        apply Prod.ext
        · exact hsp1 x
        · exact hgf t ht
      have hFG : ∀ z ∈ U, F (FInv z) = z := by
        intro z hz
        rw [hU'] at hz
        obtain ⟨w, hw, hzw⟩ := hz
        have htw : f w.2 ∈ J := himage ▸ Set.mem_image_of_mem f hw.2
        rw [← hzw]
        change (y + ρ • (ρ⁻¹ • ((y + ρ • w.1) - y)), f (g (f w.2))) =
          (y + ρ • w.1, f w.2)
        apply Prod.ext
        · calc
            y + ρ • (ρ⁻¹ • ((y + ρ • w.1) - y)) =
                y + ρ • (ρ⁻¹ • (ρ • w.1)) := by rw [add_sub_cancel_left]
            _ = y + ρ • w.1 := by rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
        · exact hfg (f w.2) htw
      have hfst : ContDiffOn ℝ 1 (fun z : PParabolic.Space n × ℝ => y + ρ • z.1)
          (univ ×ˢ I) := by fun_prop
      have htime : ContDiffOn ℝ 1 (fun z : PParabolic.Space n × ℝ => f z.2) (univ ×ˢ I) := by
        exact hfC1.comp contDiff_snd.contDiffOn (by intro z hz; exact hz.2)
      have hFcont : ContDiffOn ℝ 1 F (univ ×ˢ I) := hfst.prodMk htime
      have hFcont' : ContDiffOn ℝ 1 F (Ω ×ˢ I) := by
        apply hFcont.mono
        rintro ⟨x,t⟩ ⟨hx,ht⟩
        exact ⟨mem_univ x,ht⟩
      have hifst : ContDiffOn ℝ 1 (fun z : PParabolic.Space n × ℝ => ρ⁻¹ • (z.1-y))
          (univ ×ˢ J) := by fun_prop
      have hitime : ContDiffOn ℝ 1 (fun z : PParabolic.Space n × ℝ => g z.2) (univ ×ˢ J) := by
        exact hgC1.comp contDiff_snd.contDiffOn (by intro z hz; exact hz.2)
      have hGcont : ContDiffOn ℝ 1 FInv (univ ×ˢ J) := hifst.prodMk hitime
      have hUsub : U ⊆ univ ×ˢ J := by
        rw [hU']
        rintro z ⟨w, hw, rfl⟩
        exact ⟨mem_univ _, himage ▸ Set.mem_image_of_mem f hw.2⟩
      have hGcont' : ContDiffOn ℝ 1 FInv U := hGcont.mono hUsub
      have hdet : ∀ z ∈ Ω ×ˢ I, (fderiv ℝ F z).det = ρ ^ n * df z.2 := by
        intro z hz
        rcases z with ⟨x,t⟩
        have hfirst : HasFDerivAt (fun w : PParabolic.Space n × ℝ => y + ρ • w.1)
            (ρ • ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ) (x,t) := by
          have h := (hasFDerivAt_fst (𝕜 := ℝ) (E := PParabolic.Space n) (F := ℝ) (p := (x,t))).const_smul ρ
          exact h.const_add y
        have htime' : HasFDerivAt (fun w : PParabolic.Space n × ℝ => f w.2)
            ((df t • ContinuousLinearMap.id ℝ ℝ).comp
              (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ)) (x,t) := by
          have hspan : ContinuousLinearMap.toSpanSingleton ℝ (df t) =
              df t • ContinuousLinearMap.id ℝ ℝ := by
            apply ContinuousLinearMap.ext
            intro s
            simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
            ring
          have hfder := (hder t hz.2).hasFDerivAt
          simpa [hspan, Function.comp_def] using HasFDerivAt.comp (x,t) hfder
            (hasFDerivAt_snd (𝕜 := ℝ) (E := PParabolic.Space n) (F := ℝ) (p := (x,t)))
        have hFder : HasFDerivAt F
            ((ρ • ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ).prod
              ((df t • ContinuousLinearMap.id ℝ ℝ).comp
                (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ))) (x,t) := by
          dsimp [F]
          exact hfirst.prodMk htime'
        have hlin : (ρ • ContinuousLinearMap.fst ℝ (PParabolic.Space n) ℝ).prod
              ((df t • ContinuousLinearMap.id ℝ ℝ).comp
                (ContinuousLinearMap.snd ℝ (PParabolic.Space n) ℝ)) =
            (ρ • ContinuousLinearMap.id ℝ (PParabolic.Space n)).prodMap
              (df t • ContinuousLinearMap.id ℝ ℝ) := by
          apply ContinuousLinearMap.ext
          intro w
          rcases w with ⟨w₁,w₂⟩
          apply Prod.ext
          · simp [ContinuousLinearMap.prod_apply, ContinuousLinearMap.prodMap]
          · simp [ContinuousLinearMap.prod_apply, ContinuousLinearMap.prodMap]
        rw [hFder.fderiv, hlin]
        change ((ρ • ContinuousLinearMap.id ℝ (PParabolic.Space n)).toLinearMap.prodMap
            (df t • ContinuousLinearMap.id ℝ ℝ).toLinearMap).det = ρ ^ n * df t
        rw [LinearMap.det_prodMap]
        have hdetX : (ρ • ContinuousLinearMap.id ℝ (PParabolic.Space n)).toLinearMap.det = ρ ^ n := by
          rw [show (ρ • ContinuousLinearMap.id ℝ (PParabolic.Space n)).toLinearMap =
            ρ • (ContinuousLinearMap.id ℝ (PParabolic.Space n)).toLinearMap by ext; simp]
          rw [LinearMap.det_smul]
          simp [PParabolic.Space]
        have hdetT : (df t • ContinuousLinearMap.id ℝ ℝ).toLinearMap.det = df t := by
          rw [show (df t • ContinuousLinearMap.id ℝ ℝ).toLinearMap =
            df t • (ContinuousLinearMap.id ℝ ℝ).toLinearMap by ext; simp]
          rw [LinearMap.det_smul]
          simp
        rw [hdetX, hdetT]
      have hdetpos : ∀ z ∈ Ω ×ˢ I, 0 < (fderiv ℝ F z).det := by
        intro z hz
        rw [hdet z hz]
        exact mul_pos (pow_pos hρ n) (hdfpos z.2 hz.2)
      exact ⟨hFmaps, hGmaps, hGF, hFG, hFcont', hGcont', hdet, hdetpos⟩

    theorem _root_.PParabolic.Regularity.Internal.affine_space_time_map_le {n : ℕ} {a b c d : ℝ}
        (y : PParabolic.Space n) {ρ : ℝ} (hρ : 0 < ρ) (m : ℝ) (hm : 0 < m)
        (f : ℝ → ℝ) (f' : ℝ → ℝ) (hf : Measurable f)
        (hmono : StrictMonoOn f (Ioo a b))
        (himage : f '' Ioo a b = Ioo c d)
        (hder : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
        (hpos : ∀ x ∈ Ioo a b, 0 < f' x)
        (hlower : ∀ x ∈ Ioo a b, m ≤ f' x)
        (D : Set (PParabolic.Space n)) :
        Measure.map (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, f z.2))
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
          (ENNReal.ofReal ((ρ ^ n)⁻¹) * (ENNReal.ofReal m)⁻¹) •
            PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ((fun x : PParabolic.Space n => y + ρ • x) '' D) c d := by
      let s : PParabolic.Space n → PParabolic.Space n := PParabolic.Equation.LocalEnergy.Scaling.affineSpace y ρ
      let D' := s '' D
      have hpre : s ⁻¹' D' = D := by
        ext x
        constructor
        · rintro ⟨z, hz, hzx⟩
          have hcoord : ρ • z = ρ • x := by
            exact add_left_cancel (show y + ρ • z = y + ρ • x from hzx)
          have hzx' : z = x := by
            have := congrArg (fun w : PParabolic.Space n => ρ⁻¹ • w) hcoord
            simpa [smul_smul, inv_mul_cancel₀ hρ.ne'] using this
          simpa [hzx'] using hz
        · intro hx
          exact ⟨x, hx, rfl⟩
      have hspace0 := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict y hρ D'
      have hspace : Measure.map s (volume.restrict D) =
          ENNReal.ofReal ((ρ ^ n)⁻¹) • volume.restrict D' := by
        change Measure.map s (volume.restrict (s ⁻¹' D')) = _ at hspace0
        rw [hpre] at hspace0
        exact hspace0
      have htime := PParabolic.Regularity.Internal.map_time_interval_le hf hmono himage hder hpos m hm hlower
      let cx := ENNReal.ofReal ((ρ ^ n)⁻¹)
      let ct := (ENNReal.ofReal m)⁻¹
      have hspaceLe : Measure.map s (volume.restrict D) ≤ cx • volume.restrict D' := by
        simpa [cx] using hspace.le
      have hprod := Measure.prod_mono hspaceLe htime
      rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hprod
      change Measure.map (Prod.map s f)
          ((volume.restrict D).prod (volume.restrict (Ioo a b))) ≤
        (cx * ct) • ((volume.restrict D').prod (volume.restrict (Ioo c d)))
      rw [← Measure.map_prod_map (volume.restrict D) (volume.restrict (Ioo a b))
        (PParabolic.Equation.LocalEnergy.Scaling.measurable_affineSpace y ρ) hf]
      simpa [cx, ct, D'] using hprod

    theorem _root_.PParabolic.Regularity.Internal.affine_space_time_quasiMeasurePreserving {n : ℕ} {a b c d : ℝ}
        (y : PParabolic.Space n) {ρ : ℝ} (hρ : 0 < ρ)
        (f : ℝ → ℝ) (f' : ℝ → ℝ) (hf : Measurable f)
        (hmono : StrictMonoOn f (Ioo a b))
        (himage : f '' Ioo a b = Ioo c d)
        (hder : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
        (hweight : AEMeasurable (fun x => ENNReal.ofReal |f' x|)
          (volume.restrict (Ioo a b)))
        (hweightpos : ∀ᵐ x ∂volume.restrict (Ioo a b),
          ENNReal.ofReal |f' x| ≠ 0)
        (D : Set (PParabolic.Space n)) :
        Measure.QuasiMeasurePreserving
          (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, f z.2))
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure ((fun x : PParabolic.Space n => y + ρ • x) '' D) c d) := by
      let s : PParabolic.Space n → PParabolic.Space n := PParabolic.Equation.LocalEnergy.Scaling.affineSpace y ρ
      let D' := s '' D
      have hpre : s ⁻¹' D' = D := by
        ext x
        constructor
        · rintro ⟨z, hz, hzx⟩
          have hcoord : ρ • z = ρ • x := add_left_cancel hzx
          have hzx' : z = x := by
            have := congrArg (fun w : PParabolic.Space n => ρ⁻¹ • w) hcoord
            simpa [smul_smul, inv_mul_cancel₀ hρ.ne'] using this
          simpa [hzx'] using hz
        · intro hx
          exact ⟨x, hx, rfl⟩
      have hspaceMap0 := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict y hρ D'
      have hspaceMap : Measure.map s (volume.restrict D) =
          ENNReal.ofReal ((ρ ^ n)⁻¹) • volume.restrict D' := by
        change Measure.map s (volume.restrict (s ⁻¹' D')) = _ at hspaceMap0
        rw [hpre] at hspaceMap0
        exact hspaceMap0
      let cx := ENNReal.ofReal ((ρ ^ n)⁻¹)
      have hc : cx ≠ 0 := by
        dsimp [cx]
        exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos hρ n))).ne'
      have hspace : Measure.QuasiMeasurePreserving s (volume.restrict D)
          (volume.restrict D') := by
        refine ⟨PParabolic.Equation.LocalEnergy.Scaling.measurable_affineSpace y ρ, ?_⟩
        rw [hspaceMap]
        exact Measure.smul_absolutelyContinuous
      have htime := Wiener.time_interval_quasiMeasurePreserving f f' hf hder hmono
        hweight hweightpos
      have htime' : Measure.QuasiMeasurePreserving f (volume.restrict (Ioo a b))
          (volume.restrict (Ioo c d)) := by
        simpa only [himage] using htime
      have hprod := MeasureTheory.QuasiMeasurePreserving.prodMap hspace htime'
      change Measure.QuasiMeasurePreserving (Prod.map s f)
        ((volume.restrict D).prod (volume.restrict (Ioo a b)))
        ((volume.restrict D').prod (volume.restrict (Ioo c d))) at hprod
      exact hprod


    theorem _root_.PParabolic.Regularity.Internal.affine_hasEnergyOn_window_of_interval {n : ℕ} (p : PParabolic.Exponent)
        (y : PParabolic.Space n) {ρ : ℝ} (hρ : 0 < ρ)
        {I J : Set ℝ} {l r : ℝ} (hlr : l < r)
        (hJbetween : ∀ x z y : ℝ, x ∈ J → y ∈ J → x ≤ z → z ≤ y → z ∈ J)
        (f df A : ℝ → ℝ) (hf : Measurable f)
        (hdfcont : ContinuousOn df I) (hAcont : ContinuousOn A I)
        (hmono : StrictMonoOn f I)
        (himage : f '' I = J)
        (hder : ∀ τ ∈ I, HasDerivAt f (df τ) τ)
        (hdfpos : ∀ τ ∈ I, 0 < df τ)
        (hApos : ∀ τ ∈ I, 0 < A τ)
        (hwindow : Icc l r ⊆ I)
        (D : Set (PParabolic.Space n)) (hD : IsOpen D) (hDc : IsCompact (closure D))
        (U : Set (PParabolic.Space n × ℝ)) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G)
        (hsource : closure ((fun x : PParabolic.Space n => y + ρ • x) '' D) ×ˢ
          Icc (f l) (f r) ⊆ U) :
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D l r
          (fun z => A z.2 * u (y + ρ • z.1, f z.2))
          (fun z => (ρ * A z.2) • G (y + ρ • z.1, f z.2)) := by
      let s : PParabolic.Space n → PParabolic.Space n := PParabolic.Equation.LocalEnergy.Scaling.affineSpace y ρ
      let D' := s '' D
      let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (s z.1, f z.2)
      have hlI : l ∈ I := hwindow (left_mem_Icc.mpr hlr.le)
      have hrI : r ∈ I := hwindow (right_mem_Icc.mpr hlr.le)
      have hmonoWin : StrictMonoOn f (Ioo l r) := by
        intro x hx y' hy hxy
        exact hmono (hwindow ⟨hx.1.le, hx.2.le⟩)
          (hwindow ⟨hy.1.le, hy.2.le⟩) hxy
      have himageWin : f '' Ioo l r = Ioo (f l) (f r) := by
        ext t
        constructor
        · rintro ⟨τ, hτ, rfl⟩
          exact ⟨hmono hlI (hwindow ⟨hτ.1.le, hτ.2.le⟩) hτ.1,
            hmono (hwindow ⟨hτ.1.le, hτ.2.le⟩) hrI hτ.2⟩
        · intro ht
          have hflJ : f l ∈ J := himage ▸ Set.mem_image_of_mem f hlI
          have hfrJ : f r ∈ J := himage ▸ Set.mem_image_of_mem f hrI
          have htJ : t ∈ J := hJbetween (f l) t (f r) hflJ hfrJ ht.1.le ht.2.le
          have htImage : t ∈ f '' I := himage.symm ▸ htJ
          obtain ⟨τ, hτ, hτeq⟩ := htImage
          have hleft : l < τ := by
            by_contra hn
            have hle : τ ≤ l := le_of_not_gt hn
            by_cases heq : τ = l
            · subst τ
              rw [← hτeq] at ht
              exact (lt_irrefl (f l)) ht.1
            · have hlt : τ < l := lt_of_le_of_ne hle heq
              have hmono' := hmono hτ hlI hlt
              rw [← hτeq] at ht
              exact (not_lt_of_ge hmono'.le) ht.1
          have hright : τ < r := by
            by_contra hn
            have hle : r ≤ τ := le_of_not_gt hn
            by_cases heq : r = τ
            · subst τ
              rw [← hτeq] at ht
              exact (lt_irrefl (f r)) ht.2
            · have hlt : r < τ := lt_of_le_of_ne hle heq
              have hmono' := hmono hrI hτ hlt
              rw [← hτeq] at ht
              exact (not_lt_of_ge hmono'.le) ht.2
          exact ⟨τ, ⟨hleft, hright⟩, hτeq⟩
      have hfderWin : ∀ τ ∈ Ioo l r, HasDerivAt f (df τ) τ := by
        intro τ hτ
        exact hder τ (hwindow ⟨hτ.1.le, hτ.2.le⟩)
      have hdfposWin : ∀ τ ∈ Ioo l r, 0 < df τ := by
        intro τ hτ
        exact hdfpos τ (hwindow ⟨hτ.1.le, hτ.2.le⟩)
      have hflr : f l < f r := hmono hlI hrI hlr
      let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hρ
      have hD'e : D' = e '' D := rfl
      have hpre : s ⁻¹' D' = D := by
        ext x
        constructor
        · rintro ⟨z, hz, hzx⟩
          have hcoord : ρ • z = ρ • x := add_left_cancel hzx
          have hzx' : z = x := by
            have := congrArg (fun w : PParabolic.Space n => ρ⁻¹ • w) hcoord
            simpa [smul_smul, inv_mul_cancel₀ hρ.ne'] using this
          simpa [hzx'] using hz
        · intro hx
          exact ⟨x, hx, rfl⟩
      have hpreRaw : (fun x : PParabolic.Space n => y + ρ • x) ⁻¹' D' = D := by
        change (PParabolic.Equation.LocalEnergy.Scaling.affineSpace y ρ) ⁻¹' D' = D
        exact hpre
      have hD'op : IsOpen D' := by
        rw [hD'e]
        exact e.isOpenMap D hD
      have hD'compact : IsCompact (closure D') := by
        rw [hD'e, ← e.image_closure]
        exact hDc.image e.continuous
      have he := hu.2.2 D' hD'op hD'compact (f l) (f r) hflr hsource
      have hbounds := Wiener.affine_compact_time_bounds hlr.le df A
        (hdfcont.mono hwindow)
        (fun τ hτ => hdfpos τ (hwindow hτ)) (hAcont.mono hwindow)
        (fun τ hτ => hApos τ (hwindow hτ))
      obtain ⟨m, Astar, hm, hAstar, _hattain, hbounds⟩ := hbounds
      have hlower : ∀ τ ∈ Ioo l r, m ≤ df τ := by
        intro τ hτ
        exact (hbounds τ ⟨hτ.1.le, hτ.2.le⟩).1
      have hAupper : ∀ τ ∈ Ioo l r, A τ ≤ Astar := by
        intro τ hτ
        exact (hbounds τ ⟨hτ.1.le, hτ.2.le⟩).2
      have hweight : AEMeasurable (fun τ => ENNReal.ofReal |df τ|)
          (volume.restrict (Ioo l r)) := by
        have hIoo : Ioo l r ⊆ I := by
          intro τ hτ
          exact hwindow ⟨hτ.1.le, hτ.2.le⟩
        have hcont : ContinuousOn (fun τ => ENNReal.ofReal |df τ|) (Ioo l r) :=
          ENNReal.continuous_ofReal.continuousOn.comp
            (hdfcont.mono hIoo).abs (fun _ _ => Set.mem_univ _)
        exact hcont.aemeasurable measurableSet_Ioo
      have hweightpos : ∀ᵐ τ ∂volume.restrict (Ioo l r),
          ENNReal.ofReal |df τ| ≠ 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (ne_of_gt (hdfposWin τ hτ)))).ne'
      have hqtime := Wiener.time_interval_quasiMeasurePreserving f df hf
        hfderWin hmonoWin hweight hweightpos
      have hqtime' : Measure.QuasiMeasurePreserving f (volume.restrict (Ioo l r))
          (volume.restrict (Ioo (f l) (f r))) := by
        simpa only [himageWin] using hqtime
      have e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hρ
      have hqspace : Measure.QuasiMeasurePreserving s (volume.restrict D)
          (volume.restrict D') := by
        have hmap := PParabolic.Equation.LocalEnergy.Scaling.map_affineSpace_restrict y hρ D'
        change Measure.map s (volume.restrict (s ⁻¹' D')) = _ at hmap
        rw [hpre] at hmap
        refine ⟨PParabolic.Equation.LocalEnergy.Scaling.measurable_affineSpace y ρ, ?_⟩
        rw [hmap]
        exact Measure.smul_absolutelyContinuous
      have hq := MeasureTheory.QuasiMeasurePreserving.prodMap hqspace hqtime'
      have hqF : Measure.QuasiMeasurePreserving F
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D l r)
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D' (f l) (f r)) := by
        change Measure.QuasiMeasurePreserving (Prod.map s f)
          ((volume.restrict D).prod (volume.restrict (Ioo l r)))
          ((volume.restrict D').prod (volume.restrict (Ioo (f l) (f r)))) at hq
        change Measure.QuasiMeasurePreserving (Prod.map s f)
          ((volume.restrict D).prod (volume.restrict (Ioo l r)))
          ((volume.restrict D').prod (volume.restrict (Ioo (f l) (f r))))
        exact hq
      have hmap := PParabolic.Regularity.Internal.affine_space_time_map_le y hρ m hm f df hf
        hmonoWin himageWin hfderWin hdfposWin hlower D
      have hc : (ENNReal.ofReal ((ρ ^ n)⁻¹) * (ENNReal.ofReal m)⁻¹) ≠ ⊤ := by
        apply ENNReal.mul_ne_top
        · exact ENNReal.ofReal_ne_top
        · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne' 
      have hucomp : MemLp (fun z : PParabolic.Space n × ℝ => u (F z)) p.q
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D l r) :=
        (he.value_memLp.of_measure_le_smul hc hmap).comp_of_map hqF.aemeasurable
      have hGcomp : MemLp (fun z : PParabolic.Space n × ℝ => G (F z)) p.q
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D l r) :=
        (he.gradient_memLp.of_measure_le_smul hc hmap).comp_of_map hqF.aemeasurable
      have hμeq : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D l r =
          volume.restrict (D ×ˢ Ioo l r) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hAmpCont : ContinuousOn (fun z : PParabolic.Space n × ℝ => A z.2)
          (D ×ˢ Ioo l r) := by
        apply hAcont.comp continuous_snd.continuousOn
        intro z hz
        exact hwindow ⟨hz.2.1.le, hz.2.2.le⟩
      have hAmpGradCont : ContinuousOn (fun z : PParabolic.Space n × ℝ => ρ * A z.2)
          (D ×ˢ Ioo l r) := continuousOn_const.mul hAmpCont
      have hAmp : MemLp (fun z : PParabolic.Space n × ℝ => A z.2) ⊤
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D l r) := by
        rw [hμeq]
        apply memLp_top_of_bound
          (hAmpCont.aestronglyMeasurable (hD.measurableSet.prod measurableSet_Ioo)) Astar
        filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz
        change |A z.2| ≤ Astar
        rw [abs_of_pos (hApos z.2 (hwindow ⟨hz.2.1.le, hz.2.2.le⟩))]
        exact hAupper z.2 ⟨hz.2.1, hz.2.2⟩
      have hAmpGrad : MemLp (fun z : PParabolic.Space n × ℝ => ρ * A z.2) ⊤
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D l r) := by
        rw [hμeq]
        apply memLp_top_of_bound
          (hAmpGradCont.aestronglyMeasurable (hD.measurableSet.prod measurableSet_Ioo))
          (ρ * Astar)
        filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz
        change |ρ * A z.2| ≤ ρ * Astar
        rw [abs_of_pos (mul_pos hρ (hApos z.2 (hwindow ⟨hz.2.1.le, hz.2.2.le⟩)))]
        exact mul_le_mul_of_nonneg_left
          (hAupper z.2 ⟨hz.2.1, hz.2.2⟩) hρ.le
      refine ⟨hucomp.smul hAmp, hGcomp.smul hAmpGrad, ?_⟩
      have hgood := hqtime'.ae he.weakGradient
      have htime_mem : ∀ᵐ τ ∂volume.restrict (Ioo l r), τ ∈ Ioo l r :=
        ae_restrict_mem measurableSet_Ioo
      filter_upwards [hgood, htime_mem] with τ hτ hτmem
      rw [← hpreRaw]
      exact Wiener.affine_slice_weak_gradient_transport D' y ρ (A τ) (f τ)
        hρ (hApos τ (hwindow ⟨hτmem.1.le, hτmem.2.le⟩)) u G hτ


    theorem _root_.PParabolic.Regularity.Internal.hasEnergyOn_empty {n : ℕ} (p : PParabolic.Exponent) (a b : ℝ)
        (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n) :
        PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p ∅ a b u G := by
      have hμ : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (∅ : Set (PParabolic.Space n)) a b = 0 := by
        simp only [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.restrict_empty, Measure.zero_prod]
      refine ⟨by rw [hμ]; exact memLp_measure_zero,
        by rw [hμ]; exact memLp_measure_zero, ?_⟩
      filter_upwards with t
      intro i φ _ _ _
      simp only [Measure.restrict_empty, integral_zero_measure, neg_zero]

    theorem _root_.PParabolic.Regularity.Internal.affine_raw_hasEnergyOnOpen {n : ℕ} (p : PParabolic.Exponent)
        (Ω : Set (PParabolic.Space n)) (U : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
        (y : PParabolic.Space n) {ρ : ℝ} (hρ : 0 < ρ)
        {a b c d : ℝ}
        (f df A : ℝ → ℝ) (hf : Measurable f)
        (hdfcont : Continuous df) (hAcont : Continuous A)
        (hmono : StrictMonoOn f (Ioo a b))
        (himage : f '' Ioo a b = Ioo c d)
        (hder : ∀ τ ∈ Ioo a b, HasDerivAt f (df τ) τ)
        (hdfpos : ∀ τ ∈ Ioo a b, 0 < df τ)
        (hApos : ∀ τ ∈ Ioo a b, 0 < A τ)
        (hU : U = (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, f z.2)) ''
          (Ω ×ˢ Ioo a b))
        (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ Ioo a b)
          (fun z => A z.2 * u (y + ρ • z.1, f z.2))
          (fun z => (ρ * A z.2) • G (y + ρ • z.1, f z.2)) ∧
        ((∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
          ∀ᵐ z ∂volume.restrict (Ω ×ˢ Ioo a b),
            0 ≤ A z.2 * u (y + ρ • z.1, f z.2)) := by
      let s : PParabolic.Space n → PParabolic.Space n := PParabolic.Equation.LocalEnergy.Scaling.affineSpace y ρ
      let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (s z.1, f z.2)
      have himageProduct : F '' (Ω ×ˢ Ioo a b) = (s '' Ω) ×ˢ Ioo c d := by
        ext z
        constructor
        · rintro ⟨w, ⟨hwΩ, hwa⟩, rfl⟩
          exact ⟨⟨w.1, hwΩ, rfl⟩, himage ▸ Set.mem_image_of_mem f hwa⟩
        · rintro ⟨⟨x, hx, hxs⟩, ht⟩
          have ht' : z.2 ∈ f '' Ioo a b := himage.symm ▸ ht
          obtain ⟨τ, hτ, htτ⟩ := ht'
          refine ⟨(x, τ), ⟨hx, hτ⟩, ?_⟩
          exact Prod.ext hxs htτ
      have hU' : U = F '' (Ω ×ˢ Ioo a b) := by
        simpa [F, s, PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hU
      have htarget : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure (s '' Ω) c d =
          volume.restrict U := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod,
          ← himageProduct, ← hU']
      have hweight : AEMeasurable (fun τ => ENNReal.ofReal |df τ|)
          (volume.restrict (Ioo a b)) := by
        have hm : Measurable (fun τ => ENNReal.ofReal |df τ|) := by fun_prop
        exact hm.aemeasurable
      have hweightpos : ∀ᵐ τ ∂volume.restrict (Ioo a b),
          ENNReal.ofReal |df τ| ≠ 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (ne_of_gt (hdfpos τ hτ)))).ne'
      have hq0 := PParabolic.Regularity.Internal.affine_space_time_quasiMeasurePreserving y hρ f df hf
        hmono himage hder hweight hweightpos Ω
      have htarget0 : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
          ((fun x : PParabolic.Space n => y + ρ • x) '' Ω) c d = volume.restrict U := by
        simpa [s, PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using htarget
      have hq : Measure.QuasiMeasurePreserving F
          (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω a b) (volume.restrict U) := by
        have hq1 := hq0
        rw [htarget0] at hq1
        simpa [F, s, PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hq1
      have hμsource : PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω a b =
          volume.restrict (Ω ×ˢ Ioo a b) := by
        rw [PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure, Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hAfun : Continuous (fun z : PParabolic.Space n × ℝ => A z.2) :=
        hAcont.comp continuous_snd
      have hGradAmp : Continuous (fun z : PParabolic.Space n × ℝ => ρ * A z.2) :=
        continuous_const.mul hAfun
      have hRaw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ Ioo a b)
          (fun z => A z.2 * u (F z)) (fun z => (ρ * A z.2) • G (F z)) := by
        have hvalue : AEStronglyMeasurable (fun z => A z.2 * u (F z))
            (volume.restrict (Ω ×ˢ Ioo a b)) := by
          rw [← hμsource]
          exact hAfun.aestronglyMeasurable.mul (hu.1.comp_quasiMeasurePreserving hq)
        have hgradient : AEStronglyMeasurable (fun z => (ρ * A z.2) • G (F z))
            (volume.restrict (Ω ×ˢ Ioo a b)) := by
          rw [← hμsource]
          exact hGradAmp.aestronglyMeasurable.smul (hu.2.1.comp_quasiMeasurePreserving hq)
        refine ⟨by simpa [F, s, PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hvalue,
          by simpa [F, s, PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hgradient, ?_⟩
        intro D hD hDc l r hlr hbox
        by_cases hDne : D.Nonempty
        · obtain ⟨x₀, hx₀⟩ := hDne
          have hwindow : Icc l r ⊆ Ioo a b := by
            intro τ hτ
            have hpair : (x₀, τ) ∈ closure D ×ˢ Icc l r :=
              ⟨subset_closure hx₀, hτ⟩
            exact (hbox hpair).2
          let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hρ
          let D' := s '' D
          have hclosure : closure D' = s '' closure D := by
            have heq : D' = e '' D := rfl
            rw [heq]
            exact (e.image_closure D).symm
          have hflJ : f l ∈ Ioo c d := himage ▸ Set.mem_image_of_mem f (hwindow ⟨le_rfl, hlr.le⟩)
          have hfrJ : f r ∈ Ioo c d := himage ▸ Set.mem_image_of_mem f (hwindow ⟨hlr.le, le_rfl⟩)
          have hsource : closure D' ×ˢ Icc (f l) (f r) ⊆ U := by
            rintro ⟨x', t'⟩ ⟨hx', ht'⟩
            rw [hclosure] at hx'
            obtain ⟨x, hx, rfl⟩ := hx'
            change t' ∈ Icc (f l) (f r) at ht'
            have htJ : t' ∈ Ioo c d := ⟨hflJ.1.trans_le ht'.1, ht'.2.trans_lt hfrJ.2⟩
            have htImage : t' ∈ f '' Ioo a b := himage.symm ▸ htJ
            obtain ⟨τ, hτ, hτeq⟩ := htImage
            have hτleft : l ≤ τ := by
              by_contra hn
              have hlt : τ < l := lt_of_not_ge hn
              have hbad := hmono hτ (hwindow ⟨le_rfl, hlr.le⟩) hlt
              rw [hτeq] at hbad
              exact (not_lt_of_ge ht'.1) hbad
            have hτright : τ ≤ r := by
              by_contra hn
              have hlt : r < τ := lt_of_not_ge hn
              have hbad := hmono (hwindow ⟨hlr.le, le_rfl⟩) hτ hlt
              rw [hτeq] at hbad
              exact (not_lt_of_ge ht'.2) hbad
            have hpair : (x, τ) ∈ Ω ×ˢ Ioo a b := hbox ⟨hx, ⟨hτleft, hτright⟩⟩
            rw [hU']
            refine ⟨(x, τ), hpair, ?_⟩
            simp [F, hτeq]
          exact PParabolic.Regularity.Internal.affine_hasEnergyOn_window_of_interval p y hρ hlr
            (by
              intro x z y' hx hy hxz hzy
              exact ⟨hx.1.trans_le hxz, hzy.trans_lt hy.2⟩)
            f df A hf hdfcont.continuousOn hAcont.continuousOn
            hmono himage hder hdfpos hApos hwindow
            D hD hDc U u G hu hsource
        · have hDempty : D = ∅ := eq_empty_iff_forall_notMem.mpr (by
            intro x hx
            exact hDne ⟨x, hx⟩)
          subst D
          exact PParabolic.Regularity.Internal.hasEnergyOn_empty p l r
            (fun z => A z.2 * u (F z)) (fun z => (ρ * A z.2) • G (F z))
      have hRaw' : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ Ioo a b)
          (fun z => A z.2 * u (y + ρ • z.1, f z.2))
          (fun z => (ρ * A z.2) • G (y + ρ • z.1, f z.2)) := by
        simpa [F, s, PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hRaw
      refine ⟨hRaw', ?_⟩
      intro hnonneg
      have htimeMem : ∀ᵐ z ∂volume.restrict (Ω ×ˢ Ioo a b), z.2 ∈ Ioo a b := by
        filter_upwards [ae_restrict_mem (hΩ.measurableSet.prod measurableSet_Ioo)] with z hz
        exact hz.2
      have htimeMem' : ∀ᵐ z ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure Ω a b, z.2 ∈ Ioo a b := by
        rw [hμsource]
        exact htimeMem
      have hnonneg' := hq.ae hnonneg
      rw [← hμsource]
      filter_upwards [hnonneg', htimeMem'] with z hz hzt
      exact mul_nonneg (hApos z.2 hzt).le hz

    theorem _root_.PParabolic.Regularity.Internal.affine_raw_hasEnergyOnOpen_interval {n : ℕ} (p : PParabolic.Exponent)
        (Ω : Set (PParabolic.Space n)) (U : Set (PParabolic.Space n × ℝ)) (hΩ : IsOpen Ω)
        (y : PParabolic.Space n) {ρ : ℝ} (hρ : 0 < ρ)
        (I J : Set ℝ) (hI : IsOpen I)
        (hJbetween : ∀ x z y : ℝ, x ∈ J → y ∈ J → x ≤ z → z ≤ y → z ∈ J)
        (f df A : ℝ → ℝ) (hf : Measurable f)
        (hdfcont : ContinuousOn df I) (hAcont : ContinuousOn A I)
        (hmono : StrictMonoOn f I) (himage : f '' I = J)
        (hder : ∀ τ ∈ I, HasDerivAt f (df τ) τ)
        (hdfpos : ∀ τ ∈ I, 0 < df τ) (hApos : ∀ τ ∈ I, 0 < A τ)
        (hU : U = (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, f z.2)) ''
          (Ω ×ˢ I))
        (u : PParabolic.Space n × ℝ → ℝ) (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
        PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ I)
          (fun z => A z.2 * u (y + ρ • z.1, f z.2))
          (fun z => (ρ * A z.2) • G (y + ρ • z.1, f z.2)) ∧
        ((∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
          ∀ᵐ z ∂volume.restrict (Ω ×ˢ I),
            0 ≤ A z.2 * u (y + ρ • z.1, f z.2)) := by
      let s : PParabolic.Space n → PParabolic.Space n := PParabolic.Equation.LocalEnergy.Scaling.affineSpace y ρ
      let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (s z.1, f z.2)
      have himageProduct : F '' (Ω ×ˢ I) = (s '' Ω) ×ˢ J := by
        ext z
        constructor
        · rintro ⟨w, ⟨hwΩ, hwI⟩, rfl⟩
          exact ⟨⟨w.1, hwΩ, rfl⟩, himage ▸ Set.mem_image_of_mem f hwI⟩
        · rintro ⟨⟨x, hx, hxs⟩, ht⟩
          have ht' : z.2 ∈ f '' I := himage.symm ▸ ht
          obtain ⟨τ, hτ, htτ⟩ := ht'
          exact ⟨(x, τ), ⟨hx, hτ⟩, Prod.ext hxs htτ⟩
      have hU' : U = F '' (Ω ×ˢ I) := by
        simpa [F, s, PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hU
      have hinj : Set.InjOn f I := by
        intro x hx y' hy hxy
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (ne_of_lt (hmono hx hy hlt)) hxy
        · exact (ne_of_lt (hmono hy hx hgt)) hxy.symm
      have hweight : AEMeasurable (fun τ => ENNReal.ofReal |df τ|)
          (volume.restrict I) := by
        have hcont : ContinuousOn (fun τ => ENNReal.ofReal |df τ|) I :=
          ENNReal.continuous_ofReal.continuousOn.comp hdfcont.abs
            (fun _ _ => Set.mem_univ _)
        exact hcont.aemeasurable hI.measurableSet
      have hweightpos : ∀ᵐ τ ∂volume.restrict I,
          ENNReal.ofReal |df τ| ≠ 0 := by
        filter_upwards [ae_restrict_mem hI.measurableSet] with τ hτ
        exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (ne_of_gt (hdfpos τ hτ)))).ne'
      have hq0 := PParabolic.Regularity.Internal.affine_space_time_quasiMeasurePreserving_on_sets y hρ
        hI.measurableSet f df hf hinj himage hder hweight hweightpos Ω
      have hμsource : (volume.restrict Ω).prod (volume.restrict I) =
          volume.restrict (Ω ×ˢ I) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hμtarget : (volume.restrict (s '' Ω)).prod (volume.restrict J) =
          volume.restrict ((s '' Ω) ×ˢ J) := by
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hq0' : Measure.QuasiMeasurePreserving F
          ((volume.restrict Ω).prod (volume.restrict I))
          ((volume.restrict (s '' Ω)).prod (volume.restrict J)) := by
        simpa [F, s, PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hq0
      have hq : Measure.QuasiMeasurePreserving F
          (volume.restrict (Ω ×ˢ I)) (volume.restrict U) := by
        have hq' := hq0'
        rw [hμsource, hμtarget, ← himageProduct, ← hU'] at hq'
        exact hq'
      have hAcontProd : ContinuousOn (fun z : PParabolic.Space n × ℝ => A z.2)
          (Ω ×ˢ I) := by
        apply hAcont.comp continuous_snd.continuousOn
        intro z hz
        exact hz.2
      have hGradCoeffCont : ContinuousOn (fun z : PParabolic.Space n × ℝ => ρ * A z.2)
          (Ω ×ˢ I) := continuousOn_const.mul hAcontProd
      have hAmeas : AEStronglyMeasurable (fun z : PParabolic.Space n × ℝ => A z.2)
          (volume.restrict (Ω ×ˢ I)) :=
        hAcontProd.aestronglyMeasurable (hΩ.measurableSet.prod hI.measurableSet)
      have hGradCoeffMeas : AEStronglyMeasurable
          (fun z : PParabolic.Space n × ℝ => ρ * A z.2) (volume.restrict (Ω ×ˢ I)) :=
        hGradCoeffCont.aestronglyMeasurable (hΩ.measurableSet.prod hI.measurableSet)
      have hRaw : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ I)
          (fun z => A z.2 * u (F z)) (fun z => (ρ * A z.2) • G (F z)) := by
        have hvalue : AEStronglyMeasurable (fun z => A z.2 * u (F z))
            (volume.restrict (Ω ×ˢ I)) :=
          hAmeas.mul (hu.1.comp_quasiMeasurePreserving hq)
        have hgradient : AEStronglyMeasurable (fun z => (ρ * A z.2) • G (F z))
            (volume.restrict (Ω ×ˢ I)) :=
          hGradCoeffMeas.smul (hu.2.1.comp_quasiMeasurePreserving hq)
        refine ⟨hvalue, hgradient, ?_⟩
        intro D hD hDc a b hab hbox
        by_cases hDne : D.Nonempty
        · obtain ⟨x₀, hx₀⟩ := hDne
          have hwindow : Icc a b ⊆ I := by
            intro τ hτ
            have hpair : (x₀, τ) ∈ closure D ×ˢ Icc a b :=
              ⟨subset_closure hx₀, hτ⟩
            exact (hbox hpair).2
          let D' := s '' D
          let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hρ
          have hclosure : closure D' = s '' closure D := by
            have heq : D' = e '' D := rfl
            rw [heq]
            exact (e.image_closure D).symm
          have hfaJ : f a ∈ J := himage ▸ Set.mem_image_of_mem f (hwindow ⟨le_rfl, hab.le⟩)
          have hfbJ : f b ∈ J := himage ▸ Set.mem_image_of_mem f (hwindow ⟨hab.le, le_rfl⟩)
          have hsource : closure D' ×ˢ Icc (f a) (f b) ⊆ U := by
            rintro ⟨x', t'⟩ ⟨hx', ht'⟩
            rw [hclosure] at hx'
            obtain ⟨x, hx, rfl⟩ := hx'
            have htJ : t' ∈ J := hJbetween (f a) t' (f b) hfaJ hfbJ ht'.1 ht'.2
            obtain ⟨τ, hτ, hτeq⟩ := himage.symm ▸ htJ
            have hτleft : a ≤ τ := by
              by_contra hn
              have hlt : τ < a := lt_of_not_ge hn
              have hbad := hmono hτ (hwindow ⟨le_rfl, hab.le⟩) hlt
              rw [hτeq] at hbad
              exact (not_lt_of_ge ht'.1) hbad
            have hτright : τ ≤ b := by
              by_contra hn
              have hlt : b < τ := lt_of_not_ge hn
              have hbad := hmono (hwindow ⟨hab.le, le_rfl⟩) hτ hlt
              rw [hτeq] at hbad
              exact (not_lt_of_ge ht'.2) hbad
            have hpair : (x, τ) ∈ Ω ×ˢ I := hbox ⟨hx, ⟨hτleft, hτright⟩⟩
            rw [hU']
            refine ⟨(x, τ), hpair, ?_⟩
            simp [F, hτeq]
          exact PParabolic.Regularity.Internal.affine_hasEnergyOn_window_of_interval p y hρ hab hJbetween
            f df A hf hdfcont hAcont hmono himage hder hdfpos hApos hwindow
            D hD hDc U u G hu hsource
        · have hDempty : D = ∅ := eq_empty_iff_forall_notMem.mpr (by
            intro x hx
            exact hDne ⟨x, hx⟩)
          subst D
          exact PParabolic.Regularity.Internal.hasEnergyOn_empty p a b
            (fun z => A z.2 * u (F z)) (fun z => (ρ * A z.2) • G (F z))
      have hRaw' : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ I)
          (fun z => A z.2 * u (y + ρ • z.1, f z.2))
          (fun z => (ρ * A z.2) • G (y + ρ • z.1, f z.2)) := by
        simpa [F, s, PParabolic.Equation.LocalEnergy.Scaling.affineSpace] using hRaw
      refine ⟨hRaw', ?_⟩
      intro hnonneg
      have htimeMem : ∀ᵐ z ∂volume.restrict (Ω ×ˢ I), z.2 ∈ I := by
        filter_upwards [ae_restrict_mem (hΩ.measurableSet.prod hI.measurableSet)] with z hz
        exact hz.2
      have hnonneg' := hq.ae hnonneg
      filter_upwards [hnonneg', htimeMem] with z hz hzt
      exact mul_nonneg (hApos z.2 hzt).le hz



    theorem _root_.PParabolic.Regularity.Internal.affine_window_lp_integral_estimates {n : ℕ} (p : PParabolic.Exponent)
        (y : PParabolic.Space n) {ρ : ℝ} (hρ : 0 < ρ)
        {I J : Set ℝ} (hJbetween : ∀ x z y : ℝ, x ∈ J → y ∈ J → x ≤ z → z ≤ y → z ∈ J)
        (f df A : ℝ → ℝ) (hf : Measurable f)
        (hdfcont : ContinuousOn df I) (hAcont : ContinuousOn A I)
        (hmono : StrictMonoOn f I) (himage : f '' I = J)
        (hder : ∀ τ ∈ I, HasDerivAt f (df τ) τ)
        (hdfpos : ∀ τ ∈ I, 0 < df τ) (hApos : ∀ τ ∈ I, 0 < A τ)
        (l r : ℝ) (hlr : l < r) (hwindow : Icc l r ⊆ I)
        (D : Set (PParabolic.Space n)) (hD : IsOpen D) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (hsource : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
          ((fun x : PParabolic.Space n => y + ρ • x) '' D) (f l) (f r) u G)
        (htarget : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D l r
          (fun z => A z.2 * u (y + ρ • z.1, f z.2))
          (fun z => (ρ * A z.2) • G (y + ρ • z.1, f z.2))) :
        ∃ m Astar : ℝ, 0 < m ∧ 0 < Astar ∧
          (∀ τ ∈ Icc l r, m ≤ df τ ∧ A τ ≤ Astar) ∧
          (∃ τm τM, τm ∈ Icc l r ∧ τM ∈ Icc l r ∧
            m = df τm ∧ Astar = A τM) ∧
          Integrable (fun z : PParabolic.Space n × ℝ => ‖u z‖ ^ p.val)
            (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
              ((fun x : PParabolic.Space n => y + ρ • x) '' D) (f l) (f r)) ∧
          Integrable (fun z : PParabolic.Space n × ℝ => ‖G z‖ ^ p.val)
            (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
              ((fun x : PParabolic.Space n => y + ρ • x) '' D) (f l) (f r)) ∧
          (∫⁻ z, ‖A z.2 * u (y + ρ • z.1, f z.2)‖ₑ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D l r) ≤
            ENNReal.ofReal (Astar ^ p.val) *
              ENNReal.ofReal ((ρ ^ n)⁻¹) * (ENNReal.ofReal m)⁻¹ *
              (∫⁻ z, ‖u z‖ₑ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                ((fun x : PParabolic.Space n => y + ρ • x) '' D) (f l) (f r)) ∧
          (∫⁻ z, ‖(ρ * A z.2) • G (y + ρ • z.1, f z.2)‖ₑ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D l r) ≤
            ENNReal.ofReal ((ρ * Astar) ^ p.val) *
              ENNReal.ofReal ((ρ ^ n)⁻¹) * (ENNReal.ofReal m)⁻¹ *
              (∫⁻ z, ‖G z‖ₑ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                ((fun x : PParabolic.Space n => y + ρ • x) '' D) (f l) (f r)) ∧
          Integrable (fun z : PParabolic.Space n × ℝ =>
            ‖A z.2 * u (y + ρ • z.1, f z.2)‖ ^ p.val)
            (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D l r) ∧
          Integrable (fun z : PParabolic.Space n × ℝ =>
            ‖(ρ * A z.2) • G (y + ρ • z.1, f z.2)‖ ^ p.val)
            (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D l r) ∧
          (∫ z, ‖A z.2 * u (y + ρ • z.1, f z.2)‖ ^ p.val ∂
            PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D l r) ≤
            Astar ^ p.val * (ρ ^ n)⁻¹ * m⁻¹ *
              (∫ z, ‖u z‖ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                ((fun x : PParabolic.Space n => y + ρ • x) '' D) (f l) (f r)) ∧
          (∫ z, ‖(ρ * A z.2) • G (y + ρ • z.1, f z.2)‖ ^ p.val ∂
            PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D l r) ≤
            (ρ * Astar) ^ p.val * (ρ ^ n)⁻¹ * m⁻¹ *
              (∫ z, ‖G z‖ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                ((fun x : PParabolic.Space n => y + ρ • x) '' D) (f l) (f r)) := by
      have hlI : l ∈ I := hwindow (left_mem_Icc.mpr hlr.le)
      have hrI : r ∈ I := hwindow (right_mem_Icc.mpr hlr.le)
      have hmonoWin : StrictMonoOn f (Ioo l r) := by
        intro x hx z hz hxz
        exact hmono (hwindow ⟨hx.1.le, hx.2.le⟩)
          (hwindow ⟨hz.1.le, hz.2.le⟩) hxz
      have himageWin : f '' Ioo l r = Ioo (f l) (f r) := by
        ext t
        constructor
        · rintro ⟨τ, hτ, rfl⟩
          exact ⟨hmono hlI (hwindow ⟨hτ.1.le, hτ.2.le⟩) hτ.1,
            hmono (hwindow ⟨hτ.1.le, hτ.2.le⟩) hrI hτ.2⟩
        · intro ht
          have hflJ : f l ∈ J := himage ▸ Set.mem_image_of_mem f hlI
          have hfrJ : f r ∈ J := himage ▸ Set.mem_image_of_mem f hrI
          have htJ : t ∈ J := hJbetween (f l) t (f r) hflJ hfrJ ht.1.le ht.2.le
          have htImage : t ∈ f '' I := himage.symm ▸ htJ
          obtain ⟨τ, hτ, hτeq⟩ := htImage
          have hleft : l < τ := by
            by_contra hn
            have hle : τ ≤ l := le_of_not_gt hn
            by_cases heq : τ = l
            · subst τ
              rw [← hτeq] at ht
              exact (lt_irrefl (f l)) ht.1
            · have hlt : τ < l := lt_of_le_of_ne hle heq
              have hmono' := hmono hτ hlI hlt
              rw [← hτeq] at ht
              exact (not_lt_of_ge hmono'.le) ht.1
          have hright : τ < r := by
            by_contra hn
            have hle : r ≤ τ := le_of_not_gt hn
            by_cases heq : r = τ
            · subst τ
              rw [← hτeq] at ht
              exact (lt_irrefl (f r)) ht.2
            · have hlt : r < τ := lt_of_le_of_ne hle heq
              have hmono' := hmono hrI hτ hlt
              rw [← hτeq] at ht
              exact (not_lt_of_ge hmono'.le) ht.2
          exact ⟨τ, ⟨hleft, hright⟩, hτeq⟩
      have hfderWin : ∀ τ ∈ Ioo l r, HasDerivAt f (df τ) τ := by
        intro τ hτ
        exact hder τ (hwindow ⟨hτ.1.le, hτ.2.le⟩)
      have hdfposWin : ∀ τ ∈ Ioo l r, 0 < df τ := by
        intro τ hτ
        exact hdfpos τ (hwindow ⟨hτ.1.le, hτ.2.le⟩)
      obtain ⟨m, Astar, hm, hAstar, hattain, hbounds⟩ := Wiener.affine_compact_time_bounds hlr.le df A
        (hdfcont.mono hwindow) (fun τ hτ => hdfpos τ (hwindow hτ))
        (hAcont.mono hwindow) (fun τ hτ => hApos τ (hwindow hτ))
      obtain ⟨τm, τM, hτm, hτM, hmEq, hAeq⟩ := hattain
      have hlower : ∀ τ ∈ Ioo l r, m ≤ df τ := by
        intro τ hτ
        exact (hbounds τ ⟨hτ.1.le, hτ.2.le⟩).1
      have hAupper : ∀ τ ∈ Ioo l r, A τ ≤ Astar := by
        intro τ hτ
        exact (hbounds τ ⟨hτ.1.le, hτ.2.le⟩).2
      have hIoo : Ioo l r ⊆ I := by
        intro τ hτ
        exact hwindow ⟨hτ.1.le, hτ.2.le⟩
      have hweight : AEMeasurable (fun τ => ENNReal.ofReal |df τ|)
          (volume.restrict (Ioo l r)) := by
        have hcont : ContinuousOn (fun τ => ENNReal.ofReal |df τ|) (Ioo l r) :=
          ENNReal.continuous_ofReal.continuousOn.comp
            (hdfcont.mono hIoo).abs (fun _ _ => Set.mem_univ _)
        exact hcont.aemeasurable measurableSet_Ioo
      have hweightpos : ∀ᵐ τ ∂volume.restrict (Ioo l r),
          ENNReal.ofReal |df τ| ≠ 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
        exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (ne_of_gt (hdfposWin τ hτ)))).ne'
      have hqF := PParabolic.Regularity.Internal.affine_space_time_quasiMeasurePreserving y hρ f df hf
        hmonoWin himageWin hfderWin hweight hweightpos D
      have hmap := PParabolic.Regularity.Internal.affine_space_time_map_le y hρ m hm f df hf
        hmonoWin himageWin hfderWin hdfposWin hlower D
      let μ := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D l r
      let ν := PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
        ((fun x : PParabolic.Space n => y + ρ • x) '' D) (f l) (f r)
      let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (y + ρ • z.1, f z.2)
      let C : ℝ≥0∞ := ENNReal.ofReal ((ρ ^ n)⁻¹) * (ENNReal.ofReal m)⁻¹
      have hCne : C ≠ ⊤ := by
        dsimp [C]
        apply ENNReal.mul_ne_top
        · exact ENNReal.ofReal_ne_top
        · exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
      have huMeas : AEStronglyMeasurable u ν := hsource.value_memLp.1
      have hGMeas : AEStronglyMeasurable G ν := hsource.gradient_memLp.1
      have huMapMeas : AEStronglyMeasurable u (Measure.map F μ) :=
        huMeas.mono_ac hqF.absolutelyContinuous
      have hGMapMeas : AEStronglyMeasurable G (Measure.map F μ) :=
        hGMeas.mono_ac hqF.absolutelyContinuous
      have huPowMeas : AEMeasurable (fun z => ‖u z‖ₑ ^ p.val) (Measure.map F μ) :=
        huMapMeas.enorm.pow_const p.val
      have hGPowMeas : AEMeasurable (fun z => ‖G z‖ₑ ^ p.val) (Measure.map F μ) :=
        hGMapMeas.enorm.pow_const p.val
      have hμeq : μ = volume.restrict (D ×ˢ Ioo l r) := by
        change (volume.restrict D).prod (volume.restrict (Ioo l r)) = _
        rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have htimeMem : ∀ᵐ z ∂μ, z.2 ∈ Ioo l r := by
        rw [hμeq]
        filter_upwards [ae_restrict_mem (hD.measurableSet.prod measurableSet_Ioo)] with z hz
        exact hz.2
      have hcompU :
          (∫⁻ z, ‖u (F z)‖ₑ ^ p.val ∂μ) ≤
            C * (∫⁻ z, ‖u z‖ₑ ^ p.val ∂ν) := by
        calc
          (∫⁻ z, ‖u (F z)‖ₑ ^ p.val ∂μ) =
              ∫⁻ z, ‖u z‖ₑ ^ p.val ∂Measure.map F μ :=
            (lintegral_map' huPowMeas hqF.aemeasurable).symm
          _ ≤ ∫⁻ z, ‖u z‖ₑ ^ p.val ∂(C • ν) :=
            lintegral_mono' hmap le_rfl
          _ = C * (∫⁻ z, ‖u z‖ₑ ^ p.val ∂ν) := by
            rw [lintegral_smul_measure, smul_eq_mul]
      have hcompG :
          (∫⁻ z, ‖G (F z)‖ₑ ^ p.val ∂μ) ≤
            C * (∫⁻ z, ‖G z‖ₑ ^ p.val ∂ν) := by
        calc
          (∫⁻ z, ‖G (F z)‖ₑ ^ p.val ∂μ) =
              ∫⁻ z, ‖G z‖ₑ ^ p.val ∂Measure.map F μ :=
            (lintegral_map' hGPowMeas hqF.aemeasurable).symm
          _ ≤ ∫⁻ z, ‖G z‖ₑ ^ p.val ∂(C • ν) :=
            lintegral_mono' hmap le_rfl
          _ = C * (∫⁻ z, ‖G z‖ₑ ^ p.val ∂ν) := by
            rw [lintegral_smul_measure, smul_eq_mul]
      have hvaluePoint : ∀ z : PParabolic.Space n × ℝ, z.2 ∈ Ioo l r →
          ‖A z.2 * u (F z)‖ₑ ^ p.val ≤
            ENNReal.ofReal Astar ^ p.val * ‖u (F z)‖ₑ ^ p.val := by
        intro z htime
        have hposA := hApos z.2 (hwindow ⟨htime.1.le, htime.2.le⟩)
        have hboundA := hAupper z.2 htime
        rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ p.pos.le]
        have hnormA : ‖A z.2‖ₑ = ENNReal.ofReal (A z.2) :=
          Real.enorm_eq_ofReal hposA.le
        rw [hnormA]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal hboundA) p.pos.le) _
      have hgradPoint : ∀ z : PParabolic.Space n × ℝ, z.2 ∈ Ioo l r →
          ‖(ρ * A z.2) • G (F z)‖ₑ ^ p.val ≤
            ENNReal.ofReal (ρ * Astar) ^ p.val * ‖G (F z)‖ₑ ^ p.val := by
        intro z htime
        have hposA := mul_pos hρ (hApos z.2 (hwindow ⟨htime.1.le, htime.2.le⟩))
        have hboundA := mul_le_mul_of_nonneg_left
          (hAupper z.2 htime) hρ.le
        rw [enorm_smul, Real.enorm_eq_ofReal hposA.le,
          ENNReal.mul_rpow_of_nonneg _ _ p.pos.le]
        exact mul_le_mul_left (ENNReal.rpow_le_rpow
          (ENNReal.ofReal_le_ofReal hboundA) p.pos.le) _
      have hvalueBound :
          (∫⁻ z, ‖A z.2 * u (F z)‖ₑ ^ p.val ∂μ) ≤
            ENNReal.ofReal Astar ^ p.val * C *
              (∫⁻ z, ‖u z‖ₑ ^ p.val ∂ν) := by
        calc
          _ ≤ ∫⁻ z, ENNReal.ofReal Astar ^ p.val * ‖u (F z)‖ₑ ^ p.val ∂μ :=
            (by
              apply lintegral_mono_ae
              filter_upwards [htimeMem] with z hz
              exact hvaluePoint z hz)
          _ = ENNReal.ofReal Astar ^ p.val *
              (∫⁻ z, ‖u (F z)‖ₑ ^ p.val ∂μ) := by
            rw [lintegral_const_mul' _ _ (by
              exact ENNReal.rpow_ne_top_of_nonneg p.pos.le ENNReal.ofReal_ne_top)]
          _ ≤ _ := by
            calc
              ENNReal.ofReal Astar ^ p.val * (∫⁻ z, ‖u (F z)‖ₑ ^ p.val ∂μ) ≤
                  ENNReal.ofReal Astar ^ p.val *
                    (C * (∫⁻ z, ‖u z‖ₑ ^ p.val ∂ν)) :=
                mul_le_mul_right hcompU _
              _ = ENNReal.ofReal Astar ^ p.val * C *
                  (∫⁻ z, ‖u z‖ₑ ^ p.val ∂ν) := by simp [C, mul_assoc]
      have hgradBound :
          (∫⁻ z, ‖(ρ * A z.2) • G (F z)‖ₑ ^ p.val ∂μ) ≤
            ENNReal.ofReal (ρ * Astar) ^ p.val * C *
              (∫⁻ z, ‖G z‖ₑ ^ p.val ∂ν) := by
        calc
          _ ≤ ∫⁻ z, ENNReal.ofReal (ρ * Astar) ^ p.val * ‖G (F z)‖ₑ ^ p.val ∂μ :=
            (by
              apply lintegral_mono_ae
              filter_upwards [htimeMem] with z hz
              exact hgradPoint z hz)
          _ = ENNReal.ofReal (ρ * Astar) ^ p.val *
              (∫⁻ z, ‖G (F z)‖ₑ ^ p.val ∂μ) := by
            rw [lintegral_const_mul' _ _ (by
              exact ENNReal.rpow_ne_top_of_nonneg p.pos.le ENNReal.ofReal_ne_top)]
          _ ≤ _ := by
            calc
              ENNReal.ofReal (ρ * Astar) ^ p.val * (∫⁻ z, ‖G (F z)‖ₑ ^ p.val ∂μ) ≤
                  ENNReal.ofReal (ρ * Astar) ^ p.val *
                    (C * (∫⁻ z, ‖G z‖ₑ ^ p.val ∂ν)) :=
                mul_le_mul_right hcompG _
              _ = ENNReal.ofReal (ρ * Astar) ^ p.val * C *
                  (∫⁻ z, ‖G z‖ₑ ^ p.val ∂ν) := by simp [C, mul_assoc]
      have hVmem : Integrable (fun z : PParabolic.Space n × ℝ =>
          ‖A z.2 * u (F z)‖ ^ p.val) μ := by
        simpa only [PParabolic.Exponent.q_toReal] using
          htarget.value_memLp.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
      have hHmem : Integrable (fun z : PParabolic.Space n × ℝ =>
          ‖(ρ * A z.2) • G (F z)‖ ^ p.val) μ := by
        simpa only [PParabolic.Exponent.q_toReal] using
          htarget.gradient_memLp.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
      have hVofReal : ENNReal.ofReal
          (∫ z, ‖A z.2 * u (F z)‖ ^ p.val ∂μ) =
          ∫⁻ z, ‖A z.2 * u (F z)‖ₑ ^ p.val ∂μ := by
        rw [ofReal_integral_eq_lintegral_ofReal hVmem
          (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) p.val)]
        apply lintegral_congr_ae
        filter_upwards with z
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le, ofReal_norm]
      have hHofReal : ENNReal.ofReal
          (∫ z, ‖(ρ * A z.2) • G (F z)‖ ^ p.val ∂μ) =
          ∫⁻ z, ‖(ρ * A z.2) • G (F z)‖ₑ ^ p.val ∂μ := by
        rw [ofReal_integral_eq_lintegral_ofReal hHmem
          (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) p.val)]
        apply lintegral_congr_ae
        filter_upwards with z
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le, ofReal_norm]
      have hUofReal : ENNReal.ofReal
          (∫ z, ‖u z‖ ^ p.val ∂ν) =
          ∫⁻ z, ‖u z‖ₑ ^ p.val ∂ν := by
        rw [ofReal_integral_eq_lintegral_ofReal
          (by simpa only [ν, PParabolic.Exponent.q_toReal] using
            hsource.value_memLp.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne)
          (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) p.val)]
        apply lintegral_congr_ae
        filter_upwards with z
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le, ofReal_norm]
      have hGofReal : ENNReal.ofReal
          (∫ z, ‖G z‖ ^ p.val ∂ν) =
          ∫⁻ z, ‖G z‖ₑ ^ p.val ∂ν := by
        rw [ofReal_integral_eq_lintegral_ofReal
          (by simpa only [ν, PParabolic.Exponent.q_toReal] using
            hsource.gradient_memLp.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne)
          (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg _) p.val)]
        apply lintegral_congr_ae
        filter_upwards with z
        rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) p.pos.le, ofReal_norm]
      have hcoeffU :
          ENNReal.ofReal (Astar ^ p.val * (ρ ^ n)⁻¹ * m⁻¹) =
            ENNReal.ofReal Astar ^ p.val * ENNReal.ofReal ((ρ ^ n)⁻¹) *
              (ENNReal.ofReal m)⁻¹ := by
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Astar ^ p.val * (ρ ^ n)⁻¹)]
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Astar ^ p.val)]
        rw [ENNReal.ofReal_rpow_of_pos hAstar,
          ENNReal.ofReal_inv_of_pos (pow_pos hρ n), ENNReal.ofReal_inv_of_pos hm]
      have hcoeffG :
          ENNReal.ofReal ((ρ * Astar) ^ p.val * (ρ ^ n)⁻¹ * m⁻¹) =
            ENNReal.ofReal (ρ * Astar) ^ p.val * ENNReal.ofReal ((ρ ^ n)⁻¹) *
              (ENNReal.ofReal m)⁻¹ := by
        rw [ENNReal.ofReal_mul
          (by positivity : 0 ≤ (ρ * Astar) ^ p.val * (ρ ^ n)⁻¹)]
        rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (ρ * Astar) ^ p.val)]
        rw [ENNReal.ofReal_rpow_of_pos (mul_pos hρ hAstar),
          ENNReal.ofReal_inv_of_pos (pow_pos hρ n), ENNReal.ofReal_inv_of_pos hm]
      have hvalueReal :
          (∫ z, ‖A z.2 * u (F z)‖ ^ p.val ∂μ) ≤
            Astar ^ p.val * (ρ ^ n)⁻¹ * m⁻¹ *
              (∫ z, ‖u z‖ ^ p.val ∂ν) := by
        have hnonneg : 0 ≤ Astar ^ p.val * (ρ ^ n)⁻¹ * m⁻¹ *
            (∫ z, ‖u z‖ ^ p.val ∂ν) := by
          positivity
        apply (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
        calc
          ENNReal.ofReal (∫ z, ‖A z.2 * u (F z)‖ ^ p.val ∂μ) =
              ∫⁻ z, ‖A z.2 * u (F z)‖ₑ ^ p.val ∂μ := hVofReal
          _ ≤ ENNReal.ofReal Astar ^ p.val * C *
              (∫⁻ z, ‖u z‖ₑ ^ p.val ∂ν) := hvalueBound
          _ = (ENNReal.ofReal Astar ^ p.val * ENNReal.ofReal ((ρ ^ n)⁻¹) *
              (ENNReal.ofReal m)⁻¹) * (∫⁻ z, ‖u z‖ₑ ^ p.val ∂ν) := by
            simp [C, mul_assoc]
          _ = ENNReal.ofReal (Astar ^ p.val * (ρ ^ n)⁻¹ * m⁻¹) *
              (∫⁻ z, ‖u z‖ₑ ^ p.val ∂ν) := by rw [← hcoeffU]
          _ = ENNReal.ofReal (Astar ^ p.val * (ρ ^ n)⁻¹ * m⁻¹ *
              (∫ z, ‖u z‖ ^ p.val ∂ν)) := by
            rw [← hUofReal, ← ENNReal.ofReal_mul (by positivity :
              0 ≤ Astar ^ p.val * (ρ ^ n)⁻¹ * m⁻¹)]
      have hgradReal :
          (∫ z, ‖(ρ * A z.2) • G (F z)‖ ^ p.val ∂μ) ≤
            (ρ * Astar) ^ p.val * (ρ ^ n)⁻¹ * m⁻¹ *
              (∫ z, ‖G z‖ ^ p.val ∂ν) := by
        have hnonneg : 0 ≤ (ρ * Astar) ^ p.val * (ρ ^ n)⁻¹ * m⁻¹ *
            (∫ z, ‖G z‖ ^ p.val ∂ν) := by
          positivity
        apply (ENNReal.ofReal_le_ofReal_iff hnonneg).mp
        calc
          ENNReal.ofReal (∫ z, ‖(ρ * A z.2) • G (F z)‖ ^ p.val ∂μ) =
              ∫⁻ z, ‖(ρ * A z.2) • G (F z)‖ₑ ^ p.val ∂μ := hHofReal
          _ ≤ ENNReal.ofReal (ρ * Astar) ^ p.val * C *
              (∫⁻ z, ‖G z‖ₑ ^ p.val ∂ν) := hgradBound
          _ = (ENNReal.ofReal (ρ * Astar) ^ p.val * ENNReal.ofReal ((ρ ^ n)⁻¹) *
              (ENNReal.ofReal m)⁻¹) * (∫⁻ z, ‖G z‖ₑ ^ p.val ∂ν) := by
            simp [C, mul_assoc]
          _ = ENNReal.ofReal ((ρ * Astar) ^ p.val * (ρ ^ n)⁻¹ * m⁻¹) *
              (∫⁻ z, ‖G z‖ₑ ^ p.val ∂ν) := by rw [← hcoeffG]
          _ = ENNReal.ofReal ((ρ * Astar) ^ p.val * (ρ ^ n)⁻¹ * m⁻¹ *
              (∫ z, ‖G z‖ ^ p.val ∂ν)) := by
            rw [← hGofReal, ← ENNReal.ofReal_mul (by positivity :
              0 ≤ (ρ * Astar) ^ p.val * (ρ ^ n)⁻¹ * m⁻¹)]

      refine ⟨m, Astar, hm, hAstar, hbounds, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨τm, τM, hτm, hτM, hmEq, hAeq⟩
      · simpa only [PParabolic.Exponent.q_toReal] using
          hsource.value_memLp.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
      · simpa only [PParabolic.Exponent.q_toReal] using
          hsource.gradient_memLp.integrable_norm_rpow p.q_ne_zero p.q_lt_top.ne
      · simpa [μ, ν, C, F, mul_assoc, ENNReal.ofReal_rpow_of_nonneg hAstar.le p.pos.le] using hvalueBound
      · simpa [μ, ν, C, F, mul_assoc, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hρ.le hAstar.le) p.pos.le] using hgradBound
      · simpa [μ, F] using hVmem
      · simpa [μ, F] using hHmem
      · simpa [μ, ν, F] using hvalueReal
      · simpa [μ, ν, F] using hgradReal



    theorem _root_.PParabolic.Regularity.Internal.affine_compact_jacobian_amplitude_bounds {a b : ℝ} (hab : a ≤ b)
        (n : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (df A : ℝ → ℝ)
        (hdfcont : ContinuousOn df (Icc a b))
        (hdfpos : ∀ τ ∈ Icc a b, 0 < df τ)
        (hAcont : ContinuousOn A (Icc a b))
        (hApos : ∀ τ ∈ Icc a b, 0 < A τ) :
        ∃ m dstar Astar : ℝ, 0 < m ∧ 0 < dstar ∧ 0 < Astar ∧
          ∀ τ ∈ Icc a b,
            m ≤ df τ ∧ df τ ≤ dstar ∧ A τ ≤ Astar ∧
            0 < ρ ^ n * df τ ∧ ρ ^ n * df τ ≤ ρ ^ n * dstar ∧
            (ρ ^ n * df τ)⁻¹ ≤ (ρ ^ n * m)⁻¹ ∧ ρ * A τ ≤ ρ * Astar := by
      have hI : IsCompact (Icc a b) := isCompact_Icc
      have hInonempty : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab⟩
      obtain ⟨τM, hτM, hmax⟩ := hI.exists_isMaxOn hInonempty hdfcont
      obtain ⟨m, Astar, hm, hAstar, _hattain, hbounds⟩ := Wiener.affine_compact_time_bounds hab df A
        hdfcont (fun τ hτ => hdfpos τ hτ) hAcont (fun τ hτ => hApos τ hτ)
      refine ⟨m, df τM, Astar, hm, hdfpos τM hτM, hAstar, ?_⟩
      intro τ hτ
      have hdfle := hmax hτ
      have hAupper := (hbounds τ hτ).2
      have hjpos := mul_pos (pow_pos hρ n) (hdfpos τ hτ)
      have hjlower := mul_pos (pow_pos hρ n) hm
      have hjle : ρ ^ n * m ≤ ρ ^ n * df τ :=
        mul_le_mul_of_nonneg_left (hbounds τ hτ).1 (pow_nonneg hρ.le n)
      refine ⟨(hbounds τ hτ).1, hdfle, hAupper, hjpos,
        mul_le_mul_of_nonneg_left hdfle (pow_nonneg hρ.le n), ?_, ?_⟩
      · exact (inv_le_inv₀ hjpos hjlower).2 hjle
      · exact mul_le_mul_of_nonneg_left hAupper hρ.le


    theorem _root_.PParabolic.Regularity.Internal.affine_compact_local_jacobian_amplitude_bounds {n : ℕ}
        (Ω : Set (PParabolic.Space n)) {ρ : ℝ} (hρ : 0 < ρ) (I : Set ℝ)
        (df A : ℝ → ℝ) (hdfcont : ContinuousOn df I)
        (hdfpos : ∀ τ ∈ I, 0 < df τ) (hAcont : ContinuousOn A I)
        (hApos : ∀ τ ∈ I, 0 < A τ) (K : Set (PParabolic.Space n × ℝ))
        (hKcompact : IsCompact K) (hKsub : K ⊆ Ω ×ˢ I) :
        ∃ m dstar Astar : ℝ, 0 < m ∧ 0 < dstar ∧ 0 < Astar ∧
          ∀ z ∈ K,
            m ≤ df z.2 ∧ df z.2 ≤ dstar ∧ A z.2 ≤ Astar ∧
            0 < ρ ^ n * df z.2 ∧ ρ ^ n * df z.2 ≤ ρ ^ n * dstar ∧
            (ρ ^ n * df z.2)⁻¹ ≤ (ρ ^ n * m)⁻¹ ∧ ρ * A z.2 ≤ ρ * Astar := by
      classical
      by_cases hKne : K.Nonempty
      · let T : Set ℝ := K.image Prod.snd
        have hTcompact : IsCompact T := hKcompact.image continuous_snd
        have hTne : T.Nonempty := by
          rcases hKne with ⟨z, hz⟩
          exact ⟨z.2, ⟨z, hz, rfl⟩⟩
        have hTsub : T ⊆ I := by
          rintro τ ⟨z, hz, rfl⟩
          exact (hKsub hz).2
        have hdfT : ContinuousOn df T := hdfcont.mono hTsub
        have hAT : ContinuousOn A T := hAcont.mono hTsub
        obtain ⟨τm, hτm, hmin⟩ := hTcompact.exists_isMinOn hTne hdfT
        obtain ⟨τM, hτM, hmax⟩ := hTcompact.exists_isMaxOn hTne hdfT
        obtain ⟨τA, hτA, hmaxA⟩ := hTcompact.exists_isMaxOn hTne hAT
        refine ⟨df τm, df τM, A τA, hdfpos τm (hTsub hτm),
          hdfpos τM (hTsub hτM), hApos τA (hTsub hτA), ?_⟩
        intro z hz
        have hzt : z.2 ∈ T := ⟨z, hz, rfl⟩
        have hm : df τm ≤ df z.2 := hmin hzt
        have hd : df z.2 ≤ df τM := hmax hzt
        have hA : A z.2 ≤ A τA := hmaxA hzt
        have hjpos : 0 < ρ ^ n * df z.2 := mul_pos (pow_pos hρ n) (hdfpos z.2 (hTsub hzt))
        have hjlower : 0 < ρ ^ n * df τm := mul_pos (pow_pos hρ n) (hdfpos τm (hTsub hτm))
        have hjle : ρ ^ n * df τm ≤ ρ ^ n * df z.2 :=
          mul_le_mul_of_nonneg_left hm (pow_nonneg hρ.le n)
        refine ⟨hm, hd, hA, hjpos,
          mul_le_mul_of_nonneg_left hd (pow_nonneg hρ.le n), ?_,
          mul_le_mul_of_nonneg_left hA hρ.le⟩
        exact (inv_le_inv₀ hjpos hjlower).2 hjle
      · refine ⟨1, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
        intro z hz
        exact (hKne ⟨z, hz⟩).elim


    open Classical
    theorem _root_.PParabolic.Regularity.Internal.affine_raw_hasEnergyOnOpen_interval_with_local_estimates {n : ℕ}
        (p : PParabolic.Exponent) (Ω : Set (PParabolic.Space n)) (U : Set (PParabolic.Space n × ℝ))
        (hΩ : IsOpen Ω) (y : PParabolic.Space n) {ρ : ℝ} (hρ : 0 < ρ)
        (I J : Set ℝ) (hI : IsOpen I)
        (hJbetween : ∀ x z y : ℝ, x ∈ J → y ∈ J → x ≤ z → z ≤ y → z ∈ J)
        (f df A g dg : ℝ → ℝ)
        (hfC1 : ContDiffOn ℝ 1 f I) (hgC1 : ContDiffOn ℝ 1 g J)
        (hgf : ∀ τ ∈ I, g (f τ) = τ) (hfg : ∀ τ ∈ J, f (g τ) = τ)
        (hgder : ∀ τ ∈ J, HasDerivAt g (dg τ) τ)
        (hdgcont : ContinuousOn dg J) (hJopen : IsOpen J)
        (hdfcont : ContinuousOn df I) (hAcont : ContinuousOn A I)
        (hmono : StrictMonoOn f I) (himage : f '' I = J)
        (hder : ∀ τ ∈ I, HasDerivAt f (df τ) τ)
        (hdfpos : ∀ τ ∈ I, 0 < df τ) (hApos : ∀ τ ∈ I, 0 < A τ)
        (hU : U = (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, f z.2)) ''
          (Ω ×ˢ I)) (u : PParabolic.Space n × ℝ → ℝ)
        (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n)
        (hu : PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p U u G) :
        let F : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z => (y + ρ • z.1, f z.2)
        let FInv : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z =>
          (ρ⁻¹ • (z.1 - y), g z.2)
        let Fext : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z =>
          (y + ρ • z.1, (I.piecewise f 0) z.2)
        let FInvExt : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ := fun z =>
          (ρ⁻¹ • (z.1 - y), (J.piecewise g 0) z.2)
        (Set.MapsTo F (Ω ×ˢ I) U ∧ Set.MapsTo FInv U (Ω ×ˢ I) ∧
          (∀ z ∈ Ω ×ˢ I, FInv (F z) = z) ∧ (∀ z ∈ U, F (FInv z) = z) ∧
          ContDiffOn ℝ 1 F (Ω ×ˢ I) ∧ ContDiffOn ℝ 1 FInv U ∧
          (∀ z ∈ Ω ×ˢ I, (fderiv ℝ F z).det = ρ ^ n * df z.2) ∧
          (∀ z ∈ Ω ×ˢ I, 0 < (fderiv ℝ F z).det)) ∧
        (∀ z ∈ Ω ×ˢ I, Fext z = F z) ∧ (∀ z ∈ U, FInvExt z = FInv z) ∧
        Measure.QuasiMeasurePreserving Fext (volume.restrict (Ω ×ˢ I))
          (volume.restrict U) ∧
        Measure.QuasiMeasurePreserving FInvExt (volume.restrict U)
          (volume.restrict (Ω ×ˢ I)) ∧
        (∀ K : Set (PParabolic.Space n × ℝ), IsCompact K → K ⊆ Ω ×ˢ I →
          ∃ m dstar Astar : ℝ, 0 < m ∧ 0 < dstar ∧ 0 < Astar ∧
            ∀ z ∈ K,
              m ≤ df z.2 ∧ df z.2 ≤ dstar ∧ A z.2 ≤ Astar ∧
              0 < ρ ^ n * df z.2 ∧ ρ ^ n * df z.2 ≤ ρ ^ n * dstar ∧
              (ρ ^ n * df z.2)⁻¹ ≤ (ρ ^ n * m)⁻¹ ∧ ρ * A z.2 ≤ ρ * Astar) ∧
        (∀ a b : ℝ, a < b → Icc a b ⊆ I →
          ∃ M : ℝ, 0 < M ∧
            (∀ τ ∈ Icc (f a) (f b), |dg τ| ≤ M) ∧
            (∀ τ ∈ Icc (f a) (f b), J.piecewise g 0 τ = g τ) ∧
            Measure.QuasiMeasurePreserving (J.piecewise g 0)
              (volume.restrict (Icc (f a) (f b))) (volume.restrict (Icc a b)) ∧
            Measure.QuasiMeasurePreserving (J.piecewise g 0)
              (volume.restrict (Ioo (f a) (f b))) (volume.restrict (Ioo a b))) ∧
        (PParabolic.Equation.Internal.LocalEnergy.Weak.Raw.HasEnergyOnOpen p (Ω ×ˢ I)
          (fun z => A z.2 * u (y + ρ • z.1, (I.piecewise f 0) z.2))
          (fun z => (ρ * A z.2) • G (y + ρ • z.1, (I.piecewise f 0) z.2)) ∧
          ((∀ᵐ z ∂volume.restrict U, 0 ≤ u z) →
            ∀ᵐ z ∂volume.restrict (Ω ×ˢ I),
              0 ≤ A z.2 * u (y + ρ • z.1, (I.piecewise f 0) z.2))) ∧
        Measure.map f ((volume.restrict I).withDensity
          (fun τ => ENNReal.ofReal |df τ|)) = volume.restrict J ∧
        Measure.QuasiMeasurePreserving
          (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, (I.piecewise f 0) z.2))
          ((volume.restrict Ω).prod (volume.restrict I))
          ((volume.restrict ((fun x : PParabolic.Space n => y + ρ • x) '' Ω)).prod
            (volume.restrict J)) ∧
        (∀ τ ∈ I, (I.piecewise f 0) τ = f τ) ∧
        (∀ τ ∈ I, 0 < ρ ^ n * df τ) ∧
        (∀ a b : ℝ, a ≤ b → Icc a b ⊆ I →
          ∃ m dstar Astar : ℝ, 0 < m ∧ 0 < dstar ∧ 0 < Astar ∧
            ∀ τ ∈ Icc a b,
              m ≤ df τ ∧ df τ ≤ dstar ∧ A τ ≤ Astar ∧
              0 < ρ ^ n * df τ ∧ ρ ^ n * df τ ≤ ρ ^ n * dstar ∧
              (ρ ^ n * df τ)⁻¹ ≤ (ρ ^ n * m)⁻¹ ∧ ρ * A τ ≤ ρ * Astar) ∧
        (∀ (D : Set (PParabolic.Space n)), IsOpen D → IsCompact (closure D) →
          ∀ a b : ℝ, a < b → Icc a b ⊆ I →
            closure D ×ˢ Icc a b ⊆ Ω ×ˢ I →
            IsOpen ((fun x : PParabolic.Space n => y + ρ • x) '' D) ∧
            IsCompact (closure ((fun x : PParabolic.Space n => y + ρ • x) '' D)) ∧
            f a < f b ∧
            closure ((fun x : PParabolic.Space n => y + ρ • x) '' D) ×ˢ Icc (f a) (f b) ⊆ U ∧
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p
              ((fun x : PParabolic.Space n => y + ρ • x) '' D) (f a) (f b) u G ∧
            PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D a b
              (fun z => A z.2 * u (y + ρ • z.1, (I.piecewise f 0) z.2))
              (fun z => (ρ * A z.2) • G (y + ρ • z.1, (I.piecewise f 0) z.2)) ∧
            ∃ m Astar : ℝ, 0 < m ∧ 0 < Astar ∧
              (∀ τ ∈ Icc a b, m ≤ df τ ∧ A τ ≤ Astar) ∧
              (∃ τm τM, τm ∈ Icc a b ∧ τM ∈ Icc a b ∧
                m = df τm ∧ Astar = A τM) ∧
              Integrable (fun z : PParabolic.Space n × ℝ => ‖u z‖ ^ p.val)
                (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                  ((fun x : PParabolic.Space n => y + ρ • x) '' D) (f a) (f b)) ∧
              Integrable (fun z : PParabolic.Space n × ℝ => ‖G z‖ ^ p.val)
                (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                  ((fun x : PParabolic.Space n => y + ρ • x) '' D) (f a) (f b)) ∧
              (∫⁻ z, ‖A z.2 * u (y + ρ • z.1, (I.piecewise f 0) z.2)‖ₑ ^ p.val ∂
                PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
                ENNReal.ofReal (Astar ^ p.val) * ENNReal.ofReal ((ρ ^ n)⁻¹) *
                  (ENNReal.ofReal m)⁻¹ *
                  (∫⁻ z, ‖u z‖ₑ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                    ((fun x : PParabolic.Space n => y + ρ • x) '' D) (f a) (f b)) ∧
              (∫⁻ z, ‖(ρ * A z.2) • G (y + ρ • z.1, (I.piecewise f 0) z.2)‖ₑ ^ p.val ∂
                PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
                ENNReal.ofReal ((ρ * Astar) ^ p.val) * ENNReal.ofReal ((ρ ^ n)⁻¹) *
                  (ENNReal.ofReal m)⁻¹ *
                  (∫⁻ z, ‖G z‖ₑ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                    ((fun x : PParabolic.Space n => y + ρ • x) '' D) (f a) (f b)) ∧
              Integrable (fun z : PParabolic.Space n × ℝ =>
                ‖A z.2 * u (y + ρ • z.1, (I.piecewise f 0) z.2)‖ ^ p.val)
                (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
              Integrable (fun z : PParabolic.Space n × ℝ =>
                ‖(ρ * A z.2) • G (y + ρ • z.1, (I.piecewise f 0) z.2)‖ ^ p.val)
                (PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ∧
              (∫ z, ‖A z.2 * u (y + ρ • z.1, (I.piecewise f 0) z.2)‖ ^ p.val ∂
                PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
                Astar ^ p.val * (ρ ^ n)⁻¹ * m⁻¹ *
                  (∫ z, ‖u z‖ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                    ((fun x : PParabolic.Space n => y + ρ • x) '' D) (f a) (f b)) ∧
              (∫ z, ‖(ρ * A z.2) • G (y + ρ • z.1, (I.piecewise f 0) z.2)‖ ^ p.val ∂
                PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure D a b) ≤
                (ρ * Astar) ^ p.val * (ρ ^ n)⁻¹ * m⁻¹ *
                  (∫ z, ‖G z‖ ^ p.val ∂PParabolic.Equation.LocalEnergy.Weak.cylinderMeasure
                    ((fun x : PParabolic.Space n => y + ρ • x) '' D) (f a) (f b)))  := by
      let fhat : ℝ → ℝ := I.piecewise f 0
      have hfcont : ContinuousOn f I := by
        intro τ hτ
        exact (hder τ hτ).continuousAt.continuousWithinAt
      have hfhat : Measurable fhat := by
        change Measurable (I.piecewise f 0)
        exact ContinuousOn.measurable_piecewise hfcont continuous_zero.continuousOn
          hI.measurableSet
      have hfeq : Set.EqOn fhat f I := by
        intro τ hτ
        simp [fhat, hτ]
      have hmonoHat : StrictMonoOn fhat I := by
        intro x hx y' hy hxy
        rw [hfeq hx, hfeq hy]
        exact hmono hx hy hxy
      have himageHat : fhat '' I = J := by
        calc
          fhat '' I = f '' I := Set.image_congr hfeq
          _ = J := himage
      have hderHat : ∀ τ ∈ I, HasDerivAt fhat (df τ) τ := by
        intro τ hτ
        have hevent : fhat =ᶠ[nhds τ] f := by
          filter_upwards [hI.mem_nhds hτ] with s hs
          exact hfeq hs
        exact (hder τ hτ).congr_of_eventuallyEq hevent
      have hUhat : U = (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, fhat z.2)) ''
          (Ω ×ˢ I) := by
        rw [hU]
        apply Set.image_congr
        intro z hz
        exact Prod.ext rfl (hfeq hz.2).symm
      have hmain := PParabolic.Regularity.Internal.affine_raw_hasEnergyOnOpen_interval p Ω U hΩ y hρ
        (I := I) (J := J) hI hJbetween fhat df A hfhat hdfcont hAcont hmonoHat
        himageHat hderHat hdfpos hApos hUhat u G hu
      have hinj : Set.InjOn f I := by
        intro x hx z hz hxz
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (ne_of_lt (hmono hx hz hlt)) hxz
        · exact (ne_of_lt (hmono hz hx hgt)) hxz.symm
      have hweight : AEMeasurable (fun τ => ENNReal.ofReal |df τ|)
          (volume.restrict I) := by
        have hcont : ContinuousOn (fun τ => ENNReal.ofReal |df τ|) I :=
          ENNReal.continuous_ofReal.continuousOn.comp hdfcont.abs
            (fun _ _ => Set.mem_univ _)
        exact hcont.aemeasurable hI.measurableSet
      have hweightpos : ∀ᵐ τ ∂volume.restrict I,
          ENNReal.ofReal |df τ| ≠ 0 := by
        filter_upwards [ae_restrict_mem hI.measurableSet] with τ hτ
        exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (ne_of_gt (hdfpos τ hτ)))).ne'
      have htimeMap := Wiener.map_time_set_with_derivative hI.measurableSet f df hder hinj
      have htimeMap' : Measure.map f
          ((volume.restrict I).withDensity (fun τ => ENNReal.ofReal |df τ|)) =
          volume.restrict J := by
        simpa only [himage] using htimeMap
      have hinjHat : Set.InjOn fhat I := by
        intro x hx z hz hxz
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (ne_of_lt (hmonoHat hx hz hlt)) hxz
        · exact (ne_of_lt (hmonoHat hz hx hgt)) hxz.symm
      have hprodMap := PParabolic.Regularity.Internal.affine_space_time_quasiMeasurePreserving_on_sets y hρ
        hI.measurableSet fhat df hfhat hinjHat himageHat hderHat hweight hweightpos Ω
      have hC1bundle := PParabolic.Regularity.Internal.affine_space_time_C1_diffeomorphism Ω U y hρ I J f g df
        hfC1 hgC1 himage hder hdfpos hgf hfg hU
      have hginI : ∀ τ ∈ J, g τ ∈ I := by
        intro τ hτ
        have hτimage : τ ∈ f '' I := himage.symm ▸ hτ
        obtain ⟨s, hs, hsf⟩ := hτimage
        have hgs : g τ = s := by
          rw [← hsf]
          exact hgf s hs
        rw [hgs]
        exact hs
      have hdgpos : ∀ τ ∈ J, 0 < dg τ := by
        intro τ hτ
        have hcomp := (hder (g τ) (hginI τ hτ)).comp τ (hgder τ hτ)
        have hevent : (fun s : ℝ => f (g s)) =ᶠ[nhds τ] id := by
          filter_upwards [hJopen.mem_nhds hτ] with s hs
          exact hfg s hs
        have hcompId := hcomp.congr_of_eventuallyEq hevent.symm
        have hmul : df (g τ) * dg τ = 1 := hcompId.unique (hasDerivAt_id τ)
        nlinarith [hdfpos (g τ) (hginI τ hτ)]
      have hInvTime := PParabolic.Regularity.Internal.affine_inverse_time_interval_bundle I J hJopen hJbetween
        f g dg himage hmono hgf hfg hgC1 hginI hgder hdgcont hdgpos
      let D' : Set (PParabolic.Space n) := (fun x : PParabolic.Space n => y + ρ • x) '' Ω
      have hUrect : U = D' ×ˢ J := by
        rw [hU]
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨⟨w.1, hw.1, rfl⟩,
            himage ▸ Set.mem_image_of_mem f hw.2⟩
        · rintro ⟨hzD, hτ⟩
          obtain ⟨x, hx, hxD⟩ := hzD
          have hz2' : z.2 ∈ f '' I := himage.symm ▸ hτ
          obtain ⟨s, hs, hsf⟩ := hz2'
          exact ⟨(x,s), ⟨hx,hs⟩, by simp [hxD, hsf]⟩
      have hsourceRestrict : volume.restrict (Ω ×ˢ I) =
          (volume.restrict Ω).prod (volume.restrict I) := by
        rw [Measure.volume_eq_prod (PParabolic.Space n) ℝ]
        exact (Measure.prod_restrict Ω I).symm
      have htargetRestrict : volume.restrict U =
          (volume.restrict D').prod (volume.restrict J) := by
        rw [hUrect, Measure.volume_eq_prod (PParabolic.Space n) ℝ]
        exact (Measure.prod_restrict D' J).symm
      have hqForwardVol : Measure.QuasiMeasurePreserving
          (fun z : PParabolic.Space n × ℝ => (y + ρ • z.1, fhat z.2))
          (volume.restrict (Ω ×ˢ I)) (volume.restrict U) := by
        rw [hsourceRestrict, htargetRestrict]
        exact hprodMap
      have hqInverseProd := PParabolic.Regularity.Internal.affine_space_time_inverse_quasiMeasurePreserving_on_sets
        Ω y hρ hJopen f g dg hgC1 himage hgf hfg hgder hdgcont hdgpos D' rfl
      have hinvFun :
          (fun z : PParabolic.Space n × ℝ => (-ρ⁻¹ • y + ρ⁻¹ • z.1,
            J.piecewise g 0 z.2)) =
          (fun z => (ρ⁻¹ • (z.1-y), J.piecewise g 0 z.2)) := by
        funext z
        rcases z with ⟨x,τ⟩
        apply Prod.ext
        · simp [sub_eq_add_neg, neg_smul, add_comm]
        · rfl
      rw [hinvFun] at hqInverseProd
      have hqInverseVol : Measure.QuasiMeasurePreserving
          (fun z : PParabolic.Space n × ℝ => (ρ⁻¹ • (z.1-y), J.piecewise g 0 z.2))
          (volume.restrict U) (volume.restrict (Ω ×ˢ I)) := by
        rw [htargetRestrict, hsourceRestrict]
        exact hqInverseProd
      have hFextEq : ∀ z ∈ Ω ×ˢ I,
          (y + ρ • z.1, (I.piecewise f 0) z.2) = (y + ρ • z.1, f z.2) := by
        intro z hz
        exact Prod.ext rfl (hfeq hz.2)
      have hFInvExtEq : ∀ z ∈ U,
          (ρ⁻¹ • (z.1-y), (J.piecewise g 0) z.2) =
            (ρ⁻¹ • (z.1-y), g z.2) := by
        intro z hz
        have hzJ : z.2 ∈ J := by
          rw [hU] at hz
          obtain ⟨w, hw, hzw⟩ := hz
          rw [← hzw]
          exact himage ▸ Set.mem_image_of_mem f hw.2
        exact Prod.ext rfl (by simp [hzJ])
      have hcompactBounds : ∀ K : Set (PParabolic.Space n × ℝ), IsCompact K →
          K ⊆ Ω ×ˢ I →
          ∃ m dstar Astar : ℝ, 0 < m ∧ 0 < dstar ∧ 0 < Astar ∧
            ∀ z ∈ K,
              m ≤ df z.2 ∧ df z.2 ≤ dstar ∧ A z.2 ≤ Astar ∧
              0 < ρ ^ n * df z.2 ∧ ρ ^ n * df z.2 ≤ ρ ^ n * dstar ∧
              (ρ ^ n * df z.2)⁻¹ ≤ (ρ ^ n * m)⁻¹ ∧ ρ * A z.2 ≤ ρ * Astar := by
        intro K hK hKsub
        exact PParabolic.Regularity.Internal.affine_compact_local_jacobian_amplitude_bounds Ω hρ I df A
          hdfcont hdfpos hAcont hApos K hK hKsub
      refine ⟨hC1bundle, hFextEq, hFInvExtEq, hqForwardVol,
        hqInverseVol, hcompactBounds, hInvTime, hmain, htimeMap', hprodMap, ?_, ?_, ?_, ?_⟩
      · intro τ hτ
        simp [hτ]
      · intro τ hτ
        exact mul_pos (pow_pos hρ n) (hdfpos τ hτ)
      · intro a b hab habI
        exact PParabolic.Regularity.Internal.affine_compact_jacobian_amplitude_bounds hab n ρ hρ df A
          (hdfcont.mono habI) (fun τ hτ => hdfpos τ (habI hτ))
          (hAcont.mono habI) (fun τ hτ => hApos τ (habI hτ))
      · intro D hD hDc a b hab habI hbox
        let s : PParabolic.Space n → PParabolic.Space n := PParabolic.Equation.LocalEnergy.Scaling.affineSpace y ρ
        let D' : Set (PParabolic.Space n) := (fun x : PParabolic.Space n => y + ρ • x) '' D
        let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph y hρ
        have hD'e : D' = e '' D := rfl
        have hD'op : IsOpen D' := by
          rw [hD'e]
          exact e.isOpenMap D hD
        have hD'compact : IsCompact (closure D') := by
          rw [hD'e, ← e.image_closure]
          exact hDc.image e.continuous
        have hclosure : closure D' = s '' closure D := by
          rw [hD'e]
          exact (e.image_closure D).symm
        have hfaJ : f a ∈ J := himage ▸ Set.mem_image_of_mem f (habI (left_mem_Icc.mpr hab.le))
        have hfbJ : f b ∈ J := himage ▸ Set.mem_image_of_mem f (habI (right_mem_Icc.mpr hab.le))
        have hfab : f a < f b := hmono (habI (left_mem_Icc.mpr hab.le))
          (habI (right_mem_Icc.mpr hab.le)) hab
        have hsource : closure D' ×ˢ Icc (f a) (f b) ⊆ U := by
          rintro ⟨x', t'⟩ ⟨hx', ht'⟩
          rw [hclosure] at hx'
          obtain ⟨x, hx, rfl⟩ := hx'
          have htJ : t' ∈ J := hJbetween (f a) t' (f b) hfaJ hfbJ ht'.1 ht'.2
          have htImage : t' ∈ f '' I := himage.symm ▸ htJ
          obtain ⟨τ, hτ, hτeq⟩ := htImage
          have hτleft : a ≤ τ := by
            by_contra hn
            have hlt : τ < a := lt_of_not_ge hn
            have hbad := hmono hτ (habI (left_mem_Icc.mpr hab.le)) hlt
            rw [hτeq] at hbad
            exact (not_lt_of_ge ht'.1) hbad
          have hτright : τ ≤ b := by
            by_contra hn
            have hlt : b < τ := lt_of_not_ge hn
            have hbad := hmono (habI (right_mem_Icc.mpr hab.le)) hτ hlt
            rw [hτeq] at hbad
            exact (not_lt_of_ge ht'.2) hbad
          have hpair : (x, τ) ∈ Ω ×ˢ I := hbox ⟨hx, ⟨hτleft, hτright⟩⟩
          have hτI : τ ∈ I := habI ⟨hτleft, hτright⟩
          rw [hU]
          refine ⟨(x, τ), hpair, ?_⟩
          simp [s, PParabolic.Equation.LocalEnergy.Scaling.affineSpace, hτeq]
        have haI : a ∈ I := habI (left_mem_Icc.mpr hab.le)
        have hbI : b ∈ I := habI (right_mem_Icc.mpr hab.le)
        have hfa : fhat a = f a := hfeq haI
        have hfb : fhat b = f b := hfeq hbI
        have hsourceHat : closure D' ×ˢ Icc (fhat a) (fhat b) ⊆ U := by
          simpa [hfa, hfb] using hsource
        have hsourceEnergyHat := hu.2.2 D' hD'op hD'compact (fhat a) (fhat b)
          (by simpa [hfa, hfb] using hfab) hsourceHat
        have hsourceEnergy : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D' (f a) (f b) u G := by
          simpa [hfa, hfb] using hsourceEnergyHat
        have htargetEnergy := hmain.1.2.2 D hD hDc a b hab hbox
        have hestHat := PParabolic.Regularity.Internal.affine_window_lp_integral_estimates p y hρ hJbetween
          fhat df A hfhat hdfcont hAcont hmonoHat himageHat hderHat
          hdfpos hApos a b hab habI D hD u G hsourceEnergyHat htargetEnergy
        refine ⟨hD'op, hD'compact, hfab, hsource, hsourceEnergy,
          htargetEnergy, ?_⟩
        simpa [fhat, haI, hbI] using hestHat

end Wiener
