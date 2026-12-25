/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.FunctionSpaces.TimeDependent.BochnerFoundations.TimeReflexivity
public import PParabolic.FunctionSpaces.TimeDependent.RayCutoff
public import PParabolic.FunctionSpaces.TimeDependent.TimeInterval
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Terminal zero extension for profiles on a time ray. -/

@[expose] public section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology

noncomputable section
namespace PParabolic.FunctionSpaces.Internal.Evolution

private theorem terminal_eta_zero (b R t : ℝ) (hR : 0 < R)
    (ht : b + 2 * R ≤ t) :
    PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t = 0 := by
  unfold PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff
  have harg : 1 ≤ (t - (b + R)) / R := by
    apply (le_div_iff₀ hR).2
    nlinarith
  rw [Real.smoothTransition.one_of_one_le harg]
  ring

private theorem terminal_eta_deriv_zero (b R t : ℝ) (hR : 0 < R)
    (ht : b + 2 * R < t) :
    deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) t = 0 := by
  have he : PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R =ᶠ[𝓝 t]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact terminal_eta_zero b R s hR hs.le
  exact he.deriv_eq.trans (deriv_const t 0)

private theorem terminal_zeroExtension_memLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) (b T : ℝ) (u : Lp E q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) :
    MemLp ((Ioo b T).indicator (u : ℝ → E)) q volume := by
  rw [memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet]
  have hsub : Ioo b T ⊆ Ioi b := fun _ ht => ht.1
  have hmeasure : volume.restrict (Ioo b T) ≤ PParabolic.FunctionSpaces.Evolution.rayVolume b := by
    dsimp [PParabolic.FunctionSpaces.Evolution.rayVolume]
    exact Measure.restrict_mono_set volume hsub
  exact (Lp.memLp u).mono_measure hmeasure

private noncomputable def terminalZeroExtension
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) (b T : ℝ) (u : Lp E q (PParabolic.FunctionSpaces.Evolution.rayVolume b)) :
    Lp E q (volume : Measure ℝ) :=
  (terminal_zeroExtension_memLp q b T u).toLp
    ((Ioo b T).indicator (u : ℝ → E))

private theorem terminal_zeroExtension_ae_ray
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) (b T : ℝ) (u : Lp E q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (htail : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b, T ≤ t → u t = 0) :
    (terminalZeroExtension q b T u : ℝ → E) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b] u := by
  let hmem := terminal_zeroExtension_memLp q b T u
  have hcoe : (terminalZeroExtension q b T u : ℝ → E) =ᵐ[volume]
      (Ioo b T).indicator (u : ℝ → E) := by
    exact MemLp.coeFn_toLp hmem
  have hcoeRay : (terminalZeroExtension q b T u : ℝ → E) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.rayVolume b] (Ioo b T).indicator (u : ℝ → E) :=
    hcoe.filter_mono (ae_mono Measure.restrict_le_self)
  filter_upwards [hcoeRay, htail, ae_restrict_mem measurableSet_Ioi] with t hco ht htb
  by_cases hlt : t < T
  · have htI : t ∈ Ioo b T := ⟨htb, hlt⟩
    rw [Set.indicator_of_mem htI] at hco
    exact hco
  · have hT : T ≤ t := le_of_not_gt hlt
    have hnot : t ∉ Ioo b T := by
      intro h
      exact (not_lt_of_ge hT) h.2
    rw [Set.indicator_of_notMem hnot] at hco
    rw [ht hT]
    exact hco

private theorem terminal_zeroExtension_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ≥0∞) (b T : ℝ) (u : Lp E q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (htail : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b, T ≤ t → u t = 0) :
    ‖terminalZeroExtension q b T u‖ = ‖u‖ := by
  have hcoe : (terminalZeroExtension q b T u : ℝ → E) =ᵐ[volume]
      (Ioo b T).indicator (u : ℝ → E) :=
    MemLp.coeFn_toLp (terminal_zeroExtension_memLp q b T u)
  have hindicator : (Ioo b T).indicator (u : ℝ → E) =ᵐ[
      PParabolic.FunctionSpaces.Evolution.rayVolume b] (u : ℝ → E) := by
    filter_upwards [htail, ae_restrict_mem measurableSet_Ioi] with t ht htb
    by_cases hlt : t < T
    · have htI : t ∈ Ioo b T := ⟨htb, hlt⟩
      change (Ioo b T).indicator (u : ℝ → E) t = u t
      rw [Set.indicator_of_mem htI]
    · have hT : T ≤ t := le_of_not_gt hlt
      have hnot : t ∉ Ioo b T := by
        intro h
        exact (not_lt_of_ge hT) h.2
      rw [Set.indicator_of_notMem hnot, ht hT]
  have hmeasure : (PParabolic.FunctionSpaces.Evolution.rayVolume b).restrict (Ioo b T) =
      volume.restrict (Ioo b T) := by
    dsimp [PParabolic.FunctionSpaces.Evolution.rayVolume]
    exact Measure.restrict_restrict_of_subset (fun _ ht => ht.1)
  change (eLpNorm (terminalZeroExtension q b T u : ℝ → E) q volume).toReal =
    (eLpNorm (u : ℝ → E) q (PParabolic.FunctionSpaces.Evolution.rayVolume b)).toReal
  apply congrArg ENNReal.toReal
  calc
    eLpNorm (terminalZeroExtension q b T u : ℝ → E) q volume =
        eLpNorm ((Ioo b T).indicator (u : ℝ → E)) q volume :=
          eLpNorm_congr_ae hcoe
    _ = eLpNorm (u : ℝ → E) q (volume.restrict (Ioo b T)) :=
      eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet
    _ = eLpNorm (u : ℝ → E) q ((PParabolic.FunctionSpaces.Evolution.rayVolume b).restrict (Ioo b T)) := by
      rw [hmeasure]
    _ = eLpNorm ((Ioo b T).indicator (u : ℝ → E)) q
          (PParabolic.FunctionSpaces.Evolution.rayVolume b) :=
      (eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet).symm
    _ = eLpNorm (u : ℝ → E) q (PParabolic.FunctionSpaces.Evolution.rayVolume b) :=
      eLpNorm_congr_ae hindicator


/--
For the same ray profiles produced by the cutoff-derivative stage, this chooses
a finite top beyond the cutoff's zero region, zero-extends those profiles to
the real line, and preserves their full-ray norms and distribution identity.
The extension has an actual terminal zero neighborhood; it asserts no trace
condition at the bottom time. -/

theorem exists_terminal_zero_extension_of_rayCutoff
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (p : PParabolic.Exponent) (hp2 : 2 < p.val) (b : ℝ)
    (j : X →L[ℝ] StrongDual ℝ X) (v : ℝ → X)
    (hv : MemLp v p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b))
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (L : StrongDual ℝ (Lp X p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b)))
    (hweak : ∀ (x : X) (φ : ℝ → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
      tsupport φ ⊆ Ioi b →
      (∫ t, (j (v t)) x * deriv φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
        -L (PParabolic.FunctionSpaces.Internal.Evolution.rayScalarTestToLp p b φ x hφ hc)) :
    ∃ d : Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b),
      PParabolic.FunctionSpaces.Internal.BochnerFoundations.dualLpPairing p (PParabolic.FunctionSpaces.Evolution.rayVolume b) d = L ∧
      ‖d‖ = ‖L‖ ∧
      ∃ vR : ℝ → Lp X p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b),
      ∃ dR : ℝ → Lp (StrongDual ℝ X) p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b),
        (∀ R, 0 < R →
          (vR R : ℝ → X) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b]
            (fun t => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • v t)) ∧
        (∀ R, 0 < R →
          (dR R : ℝ → StrongDual ℝ X) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b]
            (fun t => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • d t +
              deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) t • j (v t)) ∧
          MemLp (fun t => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • v t)
            p.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ∧
          MemLp (fun t => PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • d t)
            p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ∧
          MemLp (fun t => deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) t • j (v t))
            p.dual.q (PParabolic.FunctionSpaces.Evolution.rayVolume b) ∧
          (∀ (x : X) (φ : ℝ → ℝ)
            (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (_hc : HasCompactSupport φ),
            tsupport φ ⊆ Ioi b →
            (∫ t, (j ((vR R) t)) x * deriv φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
              -(∫ t, ((dR R) t) x * φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b))) ∧
        (∀ R, 0 < R →
          ∃ T : ℝ, b + 2 * R < T ∧
            ∃ vT : Lp X p.q volume,
            ∃ dT : Lp (StrongDual ℝ X) p.dual.q volume,
              (vT : ℝ → X) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b] (vR R : ℝ → X) ∧
              (dT : ℝ → StrongDual ℝ X) =ᵐ[PParabolic.FunctionSpaces.Evolution.rayVolume b]
                (dR R : ℝ → StrongDual ℝ X) ∧
              ‖vT‖ = ‖vR R‖ ∧ ‖dT‖ = ‖dR R‖ ∧
              (∀ (x : X) (φ : ℝ → ℝ)
                (_hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (_hc : HasCompactSupport φ),
                tsupport φ ⊆ Ioi b →
                (∫ t, (j (vT t)) x * deriv φ t ∂volume) =
                  -(∫ t, (dT t) x * φ t ∂volume)) ∧
              (∀ᵐ t ∂volume, t ∉ Ioo b T → vT t = 0 ∧ dT t = 0) ∧
              (∀ᵐ t ∂(volume.restrict (Ioo (b + 2 * R) T)),
                vT t = 0 ∧ dT t = 0)) := by
  have hcut := PParabolic.FunctionSpaces.Internal.Evolution.exists_distributional_time_derivative_rayCutoff
    p hp2 b j v hv hX L hweak
  rcases hcut with ⟨d, hpair, hnorm, hidentity, hmem, hbound, hderivativeError,
    hvalueError, hdualError, vR, hvR, hvRconv, hvRenergy, dR, hdR, hdRconv,
    hdRpair⟩
  have hdistribution : ∀ R, 0 < R →
      ∀ (x : X) (φ : ℝ → ℝ)
        (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
        tsupport φ ⊆ Ioi b →
        (∫ t, (j ((vR R) t)) x * deriv φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
          -(∫ t, ((dR R) t) x * φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) := by
    intro R hR x φ hφ hc hs
    have hraw := hidentity R hR x φ hφ hc hs
    calc
      (∫ t, (j ((vR R) t)) x * deriv φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) =
          ∫ t, (j (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • v t)) x *
            deriv φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b := by
              apply integral_congr_ae
              filter_upwards [hvR R hR] with t ht
              rw [ht]
      _ = -(∫ t,
          (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t • d t +
            deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) t • j (v t)) x *
              φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) := hraw
      _ = -(∫ t, (dR R t) x * φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) := by
            congr 1
            apply integral_congr_ae
            filter_upwards [hdR R hR] with t ht
            rw [ht]
  refine ⟨d, hpair, hnorm, vR, dR, hvR, ?_, ?_⟩
  · intro R hR
    exact ⟨hdR R hR, (hmem R hR).1, (hmem R hR).2.1, (hmem R hR).2.2,
      hdistribution R hR⟩
  · intro R hR
    let T : ℝ := b + 2 * R + 1
    have htop : b + 2 * R < T := by dsimp [T]; linarith
    have hηzero (t : ℝ) (ht : b + 2 * R ≤ t) :
        PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R t = 0 :=
      terminal_eta_zero b R t hR ht
    have hη'zero (t : ℝ) (ht : b + 2 * R < t) :
        deriv (PParabolic.FunctionSpaces.Internal.Evolution.rayCutoff b R) t = 0 :=
      terminal_eta_deriv_zero b R t hR ht
    have hvzero : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b,
        b + 2 * R < t → (vR R) t = 0 := by
      filter_upwards [hvR R hR] with t ht htail
      rw [ht, hηzero t htail.le, zero_smul]
    have hdzero : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b,
        b + 2 * R < t → (dR R) t = 0 := by
      filter_upwards [hdR R hR] with t ht htail
      simp [ht, hηzero t htail.le, hη'zero t htail]
    have hvTail : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b,
        T ≤ t → (vR R) t = 0 := by
      filter_upwards [hvzero] with t ht hT
      exact ht (lt_of_lt_of_le htop hT)
    have hdTail : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b,
        T ≤ t → (dR R) t = 0 := by
      filter_upwards [hdzero] with t ht hT
      exact ht (lt_of_lt_of_le htop hT)
    let vT := terminalZeroExtension p.q b T (vR R)
    let dT := terminalZeroExtension p.dual.q b T (dR R)
    have hvTmem : MemLp ((Ioo b T).indicator (vR R : ℝ → X)) p.q volume :=
      terminal_zeroExtension_memLp p.q b T (vR R)
    have hdTmem : MemLp
        ((Ioo b T).indicator (dR R : ℝ → StrongDual ℝ X)) p.dual.q volume :=
      terminal_zeroExtension_memLp p.dual.q b T (dR R)
    have hvTae : (vT : ℝ → X) =ᵐ[volume]
        (Ioo b T).indicator (vR R : ℝ → X) := by
      exact MemLp.coeFn_toLp hvTmem
    have hdTae : (dT : ℝ → StrongDual ℝ X) =ᵐ[volume]
        (Ioo b T).indicator (dR R : ℝ → StrongDual ℝ X) := by
      exact MemLp.coeFn_toLp hdTmem
    have hvTray := terminal_zeroExtension_ae_ray p.q b T (vR R) hvTail
    have hdTray := terminal_zeroExtension_ae_ray p.dual.q b T (dR R) hdTail
    have hmeasure : (PParabolic.FunctionSpaces.Evolution.rayVolume b).restrict (Ioo b T) =
        volume.restrict (Ioo b T) := by
      dsimp [PParabolic.FunctionSpaces.Evolution.rayVolume]
      exact Measure.restrict_restrict_of_subset (fun _ ht => ht.1)
    have hdist : ∀ (x : X) (φ : ℝ → ℝ)
        (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ),
        tsupport φ ⊆ Ioi b →
        (∫ t, (j (vT t)) x * deriv φ t ∂volume) =
          -(∫ t, (dT t) x * φ t ∂volume) := by
      intro x φ hφ hc hs
      have hleft : (fun t => (j (vT t)) x * deriv φ t) =ᵐ[volume]
          (Ioi b).indicator (fun t => (j ((vR R) t)) x * deriv φ t) := by
        have hlocal : ∀ᵐ t ∂volume, t ∈ Ioi b →
            vT t = (vR R) t := by
          exact (ae_restrict_iff' measurableSet_Ioi).mp hvTray
        filter_upwards [hvTae, hlocal] with t ht htR
        by_cases htb : t ∈ Ioi b
        · simp only [Set.indicator_of_mem htb]
          rw [htR htb]
        · have hnot : t ∉ Ioo b T := by
            intro htI
            exact htb htI.1
          rw [Set.indicator_of_notMem hnot] at ht
          rw [Set.indicator_of_notMem htb, ht]
          simp
      have hright : (fun t => (dT t) x * φ t) =ᵐ[volume]
          (Ioi b).indicator (fun t => ((dR R) t) x * φ t) := by
        have hlocal : ∀ᵐ t ∂volume, t ∈ Ioi b → dT t = (dR R) t := by
          exact (ae_restrict_iff' measurableSet_Ioi).mp hdTray
        filter_upwards [hdTae, hlocal] with t ht htR
        by_cases htb : t ∈ Ioi b
        · simp only [Set.indicator_of_mem htb]
          rw [htR htb]
        · have hnot : t ∉ Ioo b T := by
            intro htI
            exact htb htI.1
          rw [Set.indicator_of_notMem hnot] at ht
          rw [Set.indicator_of_notMem htb, ht]
          simp
      calc
        (∫ t, (j (vT t)) x * deriv φ t ∂volume) =
            ∫ t, (Ioi b).indicator (fun t => (j ((vR R) t)) x * deriv φ t) t ∂volume :=
              integral_congr_ae hleft
        _ = ∫ t, (j ((vR R) t)) x * deriv φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b := by
              rw [integral_indicator measurableSet_Ioi]
        _ = -(∫ t, ((dR R) t) x * φ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b) :=
              hdistribution R hR x φ hφ hc hs
        _ = -(∫ t, (Ioi b).indicator (fun t => ((dR R) t) x * φ t) t ∂volume) := by
              rw [integral_indicator measurableSet_Ioi]
        _ = -(∫ t, (dT t) x * φ t ∂volume) := by
              rw [integral_congr_ae hright]
    have hvstrip : ∀ᵐ t ∂(volume.restrict (Ioo (b + 2 * R) T)), vT t = 0 := by
      have hzero' : ∀ᵐ t ∂PParabolic.FunctionSpaces.Evolution.rayVolume b,
          b + 2 * R < t → (vR R) t = 0 := hvzero
      have hrestricted : ∀ᵐ t ∂(volume.restrict (Ioo (b + 2 * R) T)),
          t ∈ Ioi (b + 2 * R) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact ht.1
      have hlocal : ∀ᵐ t ∂volume, t ∈ Ioi b → vT t = (vR R) t :=
        (ae_restrict_iff' measurableSet_Ioi).mp hvTray
      have hsub : volume.restrict (Ioo (b + 2 * R) T) ≤ PParabolic.FunctionSpaces.Evolution.rayVolume b := by
        dsimp [PParabolic.FunctionSpaces.Evolution.rayVolume]
        apply Measure.restrict_mono_set volume
        intro s hs
        exact lt_trans (by linarith) hs.1
      have hzeroStrip : ∀ᵐ t ∂(volume.restrict (Ioo (b + 2 * R) T)),
          (vR R) t = 0 := by
        filter_upwards [hzero'.filter_mono (ae_mono hsub), hrestricted] with t hz ht
        exact hz ht
      have hlocalStrip : ∀ᵐ t ∂(volume.restrict (Ioo (b + 2 * R) T)),
          t ∈ Ioi b → vT t = (vR R) t :=
        hlocal.filter_mono (ae_mono Measure.restrict_le_self)
      have hbh : b < b + 2 * R := by linarith
      filter_upwards [hzeroStrip, hlocalStrip, hrestricted] with t hz heq ht
      rw [heq (lt_trans hbh ht), hz]
    have hdstrip : ∀ᵐ t ∂(volume.restrict (Ioo (b + 2 * R) T)), dT t = 0 := by
      have hrestricted : ∀ᵐ t ∂(volume.restrict (Ioo (b + 2 * R) T)),
          t ∈ Ioi (b + 2 * R) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact ht.1
      have hlocal : ∀ᵐ t ∂volume, t ∈ Ioi b → dT t = (dR R) t :=
        (ae_restrict_iff' measurableSet_Ioi).mp hdTray
      have hsub : volume.restrict (Ioo (b + 2 * R) T) ≤ PParabolic.FunctionSpaces.Evolution.rayVolume b := by
        dsimp [PParabolic.FunctionSpaces.Evolution.rayVolume]
        apply Measure.restrict_mono_set volume
        intro s hs
        exact lt_trans (by linarith) hs.1
      have hzeroStrip : ∀ᵐ t ∂(volume.restrict (Ioo (b + 2 * R) T)),
          (dR R) t = 0 := by
        filter_upwards [hdzero.filter_mono (ae_mono hsub), hrestricted] with t hz ht
        exact hz ht
      have hlocalStrip : ∀ᵐ t ∂(volume.restrict (Ioo (b + 2 * R) T)),
          t ∈ Ioi b → dT t = (dR R) t :=
        hlocal.filter_mono (ae_mono Measure.restrict_le_self)
      have hbh : b < b + 2 * R := by linarith
      filter_upwards [hzeroStrip, hlocalStrip, hrestricted] with t hz heq ht
      rw [heq (lt_trans hbh ht), hz]
    refine ⟨T, htop, vT, dT, hvTray, hdTray,
      terminal_zeroExtension_norm p.q b T (vR R) hvTail,
      terminal_zeroExtension_norm p.dual.q b T (dR R) hdTail,
      hdist, ?_, ?_⟩
    · filter_upwards [hvTae, hdTae] with t hv hd ht
      have hnot : t ∉ Ioo b T := ht
      rw [Set.indicator_of_notMem hnot] at hv hd
      exact ⟨by simpa using hv, by simpa using hd⟩
    · filter_upwards [hvstrip, hdstrip] with t hv hd
      exact ⟨hv, hd⟩

end PParabolic.FunctionSpaces.Internal.Evolution
end
