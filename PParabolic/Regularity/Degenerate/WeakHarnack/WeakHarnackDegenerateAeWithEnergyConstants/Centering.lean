/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

import PParabolic.Analysis.Geometry.SpatialTranslation
public import PParabolic.Equation.Weak.OpenDomain
public import PParabolic.Equation.Weak.RawOpen
import PParabolic.Equation.Weak.CarrierAdapters
import PParabolic.Regularity.Continuity.LocalSourceBounds
import PParabolic.Regularity.Degenerate.ForcedSpatialTransport
import PParabolic.Regularity.Hot.Delayed
public import PParabolic.Equation.Scaling.Geometry
public import PParabolic.Regularity.WeakHarnack.CylinderAverages
public import PParabolic.Regularity.Degenerate.WeakHarnack.WeakHarnackDegenerateAeWithEnergyConstants.BoundedFrame
import PParabolic.Regularity.Degenerate.WeakHarnack.WeakHarnackDegenerateAeWithEnergyConstants.InnerGeometry
import PParabolic.Regularity.Degenerate.WeakHarnack.WeakHarnackDegenerateAeWithEnergyConstants.SlicePassage
public import PParabolic.Regularity.Degenerate.WeakHarnack.WeakHarnackDegenerateAeWithEnergyConstants.WeakHarnackLimit
import PParabolic.Analysis.EssentialLowerLimit
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith

/-! Centered weak Harnack estimates, spatial recentering, and the shared-energy assembly. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants

/-- (manuscript, `full:thm:weak-harnack`; `full:normalized-harnack-assembly`). Recenter a
nonnegative a.e. weak supersolution using one coherent gradient. The returned raw predicate and
weak predicate use the same translated value and gradient, and the same original value is used
for the a.e. order transfer. -/
theorem centered_cylinder_transport_data {n : ℕ} (p : PParabolic.Exponent)
    (x0 : PParabolic.Space n) (R b c : ℝ) (hR : 0 < R) (hbc : b < c)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8 * R) ×ˢ Ioo b c) u)
    (hnonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8 * R) ×ˢ Ioo b c),
      0 ≤ u z) :
    ∃ G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n,
      PParabolic.IsWeakSupersolutionWith p
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8 * R) ×ˢ Ioo b c) u G ∧
      PParabolic.IsWeakSupersolutionWith p
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * R) ×ˢ Ioo b c)
        (fun z => u (x0 + z.1, z.2)) (fun z => G (x0 + z.1, z.2)) ∧
      PParabolic.IsWeakSupersolution p
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * R) ×ˢ Ioo b c)
        (fun z => u (x0 + z.1, z.2)) ∧
      (∀ᵐ z ∂volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * R) ×ˢ Ioo b c),
        0 ≤ u (x0 + z.1, z.2)) ∧
      (∀ r : ℝ,
        (fun x : PParabolic.Space n => x0 + x) ⁻¹'
          PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r =
          PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r) ∧
      (∀ r a d : ℝ,
        (fun z : PParabolic.Space n × ℝ => (x0 + z.1, z.2)) ⁻¹'
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r ×ˢ Ioo a d) =
          PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r ×ˢ Ioo a d) ∧
      (∀ r : ℝ, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) r =
        PParabolic.euclideanBall r) ∧
      (∀ r : ℝ,
        Measure.map (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1)
          (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r)) =
          volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r)) ∧
      (∀ D : Set (PParabolic.Space n), ∀ I : Set ℝ,
        Measure.map (fun z : PParabolic.Space n × ℝ => (x0 + z.1, z.2))
          (volume.restrict
            ((fun z : PParabolic.Space n × ℝ => (x0 + z.1, z.2)) ⁻¹' (D ×ˢ I))) =
          volume.restrict (D ×ˢ I)) := by
  let U := PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8 * R) ×ˢ Ioo b c
  let U0 := PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) (8 * R) ×ˢ Ioo b c
  let T : PParabolic.Space n × ℝ → PParabolic.Space n × ℝ :=
    fun z => (x0 + z.1, z.2)
  have hU : IsOpen U := by
    exact (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall x0 (8 * R)).prod isOpen_Ioo
  have hU0 : IsOpen U0 := by
    exact (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall 0 (8 * R)).prod isOpen_Ioo
  have _h8R : 0 < 8 * R := by positivity
  have _hIoo : (Ioo b c).Nonempty := nonempty_Ioo.mpr hbc
  have hpre : T ⁻¹' U = U0 := by
    exact PParabolic.Analysis.Comparison.preimage_spatialBall_prod_Ioo_add_left x0 (8 * R) b c
  obtain ⟨G, hraw⟩ :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p U hU u).mp hu
  have hTadd : (fun z : PParabolic.Space n × ℝ => (x0, 0) + z) = T := by
    funext z
    rcases z with ⟨x, t⟩
    simp [T]
  have htranslated := PParabolic.IsWeakSupersolutionWith.Internal.translate
    (hu := hraw) (x0, 0)
  have hraw0 : PParabolic.IsWeakSupersolutionWith p U0
      (fun z => u (T z)) (fun z => G (T z)) := by
    rw [← hpre]
    simpa only [hTadd] using htranslated
  have hweak0 :=
    (PParabolic.Equation.Internal.Legacy.LocalEnergy.Weak.weakSupersolution_iff_exists_raw
      p U0 hU0 (fun z => u (T z))).mpr ⟨(fun z => G (T z)), hraw0⟩
  have hnonneg0 : ∀ᵐ z ∂volume.restrict U0, 0 ≤ u (T z) := by
    rw [← hpre]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.ae_spatial_translate_iff
      x0 U (fun z => 0 ≤ u z)).2 hnonneg
  have hballs : ∀ r a d : ℝ,
      T ⁻¹' (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 r ×ˢ Ioo a d) =
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r ×ˢ Ioo a d := by
    intro r a d
    exact PParabolic.Analysis.Comparison.preimage_spatialBall_prod_Ioo_add_left x0 r a d
  refine ⟨G, hraw, ?_, hweak0, hnonneg0, ?_, hballs, ?_, ?_, ?_⟩
  · simpa only [T] using hraw0
  · intro r
    exact PParabolic.Analysis.Comparison.preimage_spatialBall_add_left x0 r
  · intro r
    exact PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq (n := n) r
  · intro r
    exact PParabolic.Analysis.Comparison.map_volume_restrict_spatialBall_add_left x0 r
  · intro D I
    exact PParabolic.Analysis.Comparison.map_volume_restrict_prod_add_left x0 D I

/-- (manuscript, `full:normalized-harnack-assembly`). For the fixed bounded-energy frame, the
centered original weak supersolution has integrable full-ball slices and the zero-mass or
positive-mass weak Harnack conclusion for almost every time. -/
theorem weak_harnack_of_centered_estimate {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    {R b c : ℝ} (hR : 0 < R) (hbc : b < c)
    (frame : BoundedHarnackFrame n hn p hp)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * R)) b c) u)
    (hu_nonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.spaceTimeCylinder
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * R)) b c),
      0 ≤ u z) :
    ∀ᵐ t ∂volume.restrict (Ioo b c),
      IntegrableOn (fun x => u (x, t))
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R) volume ∧
      let M := PParabolic.Regularity.spatialAverage u R t
      M = 0 ∨
        (0 < M ∧
          let θ := intrinsicClock p.val frame.C1 R (c - t) M
          (M : EReal) ≤
            (intrinsicCorrection p.val frame.C1 R (c - t) : EReal) +
              (frame.C2 : EReal) *
                essInf (fun z => (u z : EReal))
                  (volume.restrict
                    (intrinsicReceiver (0 : PParabolic.Space n) t R θ))) := by
  classical
  let geometry : InnerCylinderExhaustion n R b c :=
    Classical.choice (nonempty_innerCylinderExhaustion (n := n) hR hbc)
  have hu_euclidean : PParabolic.IsWeakSupersolution p
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * R)) b c) u := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hu
  have hu_nonneg_euclidean : ∀ᵐ z ∂volume.restrict
      (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * R)) b c),
      0 ≤ u z := by
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
      using hu_nonneg
  obtain ⟨goodTimes, hgoodTimes, hgood⟩ :=
    ae_good_slices_for_penalty_comparison hn p hp hR hbc u hu hu_nonneg geometry
  have houterGood : ∀ t ∈ goodTimes,
      Integrable (fun x => u (x, t))
          (volume.restrict
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R)) ∧
        (∀ᵐ x ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R),
          0 ≤ u (x, t)) := by
    intro t ht
    rcases hgood t ht with ⟨_, _, hIntegrable, hNonneg⟩
    exact ⟨hIntegrable, hNonneg⟩
  have houter := tendsto_spatialAverage_of_radius_exhaustion geometry u goodTimes hgoodTimes houterGood
  filter_upwards [hgoodTimes] with t hgt
  rcases hgood t hgt with ⟨htInterior, hgoodSlices, hIntegrable, hNonneg⟩
  have hmassData := houter.2 t hgt
  have hMseq := hmassData.2.1
  have hMassCase := hmassData.2.2
  change IntegrableOn (fun x => u (x, t))
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R) volume ∧ _
  refine ⟨hIntegrable, ?_⟩
  dsimp only
  let M : ℝ := PParabolic.Regularity.spatialAverage u R t
  change M = 0 ∨ (0 < M ∧ _)
  rcases hMassCase with hMzero | ⟨hMpos, hMseqpos⟩
  · exact Or.inl hMzero
  · let S : ℝ := c - t
    let m : ℕ → ℝ := fun k => PParabolic.Regularity.spatialAverage u (geometry.radius k) t
    let s : ℕ → ℝ := fun k => geometry.innerUpper t k - t
    let θseq : ℕ → ℝ := fun k =>
      intrinsicClock p.val frame.C1 (geometry.radius k) (s k) (m k)
    let aseq : ℕ → ℝ := fun k =>
      intrinsicCorrection p.val frame.C1 (geometry.radius k) (s k)
    let e : ℕ → ℝ := fun _ => 0
    let θ := intrinsicClock p.val frame.C1 R S M
    let A := intrinsicCorrection p.val frame.C1 R S
    let V := intrinsicReceiver (0 : PParabolic.Space n) t R θ
    let Vseq : ℕ → Set (PParabolic.Space n × ℝ) := fun k =>
      intrinsicReceiver (0 : PParabolic.Space n) t (geometry.radius k) (θseq k)
    have hS : 0 < S := sub_pos.mpr htInterior.2
    have hC1 : 0 < frame.C1 := (frame.constants_spec).2.2.2.2.2.1
    have hC2 : 0 < frame.C2 := (frame.constants_spec).2.2.2.2.2.2
    have hsTendsto : Tendsto s atTop (𝓝 S) := by
      dsimp [s, S]
      exact (geometry.innerUpper_tendsto t htInterior).sub_const t
    have hmTendsto : Tendsto m atTop (𝓝 M) := by
      simpa only [m, M] using hMseq
    have hclock := tendsto_intrinsic_clock_and_receiver p.val frame.C1 t hp hC1
      (0 : PParabolic.Space n) hR hS hMpos geometry.radius s m
      geometry.radius_tendsto hsTendsto hmTendsto
    dsimp only at hclock
    rcases hclock with
      ⟨_, _, _, _, _, _, _, hθTendsto, hATendsto, _, hreceiverCover⟩
    have haseqTendsto : Tendsto aseq atTop (𝓝 A) := by
      simpa only [aseq, A, S, s, intrinsicCorrection] using hATendsto
    have hθseqCover : ∀ z, z ∈ V → ∀ᶠ k in atTop, z ∈ Vseq k := by
      intro z hz
      simpa only [V, Vseq, θseq, s, M, m, intrinsicClock,
        intrinsicReceiver] using hreceiverCover z hz
    have hineq : ∀ᶠ k in atTop,
        (m k : EReal) ≤ (aseq k : EReal) + (frame.C2 : EReal) *
          essInf (fun z => (u z : EReal))
            (volume.restrict (Vseq k)) := by
      filter_upwards [hMseqpos] with k hk
      have hgoodk := hgoodSlices k
      rcases hgoodk with ⟨hIntk, hNonnegk, hEqk⟩
      have hΩeq : PParabolic.spaceTimeCylinder
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) (0 : PParabolic.Space n)
            (8 * R)) b c =
          PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) (8 * R)) b c := by
        simp only [PParabolic.spaceTimeCylinder,
          PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
      have hEqk' : ∀ᵐ x ∂volume.restrict
          (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0
            (8 * geometry.radius k)),
          ∀ hz : (x, t) ∈ PParabolic.spaceTimeCylinder
              (PParabolic.euclideanBall (8 * R)) b c,
            PParabolic.essLiminf
                (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * R)) b c)
                u ⟨(x, t), hz⟩ = (u (x, t) : EReal) := by
        filter_upwards [hEqk] with x hx
        intro hz
        have hz' : (x, t) ∈ PParabolic.spaceTimeCylinder
            (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * R)) b c := by
          simpa only [hΩeq] using hz
        have hEss : PParabolic.essLiminf
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * R)) b c)
            u ⟨(x, t), hz⟩ =
            PParabolic.essLiminf
              (PParabolic.spaceTimeCylinder
                (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * R)) b c)
              u ⟨(x, t), hz'⟩ := by
          simp only [PParabolic.essLiminf, Subtype.coe_mk, hΩeq]
        exact hEss.trans (hx hz')
      have hgoodk' :
          Integrable (fun x => u (x, t))
              (volume.restrict
                (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0
                  (8 * geometry.radius k))) ∧
            (∀ᵐ x ∂volume.restrict
              (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0
                (8 * geometry.radius k)), 0 ≤ u (x, t)) ∧
            (∀ᵐ x ∂volume.restrict
              (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0
                (8 * geometry.radius k)),
              ∀ hz : (x, t) ∈ PParabolic.spaceTimeCylinder
                  (PParabolic.euclideanBall (n := n) (8 * R)) b c,
                PParabolic.essLiminf
                    (PParabolic.spaceTimeCylinder
                      (PParabolic.euclideanBall (n := n) (8 * R)) b c)
                    u ⟨(x, t), hz⟩ = (u (x, t) : EReal)) := by
        exact ⟨hIntk, hNonnegk, hEqk'⟩
      have hinner := weak_harnack_on_inner_cylinders hn p hp hR hbc geometry k t htInterior frame
        u hu_euclidean hu_nonneg_euclidean hgoodk' hk
      simpa only [m, aseq, θseq, s, Vseq, intrinsicClock,
        intrinsicCorrection] using hinner
    have hVseqOpen : ∀ k, IsOpen (Vseq k) := by
      intro k
      change IsOpen
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0
            (4 * geometry.radius k) ×ˢ
          Ioo (t + θseq k / 2) (t + θseq k))
      exact (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall 0 _).prod
        isOpen_Ioo
    have hVOpen : IsOpen V := by
      change IsOpen
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (4 * R) ×ˢ
          Ioo (t + θ / 2) (t + θ))
      exact (PParabolic.Regularity.Internal.LocalEnergy.Hot.isOpen_spatialBall 0 _).prod
        isOpen_Ioo
    have hupper : ∀ᶠ k in atTop,
        ∀ᵐ z ∂volume.restrict (Vseq k), u z ≤ u z + e k := by
      filter_upwards with k
      filter_upwards with z
      simp [e]
    have hEzero : ∀ k, 0 ≤ e k := by
      intro k
      exact le_rfl
    have hEtendsto : Tendsto e atTop (𝓝 0) := by
      simpa only [e] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    have hlimit := PParabolic.Analysis.le_add_mul_essInf_of_eventually_le volume V Vseq
      (fun k => (hVseqOpen k).measurableSet) hθseqCover u (fun _ => u)
      m aseq e M A frame.C2 hC2 hmTendsto haseqTendsto hEzero hEtendsto
      hineq hupper hVOpen.measurableSet
    have hlimit' :
        (M : EReal) ≤
          (intrinsicCorrection p.val frame.C1 R (c - t) : EReal) +
            (frame.C2 : EReal) *
              essInf (fun z => (u z : EReal))
                (volume.restrict
                  (intrinsicReceiver (0 : PParabolic.Space n) t R
                    (intrinsicClock p.val frame.C1 R (c - t) M))) := by
      simpa only [M, A, S, V, θ, intrinsicCorrection,
        intrinsicClock] using hlimit
    exact Or.inr ⟨hMpos, by simpa only [M, S] using hlimit'⟩

/-- (manuscript, `full:thm:weak-harnack`; `full:normalized-harnack-assembly`). Transport the
centered weak estimate to the original center, preserving the fixed bounded frame and leaving
time unchanged. -/
theorem weak_harnack_of_inner_cylinder_exhaustion {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : 2 < p.val)
    {R b c : ℝ} (hR : 0 < R) (hbc : b < c)
    (frame : BoundedHarnackFrame n hn p hp) (x0 : PParabolic.Space n)
    (u : PParabolic.Space n × ℝ → ℝ)
    (hu : PParabolic.IsWeakSupersolution p
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8 * R) ×ˢ Ioo b c) u)
    (hu_nonneg : ∀ᵐ z ∂volume.restrict
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 (8 * R) ×ˢ Ioo b c),
      0 ≤ u z) :
    ∀ᵐ t ∂volume.restrict (Ioo b c),
      IntegrableOn (fun x => u (x, t))
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R) volume ∧
      let M := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ *
        ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R, u (x, t)
      M = 0 ∨
        (0 < M ∧
          let θ := intrinsicClock p.val frame.C1 R (c - t) M
          (M : EReal) ≤
            (intrinsicCorrection p.val frame.C1 R (c - t) : EReal) +
              (frame.C2 : EReal) *
                essInf (fun z => (u z : EReal))
                  (volume.restrict
                    (intrinsicReceiver x0 t R θ))) := by
  classical
  let v : PParabolic.Space n × ℝ → ℝ := fun z => u (x0 + z.1, z.2)
  obtain ⟨_, _, _, hu0, hu0_nonneg, _, hpreCyl, _, hmaps⟩ :=
    centered_cylinder_transport_data p x0 R b c hR hbc u hu hu_nonneg
  have hmapBall := hmaps.1
  have hemb : MeasurableEmbedding (fun x : PParabolic.Space n => x0 + x) :=
    (Homeomorph.addLeft x0).measurableEmbedding
  have hfun : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 1 =
      (fun x : PParabolic.Space n => x0 + x) := by
    funext x
    simp [PParabolic.Equation.LocalEnergy.Scaling.affineSpace]
  have hcenter := weak_harnack_of_centered_estimate hn p hp hR hbc frame v hu0 hu0_nonneg
  have hmap : Measure.map (fun x : PParabolic.Space n => x0 + x)
      (volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) R)) =
      volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R) := by
    rw [← hfun]
    exact hmapBall R
  have hpres : MeasurePreserving (fun x : PParabolic.Space n => x0 + x)
      (volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (0 : PParabolic.Space n) R))
      (volume.restrict (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)) :=
    ⟨hemb.measurable, hmap⟩
  have hballPre : (fun x : PParabolic.Space n => x0 + x) ⁻¹'
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R =
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R :=
    PParabolic.Analysis.Comparison.preimage_spatialBall_add_left x0 R
  filter_upwards [hcenter] with t ht
  rcases ht with ⟨hcenterInt, hcenterCase⟩
  have hcenterInt' : IntegrableOn (fun x : PParabolic.Space n => u (x0 + x, t))
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R) volume := by
    change IntegrableOn (fun x : PParabolic.Space n => v (x, t))
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R) volume at hcenterInt
    simpa only [v] using hcenterInt
  have hcenterInt'' : IntegrableOn (fun x : PParabolic.Space n => u (x0 + x, t))
      univ (volume.restrict
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R)) := by
    simpa only [IntegrableOn, Measure.restrict_univ] using hcenterInt'
  have hphysicalInt' :=
    (hpres.integrableOn_comp_preimage hemb
      (f := fun x : PParabolic.Space n => u (x, t)) (s := (univ : Set (PParabolic.Space n)))).mp
      hcenterInt''
  have hphysicalInt : IntegrableOn (fun x : PParabolic.Space n => u (x, t))
      (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R) volume := by
    simpa only [IntegrableOn, Measure.restrict_univ] using hphysicalInt'
  let M : ℝ := (volume (PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R)).toReal⁻¹ *
    ∫ x in PParabolic.Regularity.LocalEnergy.Hot.spatialBall x0 R, u (x, t)
  let M0 : ℝ := PParabolic.Regularity.spatialAverage v R t
  have hM : M = M0 := by
    dsimp [M, M0, PParabolic.Regularity.spatialAverage, v]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Weak.spatial_average_translate
      x0 R (fun x => u (x, t))).symm
  have hInfEq (θ : ℝ) :
      essInf (fun z => (v z : EReal))
          (volume.restrict (intrinsicReceiver (0 : PParabolic.Space n) t R θ)) =
        essInf (fun z => (u z : EReal))
          (volume.restrict (intrinsicReceiver x0 t R θ)) := by
    let V0 := intrinsicReceiver (0 : PParabolic.Space n) t R θ
    let Vx := intrinsicReceiver x0 t R θ
    let I0 := essInf (fun z => (v z : EReal)) (volume.restrict V0)
    let Ix := essInf (fun z => (u z : EReal)) (volume.restrict Vx)
    have hpre : (fun z : PParabolic.Space n × ℝ => (x0 + z.1, z.2)) ⁻¹' Vx = V0 := by
      simpa only [V0, Vx, intrinsicReceiver] using
        hpreCyl (4 * R) (t + θ / 2) (t + θ)
    have hlowCenter : ∀ᵐ z ∂volume.restrict V0,
        I0 ≤ (u (x0 + z.1, z.2) : EReal) := by
      change ∀ᵐ z ∂volume.restrict V0,
        essInf (fun z => (v z : EReal)) (volume.restrict V0) ≤ (v z : EReal)
      exact ae_essInf_le
    have hlowPhysicalPre : ∀ᵐ z ∂volume.restrict
        ((fun z : PParabolic.Space n × ℝ => (x0 + z.1, z.2)) ⁻¹' Vx),
        I0 ≤ (u (x0 + z.1, z.2) : EReal) := by
      rw [hpre]
      exact hlowCenter
    have hlowPhysical : ∀ᵐ z ∂volume.restrict Vx, I0 ≤ (u z : EReal) :=
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.ae_spatial_translate_iff
        x0 Vx (fun z => I0 ≤ (u z : EReal))).1 hlowPhysicalPre
    have hI0Ix : I0 ≤ Ix := le_essInf_of_ae_le I0 hlowPhysical
    have hlowPhysical' : ∀ᵐ z ∂volume.restrict Vx, Ix ≤ (u z : EReal) := by
      change ∀ᵐ z ∂volume.restrict Vx,
        essInf (fun z => (u z : EReal)) (volume.restrict Vx) ≤ (u z : EReal)
      exact ae_essInf_le
    have hlowCenterPre : ∀ᵐ z ∂volume.restrict
        ((fun z : PParabolic.Space n × ℝ => (x0 + z.1, z.2)) ⁻¹' Vx),
        Ix ≤ (u (x0 + z.1, z.2) : EReal) :=
      (PParabolic.Regularity.Internal.LocalEnergy.Weak.ae_spatial_translate_iff
        x0 Vx (fun z => Ix ≤ (u z : EReal))).2 hlowPhysical'
    have hlowCenter' : ∀ᵐ z ∂volume.restrict V0, Ix ≤ (v z : EReal) := by
      rw [hpre] at hlowCenterPre
      simpa only [v] using hlowCenterPre
    have hIxI0 : Ix ≤ I0 := le_essInf_of_ae_le Ix hlowCenter'
    exact le_antisymm hI0Ix hIxI0
  have hcase : M0 = 0 ∨
      (0 < M0 ∧
        let θ := intrinsicClock p.val frame.C1 R (c - t) M0
        (M0 : EReal) ≤
          (intrinsicCorrection p.val frame.C1 R (c - t) : EReal) +
            (frame.C2 : EReal) *
              essInf (fun z => (v z : EReal))
                (volume.restrict (intrinsicReceiver (0 : PParabolic.Space n) t R θ))) := by
    simpa only [M0] using hcenterCase
  refine ⟨hphysicalInt, ?_⟩
  change M = 0 ∨
    (0 < M ∧
      let θ := intrinsicClock p.val frame.C1 R (c - t) M
      (M : EReal) ≤
        (intrinsicCorrection p.val frame.C1 R (c - t) : EReal) +
          (frame.C2 : EReal) *
            essInf (fun z => (u z : EReal))
              (volume.restrict (intrinsicReceiver x0 t R θ)))
  rcases hcase with hzero | ⟨hpos, hest⟩
  · exact Or.inl (hM.symm ▸ hzero)
  · refine Or.inr ⟨?_, ?_⟩
    · rw [hM]
      exact hpos
    · dsimp only
      simpa only [← hM, hInfEq] using hest

/-- (manuscript, `full:thm:weak-harnack`; `full:normalized-harnack-assembly`). Choose the constants
from one bounded frame, use that frame for both bounded clauses, and use its same constants in
the transported weak a.e. estimate. -/
theorem weak_harnack_with_shared_energy_constants
    (n : ℕ) (hn : 2 ≤ n) (p : PParabolic.Exponent) (hp : 2 < p.val) :
    let B := @PParabolic.Regularity.LocalEnergy.Hot.spatialBall n
    let Q := fun x (R b T : ℝ) => B x (8 * R) ×ˢ Ioo b (b + T)
    let estimate := fun (C1 C2 : ℝ) (x : PParabolic.Space n) (R b T t : ℝ)
        (u : PParabolic.Space n × ℝ → ℝ) (f : PParabolic.Space n → ℝ) =>
      let S := b + T - t
      let M := (volume (B x R)).toReal⁻¹ * ∫ y in B x R, f y
      M = 0 ∨ (0 < M ∧
        let θ := min S (C1 * R ^ p.val * M ^ (2 - p.val))
        (M : EReal) ≤ (((C1 * R ^ p.val / S) ^ (1 / (p.val - 2)) : ℝ) : EReal) +
          (C2 : EReal) * essInf (fun z => (u z : EReal))
            (volume.restrict (B x (4 * R) ×ˢ Ioo (t + θ / 2) (t + θ))))
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      (∀ (x : PParabolic.Space n) (R b T : ℝ), 0 < R → 0 < T →
        ∀ (u : PParabolic.Space n × ℝ → ℝ)
          (G : PParabolic.Space n × ℝ → PParabolic.HilbertVec n),
        PParabolic.IsWeakSupersolutionWith p (Q x R b T) u G →
        (∀ᵐ z ∂volume.restrict (Q x R b T), 0 ≤ u z) →
        MemLp u ∞ (volume.restrict (Q x R b T)) →
        PParabolic.Regularity.Internal.Legacy.LocalEnergy.Degenerate.HasLocalSourceEnergyPaths hn p
          (PParabolic.Analysis.Internal.Legacy.embedding_threshold_of_two_lt hn hp)
          (B x (8 * R)) b (b + T) u G →
        (∀ r : ℝ, 0 < r → r < 8 * R → ∀ t ∈ Ioo b (b + T),
          MemLp (fun y => u (y, t)) 2 (volume.restrict (B x r)) ∧
          Tendsto (fun a : ℝ => eLpNorm (fun y => u (y, a) - u (y, t)) 2
            (volume.restrict (B x r))) (𝓝[Ioo b (b + T)] t) (𝓝 0)) →
        (∀ t ∈ Ioo b (b + T), estimate C1 C2 x R b T t u (fun y => u (y, t))) ∧
        (∀ f : PParabolic.Space n → ℝ,
          (∀ r : ℝ, 0 < r → r < 8 * R →
            MemLp f 2 (volume.restrict (B x r)) ∧
            Tendsto (fun a : ℝ => eLpNorm (fun y => u (y, a) - f y) 2
              (volume.restrict (B x r)))
              (PParabolic.Equation.LocalEnergy.Weak.initialTraceFilter b (b + T)) (𝓝 0)) →
          estimate C1 C2 x R b T b u f)) ∧
      (∀ (x : PParabolic.Space n) (R b T : ℝ), 0 < R → 0 < T →
        ∀ u : PParabolic.Space n × ℝ → ℝ,
        PParabolic.IsWeakSupersolution p (Q x R b T) u →
        (∀ᵐ z ∂volume.restrict (Q x R b T), 0 ≤ u z) →
        ∀ᵐ t ∂volume.restrict (Ioo b (b + T)),
          IntegrableOn (fun y => u (y, t)) (B x R) ∧
          estimate C1 C2 x R b T t u (fun y => u (y, t))) := by
  classical
  let frame : BoundedHarnackFrame n hn p hp := boundedHarnackFrame n hn p hp
  have hC1 : 0 < frame.C1 := frame.constants_spec.2.2.2.2.2.1
  have hC2 : 0 < frame.C2 := frame.constants_spec.2.2.2.2.2.2
  refine ⟨frame.C1, frame.C2, hC1, hC2, ?_, ?_⟩
  · intro x R b T hR hT u G hWeak hNonneg hBounded hPaths hSections
    constructor
    · simpa only [boundedHarnackCylinder,
        boundedHarnackBall,
        bounded_harnack_estimate] using
        frame.interior x R b T hR hT u G hWeak hNonneg hBounded hPaths hSections
    · intro f hTrace
      simpa only [boundedHarnackCylinder,
        boundedHarnackBall,
        bounded_harnack_estimate] using
        frame.initial x R b T hR hT u G hWeak hNonneg hBounded hPaths hSections f hTrace
  · intro x R b T hR hT u hWeak hNonneg
    have hbc : b < b + T := by linarith
    simpa only [intrinsicClock,
        intrinsicCorrection,
        intrinsicReceiver] using
      (weak_harnack_of_inner_cylinder_exhaustion hn p hp hR hbc frame x u hWeak hNonneg)

end PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants
end
