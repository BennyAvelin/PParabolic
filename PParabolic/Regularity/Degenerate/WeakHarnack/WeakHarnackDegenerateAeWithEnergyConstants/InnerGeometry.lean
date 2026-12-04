/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Analysis.EssentialLowerLimit
public import PParabolic.Equation.Weak.CarrierAdapters
public import PParabolic.Regularity.Hot.Delayed
import PParabolic.Regularity.Entropy.Estimate.LocalGeometry
public import PParabolic.Regularity.WeakHarnack.CylinderAverages
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IsLUB

/-! Inner-cylinder exhaustion and convergence of its selected slice averages. -/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants

/-- (manuscript, `full:normalized-harnack-assembly`). The fixed centered radii, time-slab cover, and
inner cylinders, together with their compact containment data.
-/
structure InnerCylinderExhaustion (n : ℕ) (R b c : ℝ) where
  /-- (manuscript, `full:normalized-harnack-assembly`): the one shared radius sequence. -/
  radius : ℕ → ℝ
  /-- (manuscript, `full:normalized-harnack-assembly`): strict radii bounds. -/
  radius_bounds : ∀ k, R / 2 < radius k ∧ radius k < R
  /-- (manuscript, `full:normalized-harnack-assembly`): strict increase of the shared radii. -/
  radius_strictMono : StrictMono radius
  /-- (manuscript, `full:normalized-harnack-assembly`): convergence to the outer radius. -/
  radius_tendsto : Tendsto radius atTop (𝓝 R)
  /-- (manuscript, `full:normalized-harnack-assembly`): exhaustion of the spatial ball. -/
  radius_exhaustion :
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) (0 : PParabolic.Space n) R =
      ⋃ k, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0 (radius k)
  /-- (manuscript, `full:normalized-harnack-assembly`): the outer ball lies in every enlarged ball. -/
  outer_ball_subset_enlarged : ∀ k,
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) (0 : PParabolic.Space n) R ⊆
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0 (8 * radius k)
  /-- (manuscript, `full:normalized-harnack-assembly`): lower endpoints of the fixed time slabs. -/
  slabLower : ℕ → ℝ
  /-- (manuscript, `full:normalized-harnack-assembly`): upper endpoints of the fixed time slabs. -/
  slabUpper : ℕ → ℝ
  /-- (manuscript, `full:normalized-harnack-assembly`): closed time intervals lie strictly inside
`(b,c)`. -/
  slab_bounds : ∀ m, b < slabLower m ∧ slabLower m < slabUpper m ∧ slabUpper m < c
  /-- (manuscript, `full:normalized-harnack-assembly`): the open time slabs cover `(b,c)`. -/
  slab_cover : (⋃ m, Ioo (slabLower m) (slabUpper m)) = Ioo b c
  /-- (manuscript, `full:normalized-harnack-assembly`): compact containment on every covering slab. -/
  slab_compact : ∀ k m,
    IsCompact (closure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0 (8 * radius k) ×ˢ
      Ioo (slabLower m) (slabUpper m))) ∧
    closure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0 (8 * radius k) ×ˢ
      Ioo (slabLower m) (slabUpper m)) ⊆
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0 (8 * R) ×ˢ Ioo b c
  /-- (manuscript, `full:normalized-harnack-assembly`): the fixed earlier endpoint for each time. -/
  innerLower : ℝ → ℝ
  /-- (manuscript, `full:normalized-harnack-assembly`): the increasing upper endpoints for each time. -/
  innerUpper : ℝ → ℕ → ℝ
  /-- (manuscript, `full:normalized-harnack-assembly`): the fixed lower endpoint is between `b` and
`t`. -/
  innerLower_bounds : ∀ t ∈ Ioo b c, b < innerLower t ∧ innerLower t < t
  /-- (manuscript, `full:normalized-harnack-assembly`): each upper endpoint lies between `t` and `c`. -/
  innerUpper_bounds : ∀ t ∈ Ioo b c, ∀ k, t < innerUpper t k ∧ innerUpper t k < c
  /-- (manuscript, `full:normalized-harnack-assembly`): upper endpoints increase strictly in `k`. -/
  innerUpper_strictMono : ∀ t ∈ Ioo b c, StrictMono (innerUpper t)
  /-- (manuscript, `full:normalized-harnack-assembly`): upper endpoints converge to `c`. -/
  innerUpper_tendsto : ∀ t ∈ Ioo b c, Tendsto (innerUpper t) atTop (𝓝 c)
  /-- (manuscript, `full:normalized-harnack-assembly`): compact containment of each chosen inner
cylinder. -/
  inner_compact : ∀ t ∈ Ioo b c, ∀ k,
    IsCompact (closure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0 (8 * radius k) ×ˢ
      Ioo (innerLower t) (innerUpper t k))) ∧
    closure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0 (8 * radius k) ×ˢ
      Ioo (innerLower t) (innerUpper t k)) ⊆
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0 (8 * R) ×ˢ Ioo b c

private theorem slab_bounds {b c : ℝ} (hbc : b < c) (m : ℕ) :
    b < b + (c - b) / ((m : ℝ) + 3) ∧
      b + (c - b) / ((m : ℝ) + 3) < c - (c - b) / ((m : ℝ) + 3) ∧
      c - (c - b) / ((m : ℝ) + 3) < c := by
  have hL : 0 < c - b := sub_pos.mpr hbc
  have hden : 0 < (m : ℝ) + 3 := by positivity
  have hden3 : (3 : ℝ) ≤ (m : ℝ) + 3 := by
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    linarith
  let δ : ℝ := (c - b) / ((m : ℝ) + 3)
  have hδ : 0 < δ := div_pos hL hden
  have hδle : δ ≤ (c - b) / 3 := by
    dsimp [δ]
    gcongr
  have h2δ : 2 * δ < c - b := by nlinarith [hδle, hL]
  constructor
  · exact by linarith [hδ]
  constructor
  · exact by linarith [h2δ]
  · exact by linarith [hδ]

private theorem slab_cover {b c : ℝ} (hbc : b < c) :
    (⋃ m : ℕ, Ioo (b + (c - b) / ((m : ℝ) + 3))
      (c - (c - b) / ((m : ℝ) + 3))) = Ioo b c := by
  ext t
  constructor
  · intro ht
    rcases mem_iUnion.mp ht with ⟨m, hm⟩
    have hb := slab_bounds hbc m
    exact ⟨lt_trans hb.1 hm.1, lt_trans hm.2 hb.2.2⟩
  · intro ht
    have hε : 0 < min (t - b) (c - t) :=
      lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
    obtain ⟨m, hm⟩ := exists_nat_gt ((c - b) / min (t - b) (c - t))
    have hm' : c - b < min (t - b) (c - t) * (m : ℝ) :=
      by simpa only [mul_comm] using (div_lt_iff₀ hε).mp hm
    have hsmall : c - b < min (t - b) (c - t) * ((m : ℝ) + 3) := by
      nlinarith [mul_pos hε (show (0 : ℝ) < 3 by norm_num)]
    have hδ : (c - b) / ((m : ℝ) + 3) < min (t - b) (c - t) :=
      (div_lt_iff₀ (by positivity)).2 hsmall
    have hδleft : (c - b) / ((m : ℝ) + 3) < t - b :=
      hδ.trans_le (min_le_left _ _)
    have hδright : (c - b) / ((m : ℝ) + 3) < c - t :=
      hδ.trans_le (min_le_right _ _)
    refine mem_iUnion.mpr ⟨m, ?_⟩
    constructor
    · change b + (c - b) / ((m : ℝ) + 3) < t
      linarith
    · change t < c - (c - b) / ((m : ℝ) + 3)
      linarith

private theorem compact_cylinder {n : ℕ} {r R a d b c : ℝ}
    (hr : r < R) (hba : b < a) (had : a < d) (hdc : d < c) :
    IsCompact (closure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall
      (0 : PParabolic.Space n) r ×ˢ Ioo a d)) ∧
    closure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall
      (0 : PParabolic.Space n) r ×ˢ Ioo a d) ⊆
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0 R ×ˢ Ioo b c := by
  have hcompact : IsCompact (closure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall
      (0 : PParabolic.Space n) r ×ˢ Ioo a d)) := by
    rw [closure_prod_eq, PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq,
      closure_Ioo had.ne]
    exact (PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall n r).prod isCompact_Icc
  have hsubset : closure (PParabolic.Regularity.LocalEnergy.Hot.spatialBall
      (0 : PParabolic.Space n) r ×ˢ Ioo a d) ⊆
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 R ×ˢ Ioo b c := by
    rw [closure_prod_eq, PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq,
      closure_Ioo had.ne]
    intro z hz
    rcases hz with ⟨hzx, hzt⟩
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · rw [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq]
      exact PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.closure_euclideanBall_subset hr hzx
    · exact lt_of_lt_of_le hba hzt.1
    · exact lt_of_le_of_lt hzt.2 hdc
  exact ⟨hcompact, hsubset⟩

/-- (manuscript, `full:normalized-harnack-assembly`). Choose the shared spatial exhaustion,
countable compact time-slab cover, and time-dependent inner cylinders, and prove all required
compact containments.
-/
theorem nonempty_innerCylinderExhaustion {n : ℕ} {R b c : ℝ} (hR : 0 < R) (hbc : b < c) :
    Nonempty (InnerCylinderExhaustion n R b c) := by
  classical
  refine ⟨?_⟩
  let hRseq := exists_seq_strictMono_tendsto' (show R / 2 < R by linarith)
  let ρ : ℕ → ℝ := Classical.choose hRseq
  have hρ : StrictMono ρ ∧ (∀ k, ρ k ∈ Ioo (R / 2) R) ∧ Tendsto ρ atTop (𝓝 R) :=
    Classical.choose_spec hRseq
  let slabLower : ℕ → ℝ := fun m => b + (c - b) / ((m : ℝ) + 3)
  let slabUpper : ℕ → ℝ := fun m => c - (c - b) / ((m : ℝ) + 3)
  let innerLower : ℝ → ℝ := fun t => (b + t) / 2
  let innerUpper : ℝ → ℕ → ℝ := fun t k =>
    if ht : t < c then Classical.choose (exists_seq_strictMono_tendsto' ht) k else 0
  have hinnerUpper (t : ℝ) (ht : t < c) :
      StrictMono (innerUpper t) ∧ (∀ k, innerUpper t k ∈ Ioo t c) ∧
        Tendsto (innerUpper t) atTop (𝓝 c) := by
    simpa only [innerUpper, dif_pos ht] using
      (Classical.choose_spec (exists_seq_strictMono_tendsto' ht))
  refine ⟨ρ, ?_, hρ.1, hρ.2.2, ?_, ?_, slabLower, slabUpper, ?_, ?_, ?_,
    innerLower, innerUpper, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact hρ.2.1 k
  · ext x
    simp only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq,
      PParabolic.euclideanBall, mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hx
      have hlim := hρ.2.2.eventually (Ioi_mem_nhds hx)
      obtain ⟨k, hk⟩ := hlim.exists
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      exact lt_trans hk (hρ.2.1 k).2
  · intro k x hx
    have hx' : PParabolic.spatialLength x < R := by
      simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq,
        PParabolic.euclideanBall, PParabolic.Regularity.LocalEnergy.Hot.spatialBall,
        Set.mem_ofPred_eq, sub_zero] using hx
    have hρk : R / 2 < ρ k := (hρ.2.1 k).1
    have hlarge : R < 8 * ρ k := by nlinarith [hR, hρk]
    have hout : PParabolic.spatialLength x < 8 * ρ k := lt_trans hx' hlarge
    simpa only [PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq,
      PParabolic.euclideanBall, PParabolic.Regularity.LocalEnergy.Hot.spatialBall,
      Set.mem_ofPred_eq, sub_zero] using hout
  · intro m
    exact slab_bounds hbc m
  · exact slab_cover hbc
  · intro k m
    apply compact_cylinder (n := n) (r := 8 * ρ k) (R := 8 * R)
    · nlinarith [(hρ.2.1 k).2]
    · exact (slab_bounds hbc m).1
    · exact (slab_bounds hbc m).2.1
    · exact (slab_bounds hbc m).2.2
  · intro t ht
    dsimp [innerLower]
    constructor <;> linarith [ht.1]
  · intro t ht k
    have hs := (hinnerUpper t ht.2).2.1 k
    simpa only [mem_Ioo] using hs
  · intro t ht
    exact (hinnerUpper t ht.2).1
  · intro t ht
    exact (hinnerUpper t ht.2).2.2
  · intro t ht k
    have hlower : b < innerLower t ∧ innerLower t < t := by
      dsimp [innerLower]
      constructor <;> linarith [ht.1]
    have hupper := (hinnerUpper t ht.2).2.1 k
    apply compact_cylinder (n := n) (r := 8 * ρ k) (R := 8 * R)
    · nlinarith [(hρ.2.1 k).2]
    · exact hlower.1
    · exact lt_trans hlower.2 hupper.1
    · exact hupper.2

/-- (manuscript, `full:normalized-harnack-assembly`). The shared inner-cylinder geometry places each
selected inner cylinder inside the original cylinder. -/
theorem inner_cylinder_subset_source {n : ℕ} {R b c : ℝ}
    (geometry : InnerCylinderExhaustion n R b c) (t : ℝ) (ht : t ∈ Ioo b c)
    (k : ℕ) :
    PParabolic.spaceTimeCylinder
        (PParabolic.euclideanBall (n := n) (8 * geometry.radius k))
        (geometry.innerLower t) (geometry.innerUpper t k) ⊆
      PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (n := n) (8 * R)) b c := by
  intro z hz
  have hzInner : z ∈
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0
          (8 * geometry.radius k) ×ˢ
        Ioo (geometry.innerLower t) (geometry.innerUpper t k) := by
    simpa only [PParabolic.spaceTimeCylinder,
      PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hz
  have hzOuter :=
    (geometry.inner_compact t ht k).2 (subset_closure hzInner)
  simpa only [PParabolic.spaceTimeCylinder,
    PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq] using hzOuter

/-- (manuscript, `full:normalized-harnack-assembly`). For one fixed good time and one radius in the
shared exhaustion, the physical normalized averages of the selected continuous slices converge
to the normalized average of the original slice. The same result gives nonnegativity and
eventual positivity when the limiting mass is positive. -/
theorem tendsto_inner_slice_averages {n : ℕ} {R b c : ℝ}
    (geometry : InnerCylinderExhaustion n R b c) (k : ℕ) (t : ℝ)
    (ht : t ∈ Ioo b c) (u : PParabolic.Space n × ℝ → ℝ)
    (w : ℕ → PParabolic.Space n × ℝ → ℝ)
    (hgood : Integrable (fun x => u (x, t))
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
            (PParabolic.euclideanBall (8 * R)) b c,
          PParabolic.essLiminf
              (PParabolic.spaceTimeCylinder
                (PParabolic.euclideanBall (8 * R)) b c)
              u ⟨(x, t), hz⟩ = (u (x, t) : EReal)))
    (hcont : ∀ j, ContinuousOn (w j)
      (closure (PParabolic.euclideanBall (8 * geometry.radius k)) ×ˢ
        Icc (geometry.innerLower t) (geometry.innerUpper t k)))
    (hwnonneg : ∀ j z,
      z ∈ closure (PParabolic.euclideanBall (8 * geometry.radius k)) ×ˢ
        Icc (geometry.innerLower t) (geometry.innerUpper t k) →
      0 ≤ w j z)
    (hpointwise : ∀ j z
      (hz : z ∈ PParabolic.spaceTimeCylinder
        (PParabolic.euclideanBall (8 * geometry.radius k))
        (geometry.innerLower t) (geometry.innerUpper t k)),
      ((w j z : ℝ) : EReal) ≤
          PParabolic.essLiminf
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * R)) b c)
            u ⟨z, inner_cylinder_subset_source geometry t ht k hz⟩ +
              ((1 / ((j : ℝ) + 1) : ℝ) : EReal) ∧
        Tendsto (fun j => (w j z : EReal)) atTop
          (𝓝 (PParabolic.essLiminf
            (PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * R)) b c)
            u ⟨z, inner_cylinder_subset_source geometry t ht k hz⟩))) :
    0 ≤ PParabolic.Regularity.spatialAverage u (geometry.radius k) t ∧
      (∀ j, 0 ≤ PParabolic.Regularity.spatialAverage (w j) (geometry.radius k) t) ∧
      Tendsto (fun j => PParabolic.Regularity.spatialAverage (w j) (geometry.radius k) t)
        atTop (𝓝 (PParabolic.Regularity.spatialAverage u (geometry.radius k) t)) ∧
      (0 < PParabolic.Regularity.spatialAverage u (geometry.radius k) t →
        ∀ᶠ j in atTop, 0 < PParabolic.Regularity.spatialAverage (w j) (geometry.radius k) t) := by
  classical
  let r : ℝ := geometry.radius k
  let B : Set (PParabolic.Space n) :=
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 r
  let D : Set (PParabolic.Space n) :=
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall 0 (8 * r)
  let K : Set (PParabolic.Space n) := PParabolic.euclideanBall r
  let Kbig : Set (PParabolic.Space n) := PParabolic.euclideanBall (8 * r)
  let C : Set (PParabolic.Space n × ℝ) :=
    closure Kbig ×ˢ Icc (geometry.innerLower t) (geometry.innerUpper t k)
  let Q : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder Kbig (geometry.innerLower t) (geometry.innerUpper t k)
  let Ω : Set (PParabolic.Space n × ℝ) :=
    PParabolic.spaceTimeCylinder (PParabolic.euclideanBall (8 * R)) b c
  have hQsubset := inner_cylinder_subset_source geometry t ht k
  have hr : 0 < r := by
    dsimp [r]
    rcases geometry.radius_bounds k with ⟨hhalf, hlt⟩
    linarith
  have htQ : t ∈ Ioo (geometry.innerLower t) (geometry.innerUpper t k) :=
    ⟨(geometry.innerLower_bounds t ht).2,
      (geometry.innerUpper_bounds t ht k).1⟩
  have hBD : B ⊆ D := by
    dsimp [B, D, r]
    exact PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_mono 0
      (by nlinarith [hr])
  have hB_eq : B = K := by
    dsimp [B, K, r]
    exact PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq _
  have hD_eq : D = Kbig := by
    dsimp [D, Kbig, r]
    exact PParabolic.Regularity.Internal.LocalEnergy.Hot.spatialBall_zero_eq _
  have huB : Integrable (fun x => u (x, t)) (volume.restrict B) := by
    exact hgood.1.mono_measure (Measure.restrict_mono hBD le_rfl)
  have huNonnegB : ∀ᵐ x ∂volume.restrict B, 0 ≤ u (x, t) :=
    ae_restrict_of_ae_restrict_of_subset hBD hgood.2.1
  have hcanonicalB : ∀ᵐ x ∂volume.restrict B,
      ∀ hz : (x, t) ∈ Ω,
        PParabolic.essLiminf Ω u ⟨(x, t), hz⟩ = (u (x, t) : EReal) := by
    exact ae_restrict_of_ae_restrict_of_subset hBD hgood.2.2
  have hKopen : IsOpen K := by
    exact PParabolic.Analysis.isOpen_euclideanBall r
  have hKbounded : Bornology.IsBounded K :=
    PParabolic.Analysis.isBounded_euclideanBall r
  have hvolumeFinite : volume B < ∞ := by
    rw [hB_eq]
    exact hKbounded.measure_lt_top
  have hvolumePositive : 0 < volume B := by
    rw [hB_eq]
    apply hKopen.measure_pos volume
    refine ⟨0, ?_⟩
    change PParabolic.spatialLength (0 : PParabolic.Space n) < r
    simpa [PParabolic.Analysis.spatialLength_eq_norm] using hr
  have hvolumeRealPositive : 0 < (volume B).toReal :=
    ENNReal.toReal_pos hvolumePositive.ne' hvolumeFinite.ne
  letI cD1InnerSliceMassFiniteBall : IsFiniteMeasure (volume.restrict B) := by
    apply isFiniteMeasure_restrict.mpr
    exact ne_of_lt hvolumeFinite
  have huPlusOne : Integrable (fun x => u (x, t) + 1) (volume.restrict B) := by
    exact huB.add (integrable_const (1 : ℝ))
  have hKcompact : IsCompact (closure K) :=
    PParabolic.Regularity.Internal.LocalEnergy.Entropy.Estimate.isCompact_closure_euclideanBall n r
  have hKsubsetKbig : K ⊆ Kbig := by
    intro x hx
    change PParabolic.spatialLength x < 8 * r
    change PParabolic.spatialLength x < r at hx
    nlinarith [hr]
  have hclosureKsubsetKbig : closure K ⊆ closure Kbig := closure_mono hKsubsetKbig
  have hphysicalIntegrable : ∀ j,
      Integrable (fun x => w j (x, t)) (volume.restrict B) := by
    intro j
    have hsliceCont : ContinuousOn (fun x => w j (x, t)) (closure K) := by
      have hmap : Set.MapsTo (fun x : PParabolic.Space n => (x, t)) (closure K) C := by
        intro x hx
        exact ⟨hclosureKsubsetKbig hx,
          ⟨htQ.1.le, htQ.2.le⟩⟩
      simpa only [Function.comp_def, id_eq] using
        (hcont j).comp (continuousOn_id.prodMk continuousOn_const) hmap
    have hclosedIntegrable :
        Integrable (fun x => w j (x, t)) (volume.restrict (closure K)) := by
      exact hsliceCont.integrableOn_compact hKcompact
    have hrestrict :
        Integrable (fun x => w j (x, t)) (volume.restrict K) :=
      hclosedIntegrable.mono_measure (Measure.restrict_mono subset_closure le_rfl)
    simpa only [hB_eq] using hrestrict
  have hBmeas : MeasurableSet B := by
    rw [hB_eq]
    exact hKopen.measurableSet
  have hmemK : ∀ᵐ x ∂volume.restrict B, x ∈ K := by
    filter_upwards [ae_restrict_mem hBmeas] with x hx
    simpa only [hB_eq] using hx
  have hpointwiseReal : ∀ᵐ x ∂volume.restrict B,
      Tendsto (fun j => w j (x, t)) atTop (𝓝 (u (x, t))) := by
    filter_upwards [hcanonicalB, hmemK] with x hcanonicalAE hxK
    have hxKbig : x ∈ Kbig := hKsubsetKbig hxK
    have hzQ : (x, t) ∈ Q := by
      change x ∈ Kbig ∧ t ∈ Ioo (geometry.innerLower t) (geometry.innerUpper t k)
      exact ⟨hxKbig, htQ⟩
    have hcanon : PParabolic.essLiminf Ω u ⟨(x, t), hQsubset hzQ⟩ =
        (u (x, t) : EReal) := hcanonicalAE (hQsubset hzQ)
    have hlimE' := (hpointwise 0 (x, t) hzQ).2
    have hlimE : Tendsto (fun j => (w j (x, t) : EReal)) atTop
        (𝓝 (u (x, t) : EReal)) := by
      rw [← hcanon]
      exact hlimE'
    have hlimReal :=
      (EReal.tendsto_toReal (EReal.coe_ne_top (u (x, t)))
        (EReal.coe_ne_bot (u (x, t)))).comp hlimE
    exact hlimReal.congr' (Eventually.of_forall fun j => by
      simp only [Function.comp_apply, EReal.toReal_coe])
  have hdominatedAll : ∀ j, ∀ᵐ x ∂volume.restrict B,
      ‖w j (x, t)‖ ≤ u (x, t) + 1 := by
    intro j
    filter_upwards [hcanonicalB, huNonnegB, hmemK] with x hcanonicalAE hnonneg hxK
    have hxKbig : x ∈ Kbig := hKsubsetKbig hxK
    have hzQ : (x, t) ∈ Q := by
      change x ∈ Kbig ∧ t ∈ Ioo (geometry.innerLower t) (geometry.innerUpper t k)
      exact ⟨hxKbig, htQ⟩
    have hzC : (x, t) ∈ C := ⟨subset_closure hxKbig, ⟨htQ.1.le, htQ.2.le⟩⟩
    have hnonnegW : 0 ≤ w j (x, t) := hwnonneg j (x, t) hzC
    have hcanon := hcanonicalAE (hQsubset hzQ)
    have hupperReal : w j (x, t) ≤ u (x, t) + 1 / ((j : ℝ) + 1) := by
      have hupperE : (w j (x, t) : EReal) ≤
          ((u (x, t) + 1 / ((j : ℝ) + 1) : ℝ) : EReal) := by
        calc
          (w j (x, t) : EReal) ≤
              PParabolic.essLiminf Ω u ⟨(x, t), hQsubset hzQ⟩ +
                ((1 / ((j : ℝ) + 1) : ℝ) : EReal) := (hpointwise j (x, t) hzQ).1
          _ = ((u (x, t) + 1 / ((j : ℝ) + 1) : ℝ) : EReal) := by
            rw [hcanon, ← EReal.coe_add]
      exact EReal.coe_le_coe_iff.mp hupperE
    have hjbound : 1 / ((j : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)).2
      have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by
        have hj' : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      linarith
    rw [Real.norm_eq_abs, abs_of_nonneg hnonnegW]
    linarith
  have hdominated : ∀ᶠ j in atTop,
      ∀ᵐ x ∂volume.restrict B, ‖w j (x, t)‖ ≤ u (x, t) + 1 :=
    Eventually.of_forall hdominatedAll
  have hIntegralLimit := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict B) (bound := fun x => u (x, t) + 1)
    (Eventually.of_forall fun j => (hphysicalIntegrable j).aestronglyMeasurable)
    hdominated huPlusOne hpointwiseReal
  have hmassLimit : Tendsto
      (fun j => PParabolic.Regularity.spatialAverage (w j) r t) atTop
      (𝓝 (PParabolic.Regularity.spatialAverage u r t)) := by
    have hscaled := (tendsto_const_nhds (x := (volume B).toReal⁻¹)).mul hIntegralLimit
    simpa only [PParabolic.Regularity.spatialAverage, B, r] using hscaled
  have huIntegralNonneg : 0 ≤ ∫ x in B, u (x, t) ∂volume :=
    integral_nonneg_of_ae huNonnegB
  have huAverageNonneg : 0 ≤ PParabolic.Regularity.spatialAverage u r t := by
    rw [PParabolic.Regularity.spatialAverage]
    exact mul_nonneg (inv_nonneg.mpr hvolumeRealPositive.le) huIntegralNonneg
  have hwAverageNonneg : ∀ j, 0 ≤ PParabolic.Regularity.spatialAverage (w j) r t := by
    intro j
    have hwnonnegB : ∀ᵐ x ∂volume.restrict B, 0 ≤ w j (x, t) := by
      filter_upwards [hmemK] with x hxK
      have hxKbig : x ∈ Kbig := hKsubsetKbig hxK
      have hzC : (x, t) ∈ C := ⟨subset_closure hxKbig, ⟨htQ.1.le, htQ.2.le⟩⟩
      exact hwnonneg j (x, t) hzC
    have hwIntegralNonneg : 0 ≤ ∫ x in B, w j (x, t) ∂volume :=
      integral_nonneg_of_ae hwnonnegB
    rw [PParabolic.Regularity.spatialAverage]
    exact mul_nonneg (inv_nonneg.mpr hvolumeRealPositive.le) hwIntegralNonneg
  refine ⟨huAverageNonneg, hwAverageNonneg, hmassLimit, ?_⟩
  intro hpositive
  exact hmassLimit.eventually (Ioi_mem_nhds hpositive)

end PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants

/-! Legacy structure and projection spellings remain importable. -/
namespace PParabolic.Internal.TierD

/-- Compatibility name for the selected inner-cylinder exhaustion. -/
abbrev D1InnerCylinderData :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion

namespace D1InnerCylinderData

export PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion
  (mk casesOn ctorIdx noConfusion noConfusionType rec recOn)

namespace mk
export PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.mk
  (inj injEq)
end mk

abbrev radius {n : ℕ} {R b c : ℝ} (self : D1InnerCylinderData n R b c) : ℕ → ℝ :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.radius self
abbrev radius_bounds {n : ℕ} {R b c : ℝ} (self : D1InnerCylinderData n R b c) :
    ∀ k, R / 2 < D1InnerCylinderData.radius self k ∧ D1InnerCylinderData.radius self k < R :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.radius_bounds self
abbrev radius_strictMono {n : ℕ} {R b c : ℝ} (self : D1InnerCylinderData n R b c) :
    StrictMono (D1InnerCylinderData.radius self) :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.radius_strictMono self
abbrev radius_tendsto {n : ℕ} {R b c : ℝ} (self : D1InnerCylinderData n R b c) :
    Tendsto (D1InnerCylinderData.radius self) atTop (𝓝 R) :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.radius_tendsto self
abbrev radius_exhaustion {n : ℕ} {R b c : ℝ} (self : D1InnerCylinderData n R b c) :
    PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) (0 : PParabolic.Space n) R =
      ⋃ k, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0
        (D1InnerCylinderData.radius self k) :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.radius_exhaustion self
abbrev outer_ball_subset_enlarged {n : ℕ} {R b c : ℝ}
    (self : D1InnerCylinderData n R b c) :
    ∀ k, PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n)
        (0 : PParabolic.Space n) R ⊆
      PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0
        (8 * D1InnerCylinderData.radius self k) :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.outer_ball_subset_enlarged self
abbrev slabLower {n : ℕ} {R b c : ℝ} (self : D1InnerCylinderData n R b c) : ℕ → ℝ :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.slabLower self
abbrev slabUpper {n : ℕ} {R b c : ℝ} (self : D1InnerCylinderData n R b c) : ℕ → ℝ :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.slabUpper self
abbrev slab_bounds {n : ℕ} {R b c : ℝ} (self : D1InnerCylinderData n R b c) :
    ∀ m, b < D1InnerCylinderData.slabLower self m ∧
      D1InnerCylinderData.slabLower self m < D1InnerCylinderData.slabUpper self m ∧
      D1InnerCylinderData.slabUpper self m < c :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.slab_bounds self
abbrev slab_cover {n : ℕ} {R b c : ℝ} (self : D1InnerCylinderData n R b c) :
    (⋃ m, Ioo (D1InnerCylinderData.slabLower self m)
      (D1InnerCylinderData.slabUpper self m)) = Ioo b c :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.slab_cover self
abbrev slab_compact {n : ℕ} {R b c : ℝ} (self : D1InnerCylinderData n R b c) :
    ∀ k m,
      IsCompact (closure
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0
          (8 * D1InnerCylinderData.radius self k) ×ˢ
          Ioo (D1InnerCylinderData.slabLower self m)
            (D1InnerCylinderData.slabUpper self m))) ∧
      closure
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0
          (8 * D1InnerCylinderData.radius self k) ×ˢ
          Ioo (D1InnerCylinderData.slabLower self m)
            (D1InnerCylinderData.slabUpper self m)) ⊆
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0 (8 * R) ×ˢ Ioo b c :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.slab_compact self
abbrev innerLower {n : ℕ} {R b c : ℝ} (self : D1InnerCylinderData n R b c) : ℝ → ℝ :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.innerLower self
abbrev innerUpper {n : ℕ} {R b c : ℝ} (self : D1InnerCylinderData n R b c) : ℝ → ℕ → ℝ :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.innerUpper self
abbrev innerLower_bounds {n : ℕ} {R b c : ℝ}
    (self : D1InnerCylinderData n R b c) :
    ∀ t ∈ Ioo b c, b < D1InnerCylinderData.innerLower self t ∧
      D1InnerCylinderData.innerLower self t < t :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.innerLower_bounds self
abbrev innerUpper_bounds {n : ℕ} {R b c : ℝ}
    (self : D1InnerCylinderData n R b c) :
    ∀ t ∈ Ioo b c, ∀ k, t < D1InnerCylinderData.innerUpper self t k ∧
      D1InnerCylinderData.innerUpper self t k < c :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.innerUpper_bounds self
abbrev innerUpper_strictMono {n : ℕ} {R b c : ℝ}
    (self : D1InnerCylinderData n R b c) :
    ∀ t ∈ Ioo b c, StrictMono (D1InnerCylinderData.innerUpper self t) :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.innerUpper_strictMono self
abbrev innerUpper_tendsto {n : ℕ} {R b c : ℝ}
    (self : D1InnerCylinderData n R b c) :
    ∀ t ∈ Ioo b c, Tendsto (D1InnerCylinderData.innerUpper self t) atTop (𝓝 c) :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.innerUpper_tendsto self
abbrev inner_compact {n : ℕ} {R b c : ℝ}
    (self : D1InnerCylinderData n R b c) :
    ∀ t ∈ Ioo b c, ∀ k,
      IsCompact (closure
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0
          (8 * D1InnerCylinderData.radius self k) ×ˢ
          Ioo (D1InnerCylinderData.innerLower self t)
            (D1InnerCylinderData.innerUpper self t k))) ∧
      closure
        (PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0
          (8 * D1InnerCylinderData.radius self k) ×ˢ
          Ioo (D1InnerCylinderData.innerLower self t)
            (D1InnerCylinderData.innerUpper self t k)) ⊆
        PParabolic.Regularity.LocalEnergy.Hot.spatialBall (n := n) 0 (8 * R) ×ˢ Ioo b c :=
  PParabolic.Internal.TierD.WeakHarnackDegenerateAeWithEnergyConstants.InnerCylinderExhaustion.inner_compact self

end D1InnerCylinderData

end PParabolic.Internal.TierD

end
