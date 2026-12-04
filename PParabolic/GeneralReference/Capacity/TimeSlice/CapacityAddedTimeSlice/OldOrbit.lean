/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import PParabolic.Existence.Evolution.HomogeneousSemigroup
public import PParabolic.GeneralReference.ObstaclePotential
import PParabolic.Equation.Weak.OpenDomain.Locality
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityAddedTimeSlice.OldBoundaryPairing
import PParabolic.GeneralReference.Capacity.TimeSlice.CapacityTimeSlice.SmoothFuture
import PParabolic.Dirichlet.LipschitzCylinder.ContinuousDirichlet.PointwiseContraction

/-! The canonical old-potential orbit identification for the capacity added-time-slice argument. -/

public section
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.style.haveILetI false
noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace PParabolic.Internal.TierC.CapacityAddedTimeSlice

/-- The old obstacle's continuous zero extension has every closed-time section on
the one fixed homogeneous semigroup orbit from its actual initial `ValueLp` class. -/
theorem canonical_glue_old_orbit {n : ℕ} (hn : 2 ≤ n)
    (p : PParabolic.Exponent) (hp : PParabolic.IsWienerExponent n p)
    (D : PParabolic.GeneralReference.ReferenceDomain n) {b T c a : ℝ}
    (hbT : b < T) (hc : T < c) (ha : 0 ≤ a)
    (ψ : PParabolic.GeneralReference.ObstacleDatum D b)
    (v : PParabolic.Space n × ℝ → ℝ)
    (hmatch : ∀ z : PParabolic.GeneralReference.continuation D b,
      v z.val = PParabolic.GeneralReference.obstaclePotential hn p hp D b ψ z)
    (hcont : ContinuousOn v (PParabolic.GeneralReference.continuation D b))
    (hbounds : ∀ z ∈ PParabolic.GeneralReference.continuation D b,
      0 ≤ v z ∧ v z ≤ a)
    (hweak : PParabolic.IsWeakSolution p (D.carrier ×ˢ Ioo T c) v)
    (f : PParabolic.FunctionSpaces.ValueLp D.carrier)
    (hf : (f : PParabolic.Space n → ℝ) =ᵐ[
      PParabolic.FunctionSpaces.spatialMeasure D.carrier] fun x => v (x,T)) :
    ∀ t : PParabolic.FunctionSpaces.Evolution.ClosedTime T c,
      (fun x => v (x,t.val)) =ᵐ[PParabolic.FunctionSpaces.spatialMeasure D.carrier]
        PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T
          ⟨t.val - T, sub_nonneg.mpr t.property.1⟩ f := by
  classical
  let μ : Measure (PParabolic.Space n) :=
    PParabolic.FunctionSpaces.spatialMeasure D.carrier
  let e : PParabolic.Space n × ℝ → ℝ := fun z =>
    if z.1 ∈ D.carrier then v z else 0
  have hboundary := canonical_glue_old_boundary hn p hp D hbT hc ha ψ v
    hmatch hcont hbounds
  rcases hboundary with ⟨hecont, hfront, hcap, happ⟩

  have hUopen : IsOpen (D.carrier ×ˢ Ioo T c) := D.geometry.1.prod isOpen_Ioo
  have heweak : PParabolic.IsWeakSolution p (D.carrier ×ˢ Ioo T c) e :=
    PParabolic.IsWeakSolution.congr_on hUopen v e hweak (by
      intro z hz
      simp [e, hz.1])

  have hμfinite : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr D.geometry.2.2.1.measure_lt_top.ne
  haveI : IsFiniteMeasure μ := hμfinite
  let K : ℝ :=
    (MeasureTheory.measureUnivNNReal μ : ℝ) ^ ((2 : ℝ≥0∞).toReal)⁻¹
  have hK : 0 ≤ K := by positivity

  have hprange := (PParabolic.isWienerExponent_iff n p).mp hp
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlo₂ : 2 * (n : ℝ) / ((n : ℝ) + 1) < 2 :=
    (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  have hpLower : 2 * (n : ℝ) / ((n : ℝ) + 1) < p.val :=
    hprange.elim And.left (fun hpTwo => hlo₂.trans hpTwo)
  have hpNeTwo : p.val ≠ 2 := hprange.elim (fun h => ne_of_lt h.2) ne_of_gt

  intro t
  let τ : Set.Ici (0 : ℝ) :=
    ⟨t.val - T, sub_nonneg.mpr t.property.1⟩
  let oldSlice : PParabolic.Space n → ℝ := fun x => e (x,t.val)
  have holdSliceCont : ContinuousOn oldSlice D.carrier := by
    dsimp [oldSlice]
    exact hecont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx =>
      ⟨subset_closure hx, ⟨t.property.1, t.property.2⟩⟩
  have holdSliceMem : MemLp oldSlice 2 μ := by
    apply MemLp.of_bound (holdSliceCont.aestronglyMeasurable D.geometry.1.measurableSet) a
    filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
    have hΩ : (x,t.val) ∈ PParabolic.GeneralReference.continuation D b := by
      change x ∈ D.carrier ∧ b < t.val
      exact ⟨hx, lt_of_lt_of_le hbT t.property.1⟩
    have h := hbounds (x,t.val) hΩ
    have hbound : |oldSlice x| ≤ a := by
      simpa [oldSlice, e, hx] using
        (abs_le.mpr ⟨by linarith [ha, h.1], h.2⟩)
    exact hbound
  let oldClass : PParabolic.FunctionSpaces.ValueLp D.carrier := holdSliceMem.toLp oldSlice

  have heqClass : oldClass =
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ f := by
    by_contra hneq
    have hpositive : 0 < ‖oldClass -
        PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ f‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hneq)
    let δ : ℝ := ‖oldClass -
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ f‖ /
        (4 * (K + 1))
    have hδ : 0 < δ := by
      dsimp [δ]
      positivity
    obtain ⟨d, hd, hdsupport, hdinside, hdclose⟩ := happ δ hδ
    have hM : 0 ≤ a + δ := by linarith
    obtain ⟨w, hwcont, hwweak, _hwsub, hwinit, hwfront, hwcap, hwsections⟩ :=
      PParabolic.Internal.TierC.CapacityTimeSlice.pure_zero_smooth_future hn p hp D T c hc d hd hdsupport hdinside
        (a + δ) hM
        (fun x => (hdclose x).1)
        (fun x => (hdclose x).2.1)

    have hwweakA : PParabolic.IsWeakSolution p (D.carrier ×ˢ Ioo T c) w := hwweak
    have hinitialLateral : ∀ z ∈
        (closure D.carrier ×ˢ {T}) ∪ (frontier D.carrier ×ˢ Icc T c),
        |e z - w z| ≤ δ := by
      intro z hz
      rcases hz with hz | hz
      · have hx : z.1 ∈ closure D.carrier := hz.1
        have ht : z.2 = T := by simpa using hz.2
        rcases z with ⟨x, t0⟩
        change |e (x,t0) - w (x,t0)| ≤ δ
        have ht0 : t0 = T := ht
        rw [ht0, hwinit x hx]
        calc
          |e (x,T) - d x| = |d x - e (x,T)| := abs_sub_comm _ _
          _ ≤ δ := (hdclose x).2.2
      · have hx : z.1 ∈ frontier D.carrier := hz.1
        have ht : z.2 ∈ Icc T c := hz.2
        rcases z with ⟨x, t0⟩
        have hezero : e (x,t0) = 0 := by
          simpa [e] using hfront x hx t0 ht
        have hwzero := hwfront x hx t0 ht
        rw [hezero, hwzero]
        simpa using (le_of_lt hδ)
    have hcmp :=
      PParabolic.Dirichlet.Comparison.continuous_closed_cylinder_uniform_contraction
        hn p hpLower hpNeTwo D.carrier D.geometry.1 D.geometry.2.1
        D.geometry.2.2.1 D.geometry.2.2.2 T c hc e w hecont hwcont heweak hwweakA δ
        hinitialLateral

    have hwslice : ContinuousOn (fun x => w (x,t.val)) D.carrier := by
      exact hwcont.comp (continuousOn_id.prodMk continuousOn_const)
        (fun x hx => ⟨subset_closure hx, ⟨t.property.1, t.property.2⟩⟩)
    have hwsliceMem : MemLp (fun x => w (x,t.val)) 2 μ := by
      apply MemLp.of_bound (hwslice.aestronglyMeasurable D.geometry.1.measurableSet)
        (a + δ)
      filter_upwards [ae_restrict_mem D.geometry.1.measurableSet] with x hx
      have hb := hwcap (x,t.val) ⟨subset_closure hx, t.property.1, t.property.2⟩
      exact abs_le.mpr ⟨by linarith [hM, hb.1], hb.2⟩
    let wClass : PParabolic.FunctionSpaces.ValueLp D.carrier :=
      hwsliceMem.toLp (fun x => w (x,t.val))

    have hfirstAE : ∀ᵐ x ∂μ, ‖(oldClass - wClass) x‖ ≤ δ := by
      filter_upwards [Lp.coeFn_sub oldClass wClass, holdSliceMem.coeFn_toLp,
        hwsliceMem.coeFn_toLp,
        ae_restrict_mem D.geometry.1.measurableSet] with x hsub hold hw hx
      have hpoint := hcmp (x,t.val) ⟨subset_closure hx, t.property.1, t.property.2⟩
      calc
        ‖(oldClass - wClass) x‖ = |oldSlice x - w (x,t.val)| := by
          rw [hsub, Real.norm_eq_abs]
          change |oldClass x - wClass x| = |oldSlice x - w (x,t.val)|
          rw [hold, hw]
        _ ≤ δ := by simpa [oldSlice] using hpoint
    have hfirstNorm : ‖oldClass - wClass‖ ≤ K * δ := by
      have h := Lp.norm_le_of_ae_bound (μ := μ) (p := (2 : ℝ≥0∞))
        (f := oldClass - wClass) (le_of_lt hδ) hfirstAE
      simpa [K] using h

    let dmem : MemLp d 2 μ := (hd.continuous.memLp_of_hasCompactSupport hdsupport).restrict _
    let dClass : PParabolic.FunctionSpaces.ValueLp D.carrier := dmem.toLp d
    have hdAE : ∀ᵐ x ∂μ, ‖(dClass - f) x‖ ≤ δ := by
      filter_upwards [Lp.coeFn_sub dClass f, dmem.coeFn_toLp, hf,
        ae_restrict_mem D.geometry.1.measurableSet] with x hsub hdxf hfx hx
      have happrox := (hdclose x).2.2
      calc
        ‖(dClass - f) x‖ = |d x - v (x,T)| := by
          rw [hsub, Real.norm_eq_abs]
          change |dClass x - f x| = |d x - v (x,T)|
          rw [hdxf, hfx]
        _ ≤ δ := by simpa [e, hx] using happrox
    have hdNorm : ‖dClass - f‖ ≤ K * δ := by
      have h := Lp.norm_le_of_ae_bound (μ := μ) (p := (2 : ℝ≥0∞))
        (f := dClass - f) (le_of_lt hδ) hdAE
      simpa [K] using h

    have hsection := hwsections t
    have hsection' : (fun x => w (x,t.val)) =ᵐ[μ]
        PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ dClass := by
      simpa only [τ, dClass, dmem,
        PParabolic.Equation.Evolution.homogeneousSemigroup,
        PParabolic.Equation.Evolution.homogeneousSemigroup,
        PParabolic.Equation.Evolution.homogeneousPath,
        PParabolic.Equation.Evolution.homogeneousPath] using hsection
    have hwClassEq : wClass =
        PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ dClass := by
      apply Lp.ext
      exact hwsliceMem.coeFn_toLp.trans hsection'
    have hcontract := PParabolic.Equation.Evolution.norm_homogeneousSemigroup_sub_le hn p hp D T τ dClass f
    have htwoTerm : ‖oldClass -
        PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ f‖ ≤ 2 * K * δ := by
      calc
        _ = ‖(oldClass - wClass) + (wClass -
            PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ f)‖ := by
              congr 1
              abel
        _ ≤ ‖oldClass - wClass‖ + ‖wClass -
            PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ f‖ := norm_add_le _ _
        _ = ‖oldClass - wClass‖ + ‖
            PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ dClass -
            PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ f‖ := by
              rw [hwClassEq]
        _ ≤ K * δ + ‖dClass - f‖ := add_le_add hfirstNorm hcontract
        _ ≤ K * δ + K * δ := add_le_add le_rfl hdNorm
        _ = 2 * K * δ := by ring

    have hden : 0 < 4 * (K + 1) := by positivity
    have hfrac : 2 * K / (4 * (K + 1)) < 1 := by
      apply (div_lt_one hden).2
      nlinarith [hK]
    have hstrict : 2 * K * δ <
        ‖oldClass - PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ f‖ := by
      rw [show δ = ‖oldClass -
          PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ f‖ /
            (4 * (K + 1)) from rfl]
      rw [show 2 * K * (‖oldClass -
          PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ f‖ /
            (4 * (K + 1))) =
          ‖oldClass - PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ f‖ *
            (2 * K / (4 * (K + 1))) by ring]
      calc
        _ < ‖oldClass - PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ f‖ * 1 :=
          mul_lt_mul_of_pos_left hfrac hpositive
        _ = _ := by ring
    exact (not_lt_of_ge htwoTerm hstrict).elim

  have hclassAE : oldSlice =ᵐ[μ]
      PParabolic.Equation.Evolution.homogeneousSemigroup hn p hp D T τ f :=
    holdSliceMem.coeFn_toLp.symm.trans (Lp.ext_iff.mp heqClass)
  filter_upwards [hclassAE, ae_restrict_mem D.geometry.1.measurableSet] with x hx hD
  simpa [oldSlice, e, hD] using hx

end PParabolic.Internal.TierC.CapacityAddedTimeSlice
