/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Elliptic.EllipticBoundaryCaps
public import PParabolic.Supersolutions.Explicit.BottomPowerBarriers
import PParabolic.Analysis.HausdorffSphere.SurfaceMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
namespace Wiener
end Wiener
namespace Wiener.Comparison
end Wiener.Comparison

public section
noncomputable section
open Set MeasureTheory Filter Wiener
open scoped Topology ENNReal
namespace Wiener.Comparison

private theorem ofVec_sub_smul {n : ℕ} (x : PParabolic.Space n) (a : ℝ) (e : PParabolic.HilbertVec n) :
    PParabolic.HilbertVec.ofVec (x-a • PParabolic.HilbertVec.toVec e) = PParabolic.HilbertVec.ofVec x-a • e := by
  change (PParabolic.HilbertVec.ofVecL n) (x-a • PParabolic.HilbertVec.toVec e) = _
  rw [map_sub, map_smul]
  simp [PParabolic.HilbertVec.ofVecL_apply]

private theorem centeredBall_volume_translate {n : ℕ} (c : PParabolic.Space n) (r : ℝ) :
    volume (PParabolic.Elliptic.Internal.Comparison.centeredBall c r) = volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) r) := by
  have hmap : Measure.map (fun x : PParabolic.Space n => x-c) volume = volume := by
    simpa only [sub_eq_add_neg] using (map_add_right_eq_self volume (-c))
  have hpre : (id - fun _ : PParabolic.Space n => c) ⁻¹' PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) r = PParabolic.Elliptic.Internal.Comparison.centeredBall c r := by
    ext x
    simp [PParabolic.Elliptic.Internal.Comparison.centeredBall]
  have h := congrArg (fun μ : Measure (PParabolic.Space n) => μ (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) r)) hmap
  change (Measure.map (id - fun _ : PParabolic.Space n => c) volume) (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) r) = _ at h
  rw [Measure.map_apply (measurable_id.sub (measurable_const : Measurable fun _ : PParabolic.Space n => c))
    (PParabolic.Elliptic.Internal.Comparison.centeredBall_isOpen (0 : PParabolic.Space n) r).measurableSet] at h
  rw [hpre] at h
  exact h

private theorem centeredBall_volume_scaling {n : ℕ} (hn : 2 ≤ n) (α s : ℝ)
    (hα : 0 < α) (_hs : 0 < s) :
    ENNReal.ofReal (α^n) * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) s) =
      volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) (α*s)) := by
  have hnfin : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hv (r : ℝ) : volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) r) =
      ENNReal.ofReal r ^ n * ENNReal.ofReal
        (Real.sqrt Real.pi ^ n / Real.Gamma ((n:ℝ)/2+1)) := by
    rw [show PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) r = PParabolic.euclideanBall r by
        ext x; simp [PParabolic.Elliptic.Internal.Comparison.centeredBall, PParabolic.euclideanBall],
      PParabolic.Analysis.LocalEnergy.Singular.volume_euclideanBall_eq_hilbertBall]
    change volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) = _
    rw [@EuclideanSpace.volume_ball (Fin n) hnfin (inferInstance : Fintype (Fin n))
      (0 : EuclideanSpace ℝ (Fin n)) r]
    simp only [Fintype.card_fin]
  rw [hv s, hv (α*s)]
  calc
    ENNReal.ofReal (α^n) * (ENNReal.ofReal s ^ n *
        ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma ((n:ℝ)/2+1))) =
      (ENNReal.ofReal α ^ n * ENNReal.ofReal s ^ n) *
        ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma ((n:ℝ)/2+1)) := by
          rw [ENNReal.ofReal_pow hα.le]
          ac_rfl
    _ = ENNReal.ofReal (α*s)^n *
        ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma ((n:ℝ)/2+1)) := by
          rw [← mul_pow, ← ENNReal.ofReal_mul hα.le]

/-- Uniform exterior density follows from a cone in the literal Lipschitz graph chart. -/
theorem _root_.PParabolic.Dirichlet.Internal.Comparison.lipschitz_boundary_exterior_density {n : ℕ} (hn : 2 ≤ n)
    (D : Set (PParabolic.Space n)) (ho : IsOpen D) (hl : PParabolic.Analysis.HasLipschitzBoundary D)
    (x0 : PParabolic.Space n) (hx0 : x0 ∈ frontier D) :
    ∃ ν r0 : ℝ, 0 < ν ∧ 0 < r0 ∧ ∀ s : ℝ, 0 < s → s ≤ r0 →
      ENNReal.ofReal ν * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) s) ≤
        volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D) := by
  have _hopen : IsOpen D := ho
  obtain ⟨r, hr, e, he, K, g, hgLip, hg0, hgraph⟩ := hl x0 hx0
  let κ : ℝ := (K : ℝ)
  let α : ℝ := 1 / (4*(κ+1))
  have hκ : 0 ≤ κ := by dsimp [κ]; exact NNReal.coe_nonneg _
  have hα : 0 < α := by dsimp [α]; positivity
  have hcoeff : (κ+1)*α = 1/4 := by
    dsimp [α]
    field_simp
  have hαle : α ≤ 1/4 := by nlinarith [hκ, hα, hcoeff, mul_nonneg hκ hα.le]
  have hmargin (s : ℝ) (hs : 0 < s) : -κ*α*s > α*s-s/2 := by
    calc
      -κ*α*s = -((κ+1)*α)*s + α*s := by ring
      _ = α*s-s/4 := by rw [hcoeff]; ring
      _ > α*s-s/2 := by nlinarith
  refine ⟨α^n, r, ?_, hr, ?_⟩
  · exact pow_pos hα n
  intro s hs hsr
  let c : PParabolic.Space n := x0 - (s/2) • PParabolic.HilbertVec.toVec e
  let small := PParabolic.Elliptic.Internal.Comparison.centeredBall c (α*s)
  have hsmall : small ⊆ PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D := by
    intro y hy
    have hySmall : PParabolic.spatialLength (y-c) < α*s := hy
    let d : PParabolic.HilbertVec n := PParabolic.HilbertVec.ofVec (y-c)
    let z : PParabolic.HilbertVec n := PParabolic.HilbertVec.ofVec (y-x0)
    have hcoord : y-x0 = (y-c) - (s/2) • PParabolic.HilbertVec.toVec e := by
      dsimp [c]
      abel
    have hz : z = d - (s/2) • e := by
      change PParabolic.HilbertVec.ofVec (y-x0) = PParabolic.HilbertVec.ofVec (y-c) - (s/2) • e
      rw [hcoord]
      exact Wiener.Comparison.ofVec_sub_smul (y-c) (s/2) e
    have hd : ‖d‖ < α*s := by
      simpa only [d, PParabolic.Analysis.spatialLength_eq_norm] using hySmall
    have hproj : ‖(s/2:ℝ) • e‖ = s/2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), he]
      ring
    have hzbound : ‖z‖ < r := by
      rw [hz]
      have htri := norm_sub_le d ((s/2:ℝ) • e)
      have h : ‖d - (s/2:ℝ) • e‖ < s := by
        calc
          ‖d - (s/2:ℝ) • e‖ ≤ ‖d‖ + ‖(s/2:ℝ) • e‖ := htri
          _ < α*s+s/2 := by rw [hproj]; linarith
          _ ≤ s := by nlinarith
      exact h.trans_le hsr
    have htanEq : PParabolic.Analysis.Internal.tangentialPart e z = PParabolic.Analysis.Internal.tangentialPart e d := by
      rw [hz, PParabolic.Analysis.Internal.tangentialPart, PParabolic.Analysis.Internal.tangentialPart]
      simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
      simp [sub_smul]
    have htOrth : inner ℝ (PParabolic.Analysis.Internal.tangentialPart e d) ((inner ℝ e d) • e) = 0 := by
      rw [inner_smul_right]
      have hzero : inner ℝ (PParabolic.Analysis.Internal.tangentialPart e d) e = 0 := by
        rw [real_inner_comm]
        exact PParabolic.Analysis.Internal.inner_tangentialPart he d
      simp [hzero]
    have hdDecomp : d = PParabolic.Analysis.Internal.tangentialPart e d + (inner ℝ e d) • e := by
      simp [PParabolic.Analysis.Internal.tangentialPart]
    have htanNorm : ‖PParabolic.Analysis.Internal.tangentialPart e d‖ ≤ ‖d‖ := by
      have hp := norm_add_sq_eq_norm_sq_add_norm_sq_real htOrth
      rw [← hdDecomp] at hp
      have hsq : ‖PParabolic.Analysis.Internal.tangentialPart e d‖^2 ≤ ‖d‖^2 := by
        nlinarith [hp, sq_nonneg (‖(inner ℝ e d) • e‖)]
      nlinarith [hsq, norm_nonneg (PParabolic.Analysis.Internal.tangentialPart e d), norm_nonneg d]
    have hgBound : |g (PParabolic.Analysis.Internal.tangentialPart e z)| ≤ κ*‖PParabolic.Analysis.Internal.tangentialPart e z‖ := by
      have hh := hgLip.dist_le_mul (PParabolic.Analysis.Internal.tangentialPart e z) 0
      simpa [Real.dist_eq, dist_zero_right, hg0, κ] using hh
    have hgLower : -κ*α*s ≤ g (PParabolic.Analysis.Internal.tangentialPart e z) := by
      have h1 : -|g (PParabolic.Analysis.Internal.tangentialPart e z)| ≤ g (PParabolic.Analysis.Internal.tangentialPart e z) := neg_abs_le _
      have h2 : -κ*α*s ≤ -|g (PParabolic.Analysis.Internal.tangentialPart e z)| := by
        have hAbs : |g (PParabolic.Analysis.Internal.tangentialPart e z)| ≤ κ*α*s := calc
          |g (PParabolic.Analysis.Internal.tangentialPart e z)| ≤ κ*‖PParabolic.Analysis.Internal.tangentialPart e z‖ := hgBound
          _ = κ*‖PParabolic.Analysis.Internal.tangentialPart e d‖ := by rw [htanEq]
          _ ≤ κ*‖d‖ := mul_le_mul_of_nonneg_left htanNorm hκ
          _ ≤ κ*(α*s) := mul_le_mul_of_nonneg_left hd.le hκ
          _ = κ*α*s := by ring
        calc
          -κ*α*s = -(κ*α*s) := by ring
          _ ≤ -|g (PParabolic.Analysis.Internal.tangentialPart e z)| := neg_le_neg hAbs
      exact h2.trans h1
    have hinnerd : inner ℝ e d ≤ ‖d‖ := by
      exact (le_abs_self _).trans ((abs_real_inner_le_norm e d).trans_eq (by simp [he]))
    have hnormal : inner ℝ e z < α*s-s/2 := by
      rw [hz, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he]
      have hlt : inner ℝ e d < α*s := hinnerd.trans_lt hd
      linarith
    have houtside : g (PParabolic.Analysis.Internal.tangentialPart e z) > inner ℝ e z := by
      exact lt_of_lt_of_le hnormal (le_of_lt (hmargin s hs)) |>.trans_le hgLower
    have hyOutside : y ∉ D := by
      intro hD
      have hchar := (hgraph y (by simpa only [PParabolic.Analysis.spatialLength_eq_norm] using hzbound)).mp hD
      linarith
    refine ⟨?_, hyOutside⟩
    have htriangle : PParabolic.spatialLength (y-x0) ≤ PParabolic.spatialLength (y-c) + s/2 := by
      calc
        PParabolic.spatialLength (y-x0) = ‖PParabolic.HilbertVec.ofVec (y-x0)‖ := PParabolic.Analysis.spatialLength_eq_norm _
        _ = ‖PParabolic.HilbertVec.ofVec (y-c) - (s/2:ℝ) • e‖ := by rw [hcoord, Wiener.Comparison.ofVec_sub_smul]
        _ ≤ ‖PParabolic.HilbertVec.ofVec (y-c)‖ + ‖(s/2:ℝ) • e‖ := norm_sub_le _ _
        _ = PParabolic.spatialLength (y-c) + s/2 := by rw [hproj, PParabolic.Analysis.spatialLength_eq_norm]
    exact htriangle.trans_lt (by nlinarith [hySmall, hαle])
  have hscale := Wiener.Comparison.centeredBall_volume_scaling hn α s hα hs
  have htrans := Wiener.Comparison.centeredBall_volume_translate c (α*s)
  have hmono : (volume : Measure (PParabolic.Space n)) small ≤ volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D) :=
    MeasureTheory.measure_mono hsmall
  calc
    ENNReal.ofReal (α^n) * volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) s) =
        volume small := by
          calc
            _ = volume (PParabolic.Elliptic.Internal.Comparison.centeredBall (0 : PParabolic.Space n) (α*s)) := hscale
            _ = volume small := by simpa [small] using htrans.symm
    _ ≤ volume (PParabolic.Elliptic.Internal.Comparison.centeredBall x0 s \ D) := hmono

end Wiener.Comparison
