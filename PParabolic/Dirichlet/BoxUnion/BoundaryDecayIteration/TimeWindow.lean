/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Cubes
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.InitialRadius
import PParabolic.Dirichlet.BoxUnion.BoundaryDecayIteration.Clock
import Mathlib.Tactic
namespace Wiener
end Wiener
namespace Wiener.Resolutivity
end Wiener.Resolutivity
namespace Wiener.Resolutivity.Dirichlet
end Wiener.Resolutivity.Dirichlet

public section
noncomputable section
namespace Wiener.Resolutivity.Dirichlet
open Set MeasureTheory Filter Wiener Wiener.LocalEnergy.Weak
open scoped Topology ENNReal
open Classical

/-- A single initial radius works for a fixed top-time interval, and its intrinsic clocks
converge to zero with the same iteration constants. -/
theorem _root_.PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_boundary_time_window {n : ℕ} (p : PParabolic.Exponent)
    (x : PParabolic.Space n) (t₀ R rstar : ℝ) (hR : 0 < R) (hrstar : 0 < rstar)
    (Q : Set (PParabolic.Space n × ℝ))
    (hQdef : Q = PParabolic.spaceTimeCylinder (Metric.ball x R) (t₀-R) (t₀+R))
    (k M eta c lambda sigma : ℝ) (hM : 0 ≤ M)
    (heta : 0 < eta) (heta1 : eta < 1) (hc : 0 < c)
    (hlambda : 0 < lambda) (hlambda1 : lambda < 1)
    (hsigma : 0 < sigma)
    (hcond : 2*(1-eta)^(2-p.val)*sigma^p.val ≤ 1-lambda) :
    ∃ rho₀ : ℝ, 0 < rho₀ ∧ 16*rho₀ < rstar ∧
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ
        Ioo (t₀-2*(c*(2*M+|k|+1)^(2-p.val)*rho₀^p.val)) t₀) ⊆
        PParabolic.spaceTimeCylinder (Metric.ball x (R/4)) (t₀-R/4) (t₀+R/4) ∧
      (∀ τ : ℝ, t₀-R/4 < τ → τ < t₀+R/4 →
        closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ
          Ioo (τ-2*(c*(2*M+|k|+1)^(2-p.val)*rho₀^p.val)) τ) ⊆ Q) ∧
      Tendsto (fun j : ℕ =>
        c*(((1-eta)^j*(2*M+|k|+1))^(2-p.val))*
          ((sigma^j*rho₀)^p.val)) atTop (𝓝 0) := by
  let H₀ : ℝ := 2*M+|k|+1
  have hH₀ : 0 < H₀ := by dsimp [H₀]; linarith [abs_nonneg k]
  obtain ⟨rho₀,hrho₀,hrstar0,_hT₀eq,hbase⟩ :=
    PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_choose_initial_radius x t₀ (R/4) rstar H₀ c p.val
      (by linarith) hrstar hH₀ hc p.one_lt
  let T₀ : ℝ := c*H₀^(2-p.val)*rho₀^p.val
  have hT₀ : 0 < T₀ := by
    dsimp [T₀]
    exact mul_pos (mul_pos hc (Real.rpow_pos_of_pos hH₀ _))
      (Real.rpow_pos_of_pos hrho₀ _)
  have hcubeEq : PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) =
      {y : PParabolic.Space n | ∀ i, |y i-x i| < 16*rho₀} := by
    ext y
    exact PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff x y (16*rho₀)
  have hbaseProduct :
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ Ioo (t₀-2*T₀) t₀) ⊆
        PParabolic.spaceTimeCylinder (Metric.ball x (R/4)) (t₀-R/4) (t₀+R/4) := by
    rw [← hcubeEq, PParabolic.spaceTimeCylinder] at hbase
    simpa [T₀,H₀] using hbase
  have hbaseEq : closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ Ioo (t₀-2*T₀) t₀) =
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀)) ×ˢ Icc (t₀-2*T₀) t₀ := by
    rw [closure_prod_eq, closure_Ioo (by linarith [hT₀] : t₀-2*T₀ ≠ t₀)]
  have hspace : closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀)) ⊆ Metric.ball x (R/4) := by
    intro y hy
    have hcenter : (y,t₀-T₀) ∈
        closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ Ioo (t₀-2*T₀) t₀) := by
      rw [hbaseEq]
      exact ⟨hy, ⟨by linarith [hT₀], by linarith [hT₀]⟩⟩
    have hmem := hbaseProduct hcenter
    rw [PParabolic.spaceTimeCylinder] at hmem
    exact hmem.1
  have hbottom : t₀-R/4 < t₀-2*T₀ := by
    have hx : x ∈ PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) := by
      apply (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube_iff x x (16*rho₀)).2
      intro i
      simpa using (mul_pos (by norm_num : (0:ℝ) < 16) hrho₀)
    have hmemClosure : (x,t₀-2*T₀) ∈
        closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ Ioo (t₀-2*T₀) t₀) := by
      rw [hbaseEq]
      exact ⟨subset_closure hx, ⟨le_rfl, by linarith [hT₀]⟩⟩
    have hmem := hbaseProduct hmemClosure
    rw [PParabolic.spaceTimeCylinder] at hmem
    exact hmem.2.1
  have hTsmall : 2*T₀ < R/4 := by linarith [hbottom]
  have hTauRange (tau : ℝ) (htlo : t₀-R/4 < tau)
      (hthi : tau < t₀+R/4) :
      closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ Ioo (tau-2*T₀) tau) ⊆ Q := by
    have hprodClosure : closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀) ×ˢ Ioo (tau-2*T₀) tau) =
        closure (PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.cube x (16*rho₀)) ×ˢ Icc (tau-2*T₀) tau := by
      rw [closure_prod_eq, closure_Ioo (by linarith [hT₀] : tau-2*T₀ ≠ tau)]
    rw [hprodClosure]
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    rw [hQdef, PParabolic.spaceTimeCylinder]
    refine ⟨Metric.ball_subset_ball (by linarith) (hspace hy), ?_⟩
    constructor
    · have hlow : t₀-R < tau-2*T₀ := by linarith [htlo,hTsmall]
      linarith [ht.1]
    · calc
        t ≤ tau := ht.2
        _ < t₀+R/4 := hthi
        _ < t₀+R := by linarith
  let q : ℝ := 1-eta
  let theta : ℝ := (1-lambda)/2
  have hq : 0 < q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have htheta : 0 < theta := by dsimp [theta]; linarith
  have htheta1 : theta < 1 := by dsimp [theta]; linarith
  let Tj : ℕ → ℝ := fun j =>
    c*((q^j*H₀)^(2-p.val))*((sigma^j*rho₀)^p.val)
  have hTjpos : ∀ j, 0 < Tj j := by
    intro j
    dsimp [Tj]
    exact mul_pos (mul_pos hc (Real.rpow_pos_of_pos (mul_pos (pow_pos hq j) hH₀) _))
      (Real.rpow_pos_of_pos (mul_pos (pow_pos hsigma j) hrho₀) _)
  have hstep (j : ℕ) : 2*Tj (j+1) ≤ (1-lambda)*Tj j := by
    dsimp [Tj]
    simpa [q] using PParabolic.Dirichlet.Internal.Resolutivity.Dirichlet.dd34_iteration_clock_step p.val q sigma lambda H₀ rho₀ c j
      hq hsigma hH₀ hrho₀ hc hcond
  have hTbound : ∀ j, Tj j ≤ T₀*theta^j := by
    intro j
    induction j with
    | zero => simp [Tj,T₀,H₀,theta]
    | succ j ih =>
      have hnext : Tj (j+1) ≤ theta*Tj j := by
        have hh := hstep j
        dsimp [theta] at *
        nlinarith
      calc
        Tj (j+1) ≤ theta*Tj j := hnext
        _ ≤ theta*(T₀*theta^j) := mul_le_mul_of_nonneg_left ih htheta.le
        _ = T₀*theta^(j+1) := by rw [pow_succ]; ring
  have hpow : Tendsto (fun j : ℕ => theta^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one htheta.le htheta1
  have hupper : Tendsto (fun j : ℕ => T₀*theta^j) atTop (𝓝 0) := by
    simpa using hpow.const_mul T₀
  have hTjLim : Tendsto Tj atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro a ha
      filter_upwards with j
      exact lt_of_lt_of_le ha (hTjpos j).le
    · intro a ha
      have hevent : ∀ᶠ j : ℕ in atTop, T₀*theta^j < a :=
        hupper.eventually (Iio_mem_nhds ha)
      filter_upwards [hevent] with j hj
      exact lt_of_le_of_lt (hTbound j) hj
  refine ⟨rho₀,hrho₀,hrstar0,?_,?_,?_⟩
  · simpa [T₀,H₀,PParabolic.spaceTimeCylinder,hcubeEq] using hbase
  · intro tau htlo hthi
    simpa [T₀,H₀] using hTauRange tau htlo hthi
  · simpa [Tj,q,H₀] using hTjLim

end Wiener.Resolutivity.Dirichlet
