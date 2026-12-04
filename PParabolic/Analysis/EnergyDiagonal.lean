/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.EnergyDiagonal
end Wiener.EnergyDiagonal


/-! Energy passage under strong convergence, a norm-liminf bound, and an exact
limiting identity. Product work convergence follows from strong L2 convergence.
The real terms need not be positive. -/

public section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace Wiener.EnergyDiagonal

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Strong convergence of both real L2 classes gives convergence of their
actual product integrals, for an arbitrary measure, including zero measure. -/
private theorem tendsto_integral_mul_of_L2
    {l : Filter ι} {f g : ι → Lp ℝ 2 μ} {F G : Lp ℝ 2 μ}
    (hf : Tendsto f l (𝓝 F)) (hg : Tendsto g l (𝓝 G)) :
    Tendsto (fun j => ∫ x, f j x * g j x ∂μ) l
      (𝓝 (∫ x, F x * G x ∂μ)) := by
  simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm] using
    (hf.inner hg : Tendsto (fun j => inner ℝ (f j) (g j)) l (𝓝 (inner ℝ F G)))

/-- The raw representatives have the same work limit as their genuine L2
classes. The two `coeFn_toLp` bridges are used inside the proof. -/
theorem _root_.PParabolic.Analysis.Internal.EnergyDiagonal.tendsto_integral_mul_of_toLp
    {l : Filter ι} {f g : ι → α → ℝ} {F G : α → ℝ}
    (hf : ∀ j, MemLp (f j) 2 μ) (hg : ∀ j, MemLp (g j) 2 μ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (hflim : Tendsto (fun j => (hf j).toLp (f j)) l (𝓝 (hF.toLp F)))
    (hglim : Tendsto (fun j => (hg j).toLp (g j)) l (𝓝 (hG.toLp G))) :
    Tendsto (fun j => ∫ x, f j x * g j x ∂μ) l
      (𝓝 (∫ x, F x * G x ∂μ)) := by
  have heq (j : ι) :
      (∫ x, (hf j).toLp (f j) x * (hg j).toLp (g j) x ∂μ) =
        ∫ x, f j x * g j x ∂μ :=
    integral_congr_ae ((hf j).coeFn_toLp.mul (hg j).coeFn_toLp)
  have hlimit : (∫ x, hF.toLp F x * hG.toLp G x ∂μ) =
      ∫ x, F x * G x ∂μ := integral_congr_ae (hF.coeFn_toLp.mul hG.coeFn_toLp)
  simpa only [heq, hlimit] using Wiener.EnergyDiagonal.tendsto_integral_mul_of_L2 hflim hglim

/-- Raw L2 seminorm convergence supplies genuine class convergence before
passing to the actual product integral. No product-work limit is a premise. -/
theorem _root_.PParabolic.Analysis.Internal.EnergyDiagonal.tendsto_integral_mul_of_eLpNorm
    {l : Filter ι} {f g : ι → α → ℝ} {F G : α → ℝ}
    (hf : ∀ j, MemLp (f j) 2 μ) (hg : ∀ j, MemLp (g j) 2 μ)
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (hflim : Tendsto (fun j => eLpNorm (f j - F) 2 μ) l (𝓝 0))
    (hglim : Tendsto (fun j => eLpNorm (g j - G) 2 μ) l (𝓝 0)) :
    Tendsto (fun j => ∫ x, f j x * g j x ∂μ) l
      (𝓝 (∫ x, F x * G x ∂μ)) := by
  apply PParabolic.Analysis.Internal.EnergyDiagonal.tendsto_integral_mul_of_toLp hf hg hF hG
  · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf F hF).mpr hflim
  · exact (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg G hG).mpr hglim

/-- The finite energy inequality, convergent right-hand terms, a genuine
norm-liminf lower bound and the exact limit identity imply the eventual
upper bound for the remaining energy. This is the internal diagonal passage,
not an additional premise for original-data evolution existence. -/
theorem _root_.PParabolic.Analysis.Internal.EnergyDiagonal.eventually_energy_le_of_limit_identity
    {l : Filter ι} {eSeq aSeq bSeq sSeq : ι → ℝ} {e a b s : ℝ}
    (hfinite : ∀ j, bSeq j + eSeq j ≤ aSeq j + sSeq j)
    (ha : Tendsto aSeq l (𝓝 a)) (hs : Tendsto sSeq l (𝓝 s))
    (hb : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in l, b ≤ bSeq j + δ)
    (henergy : b + e = a + s) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in l, eSeq j ≤ e + ε := by
  intro ε hε
  have hthird : 0 < ε / 3 := by linarith only [hε]
  have ha' : ∀ᶠ j in l, aSeq j < a + ε / 3 :=
    ha.eventually (gt_mem_nhds (by linarith only [hε] : a < a + ε / 3))
  have hs' : ∀ᶠ j in l, sSeq j < s + ε / 3 :=
    hs.eventually (gt_mem_nhds (by linarith only [hε] : s < s + ε / 3))
  filter_upwards [ha', hs', hb (ε / 3) hthird] with j haj hsj hbj
  have hj := hfinite j
  linarith only [haj, hsj, hbj, hj, henergy]

end Wiener.EnergyDiagonal
