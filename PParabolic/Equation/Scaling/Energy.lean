/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import PParabolic.Equation.Scaling.SpatialGradient
public import PParabolic.Equation.Scaling.Norms
import Mathlib.Tactic.Linarith
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Scaling
end Wiener.LocalEnergy.Scaling


/-! Transport of raw local Sobolev energy, with all membership fields derived. -/

public section
noncomputable section
open Set MeasureTheory
namespace Wiener.LocalEnergy.Scaling
variable {n : ℕ}

/-- A full energy window transports by spatial and temporal change of variables. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.hasEnergyOn_scaled {p : PParabolic.Exponent} {D : Set (PParabolic.Space n)} {b c : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p D b c u g)
    (x0 : PParabolic.Space n) (t0 : ℝ) {R T K : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hK : 0 < K) :
    PParabolic.Equation.LocalEnergy.Weak.HasEnergyOn p (PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' D) ((b-t0)/T) ((c-t0)/T)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u) (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K g) := by
  have hv := (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpaceTime_iff x0 t0 hR hT D (Ioo b c) u p.q).2 h.value_memLp
  have hg := (PParabolic.Equation.Internal.LocalEnergy.Scaling.memLp_affineSpaceTime_iff x0 t0 hR hT D (Ioo b c) g p.q).2 h.gradient_memLp
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv t0 hT] at hv hg
  refine ⟨?_, ?_, ?_⟩
  · exact hv.const_smul K⁻¹
  · exact hg.const_smul (R / K)
  · have hs := (PParabolic.Equation.Internal.LocalEnergy.Scaling.ae_affineTime_iff t0 hT (Ioo b c) (fun t =>
      PParabolic.FunctionSpaces.HasWeakGradientOn D (fun x => u (x,t)) (fun x i => g (x,t) i))).2 h.weakGradient
    rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv t0 hT] at hs
    filter_upwards [hs] with s hs
    exact PParabolic.Equation.Internal.LocalEnergy.Scaling.hasWeakGradientOn_scaled hs x0 hR hK

/-- Raw local energy transports without a temporal regularity assumption. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Scaling.hasLocalEnergy_scaled {p : PParabolic.Exponent}
    {D : Set (PParabolic.Space n)} (_hD : IsOpen D) {b c : ℝ}
    {u : PParabolic.Space n × ℝ → ℝ} {g : PParabolic.Space n × ℝ → PParabolic.HilbertVec n}
    (h : PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p D b c u g)
    (x0 : PParabolic.Space n) (t0 : ℝ) {R T K : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hK : 0 < K) :
    PParabolic.Equation.Internal.LocalEnergy.Weak.HasLocalEnergy p ((fun y => x0 + R • y) ⁻¹' D)
      ((b - t0) / T) ((c - t0) / T)
      (PParabolic.Equation.Internal.LocalEnergy.Scaling.scaledValue x0 t0 R T K u) (PParabolic.Equation.LocalEnergy.Scaling.scaledGradient x0 t0 R T K g) := by
  have hv := (PParabolic.Equation.Internal.LocalEnergy.Scaling.aestronglyMeasurable_affineSpaceTime_iff x0 t0 hR hT D (Ioo b c) u).2
    h.value_aestronglyMeasurable
  have hg := (PParabolic.Equation.Internal.LocalEnergy.Scaling.aestronglyMeasurable_affineSpaceTime_iff x0 t0 hR hT D (Ioo b c) g).2
    h.gradient_aestronglyMeasurable
  rw [PParabolic.Equation.Internal.LocalEnergy.Scaling.affineTime_preimage_Ioo_inv t0 hT] at hv hg
  refine ⟨hv.const_smul K⁻¹, hg.const_smul (R / K), ?_⟩
  intro U hU hUc hUD a d hba had hdc
  let e := PParabolic.Equation.LocalEnergy.Scaling.affineSpaceHomeomorph x0 hR
  have hopen : IsOpen (e '' U) := e.isOpenMap U hU
  have hcomp : IsCompact (closure (e '' U)) := by
    rw [← e.image_closure]
    exact hUc.image e.continuous
  have hsub : closure (e '' U) ⊆ D := by
    rw [← e.image_closure]
    rintro x ⟨y, hy, rfl⟩
    exact hUD hy
  have hba' : b < t0 + T * a := by
    have hlt := (div_lt_iff₀ hT).1 hba
    linarith only [hlt]
  have had' : t0 + T*a < t0 + T*d := add_lt_add_right (mul_lt_mul_of_pos_left had hT) t0
  have hdc' : t0 + T*d < c := by
    have hlt := (lt_div_iff₀ hT).1 hdc
    linarith only [hlt]
  have hw := h.localEnergy (e '' U) hopen hcomp hsub
    (t0 + T*a) (t0 + T*d) hba' had' hdc'
  have ht := PParabolic.Equation.Internal.LocalEnergy.Scaling.hasEnergyOn_scaled hw x0 t0 hR hT hK
  have hu : PParabolic.Equation.LocalEnergy.Scaling.affineSpace x0 R ⁻¹' (e '' U) = U := e.injective.preimage_image U
  have ha : (t0 + T*a-t0)/T = a := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hT.ne']
  have hd : (t0 + T*d-t0)/T = d := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hT.ne']
  rw [hu, ha, hd] at ht
  exact ht

end Wiener.LocalEnergy.Scaling
