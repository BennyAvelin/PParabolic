/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module
public import PParabolic.Equation.Weak.AveragedResidual.PairingLimits
public import PParabolic.Equation.Weak.AveragedResidual.BackwardFlux
public import PParabolic.Equation.Weak.AveragedResidual.ResidualComposition
namespace Wiener
end Wiener
namespace Wiener.LocalEnergy
end Wiener.LocalEnergy
namespace Wiener.LocalEnergy.Weak
end Wiener.LocalEnergy.Weak
namespace Wiener.LocalEnergy.Weak.AveragedResidual
end Wiener.LocalEnergy.Weak.AveragedResidual


/-! Joint passage to the zero Steklov width after the source residual has been
composed with the capped mixed test. -/
public section
noncomputable section
open Filter
open scoped Topology

namespace Wiener.LocalEnergy.Weak.AveragedResidual

/-- If the finite-width residual is nonpositive, the sum of its time, spatial
flux, and reaction terms remains nonpositive after their separate CAPW limits. -/
theorem _root_.PParabolic.Equation.Internal.LocalEnergy.Weak.AveragedResidual.tendsto_residual_sum_nonpos
    {ι : Type*} {l : Filter ι} [l.NeBot] {T F R : ι → ℝ} {T₀ F₀ R₀ : ℝ}
    (hres : ∀ᶠ i in l, T i + F i - R i ≤ 0)
    (hT : Tendsto T l (𝓝 T₀)) (hF : Tendsto F l (𝓝 F₀))
    (hR : Tendsto R l (𝓝 R₀)) :
    T₀ + F₀ - R₀ ≤ 0 := by
  have hsum : Tendsto (fun i => T i+F i-R i) l (𝓝 (T₀+F₀-R₀)) :=
    hT.add hF |>.sub hR
  exact le_of_tendsto hsum hres

end Wiener.LocalEnergy.Weak.AveragedResidual
end
