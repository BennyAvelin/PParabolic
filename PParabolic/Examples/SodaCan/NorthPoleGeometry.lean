/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/

module

public import Mathlib.Analysis.Normed.Module.Connected
public import PParabolic.Examples.SodaCan.Geometry
public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms

/-!
North-pole geometry for the source soda can at `l = 2`, `θ = 1`.

The parameterization in `cuspDomain_two_isPathConnected` is adapted from
donor commit `e0a0e55b3934b70929110985784dc407477af8d3`, original path
`formal/SodaCan/NorthPoleGeometry.lean`, declaration
`SodaCan.isPathConnected_sodaCan`. At the consumed specialization it is the
annulus/punctured-ball parameterization used for v1, main.tex:743-745.
The explicit ball calculation follows v1, main.tex:745-752.
-/

public section

open Lean Elab Command
open Set
open scoped Topology

namespace PParabolic.Examples.SodaCan

private theorem spatialLength_eq_zero_iff {n : ℕ} (x : PParabolic.Space n) :
    PParabolic.spatialLength x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hnorm : ‖PParabolic.HilbertVec.ofVec x‖ = 0 := by
      calc
        ‖PParabolic.HilbertVec.ofVec x‖ = PParabolic.spatialLength x :=
          (PParabolic.Analysis.spatialLength_eq_norm x).symm
        _ = 0 := hx
    have hvec : PParabolic.HilbertVec.ofVec x = 0 := norm_eq_zero.mp hnorm
    apply funext
    intro i
    have hcoord := congrArg (fun v : PParabolic.HilbertVec n => v.toVec i) hvec
    simpa [PParabolic.HilbertVec.toVec, PParabolic.HilbertVec.ofVec] using hcoord
  · rintro rfl
    simp [PParabolic.spatialLength]

private theorem spatialLength_pos_of_ne_zero {n : ℕ} {x : PParabolic.Space n}
    (hx : x ≠ 0) : 0 < PParabolic.spatialLength x := by
  have hne : PParabolic.spatialLength x ≠ 0 := fun h =>
    hx ((spatialLength_eq_zero_iff x).mp h)
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hne)

/-- The `l = 2`, `θ = 1` cusp is path connected in dimensions at least two.
Its parameters are a nonzero direction, a radius in `(0,1)`, and a height
fraction in `(0,1)`. -/
theorem cuspDomain_two_isPathConnected {n : ℕ} (hn : 2 ≤ n) :
    IsPathConnected (PParabolic.Examples.cuspDomain (n := n) 2 1) := by
  have hrank : 1 < Module.rank ℝ (PParabolic.Space n) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    simpa [PParabolic.Space] using (show 1 < n by omega)
  let I : Set ℝ := Ioo 0 1
  let E : Set (PParabolic.Space n × (ℝ × ℝ)) :=
    ({0}ᶜ : Set (PParabolic.Space n)) ×ˢ (I ×ˢ I)
  let F : PParabolic.Space n × (ℝ × ℝ) → PParabolic.Space n × ℝ := fun w =>
    ((w.2.1 / PParabolic.spatialLength w.1) • w.1,
      -(w.2.1 ^ 2) * w.2.2)
  have hI : IsPathConnected I := by
    dsimp [I]
    exact (convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num, by norm_num⟩
  have hE : IsPathConnected E := by
    dsimp [E, I]
    exact (isPathConnected_compl_singleton_of_one_lt_rank hrank 0).prod
      (hI.prod hI)
  have hF : ContinuousOn F E := by
    intro w hw
    have hx : w.1 ≠ 0 := by simpa using hw.1
    have hlen : PParabolic.spatialLength w.1 ≠ 0 := by
      intro h
      exact hx ((spatialLength_eq_zero_iff w.1).mp h)
    have hρ : Continuous (fun v : PParabolic.Space n × (ℝ × ℝ) => v.2.1) :=
      continuous_fst.comp continuous_snd
    have hlength : Continuous
        (fun v : PParabolic.Space n × (ℝ × ℝ) => PParabolic.spatialLength v.1) :=
      PParabolic.Analysis.continuous_spatialLength.comp continuous_fst
    have hheight : Continuous (fun v : PParabolic.Space n × (ℝ × ℝ) => v.2.2) :=
      continuous_snd.comp continuous_snd
    apply ContinuousAt.continuousWithinAt
    exact ((hρ.continuousAt.div hlength.continuousAt hlen).smul
      continuous_fst.continuousAt).prodMk
        ((hρ.pow 2).neg.mul hheight).continuousAt
  have himage : F '' E = PParabolic.Examples.cuspDomain (n := n) 2 1 := by
    apply Subset.antisymm
    · rintro z ⟨w, hw, rfl⟩
      have hx : w.1 ≠ 0 := by simpa using hw.1
      have hlenPos : 0 < PParabolic.spatialLength w.1 :=
        spatialLength_pos_of_ne_zero hx
      have hspace :
          PParabolic.spatialLength
            ((w.2.1 / PParabolic.spatialLength w.1) • w.1) = w.2.1 := by
        rw [PParabolic.Analysis.spatialLength_smul,
          abs_of_pos (div_pos hw.2.1.1 hlenPos), div_mul_cancel₀ _ hlenPos.ne']
      have htime : -(F w).2 = w.2.1 ^ 2 * w.2.2 := by
        dsimp [F]
        ring
      change 0 < -(F w).2 ∧
        -(F w).2 < 1 * PParabolic.spatialLength (F w).1 ^ 2 ∧
        1 * PParabolic.spatialLength (F w).1 ^ 2 < 1
      rw [htime, hspace, one_mul]
      rcases hw.2 with ⟨⟨hr, hr1⟩, ⟨hs, hs1⟩⟩
      have hrSq : w.2.1 ^ 2 < 1 := by
        calc
          w.2.1 ^ 2 < w.2.1 := by
            calc
              w.2.1 ^ 2 = w.2.1 * w.2.1 := by ring
              _ < 1 * w.2.1 := mul_lt_mul_of_pos_right hr1 hr
              _ = w.2.1 := by ring
          _ < 1 := hr1
      refine ⟨by positivity, ?_, ?_⟩
      · simpa only [Real.rpow_ofNat, mul_one] using
          mul_lt_mul_of_pos_left hs1 (sq_pos_of_pos hr)
      · simpa only [Real.rpow_ofNat] using hrSq
    · intro z hz
      have hgeometry := PParabolic.Examples.sodaCan_geometry_all_parameters
        hn 2 1 (by norm_num) (by norm_num)
      have hz' : 0 < -z.2 ∧ -z.2 < PParabolic.spatialLength z.1 ^ 2 ∧
          PParabolic.spatialLength z.1 ^ 2 < 1 := by
        simpa only [Set.mem_ofPred_eq, PParabolic.Examples.cuspDomain, one_mul,
          Real.rpow_ofNat] using hz
      rcases hz' with ⟨ht0, htcusp, hside⟩
      have hrPos : 0 < PParabolic.spatialLength z.1 := by
        by_contra h
        have hrZero : PParabolic.spatialLength z.1 = 0 :=
          le_antisymm (le_of_not_gt h) (Real.sqrt_nonneg _)
        rw [hrZero] at htcusp
        nlinarith
      have hx : z.1 ≠ 0 := by
        intro hx
        have : PParabolic.spatialLength (0 : PParabolic.Space n) = 0 := by
          simp [PParabolic.spatialLength]
        rw [hx, this] at hrPos
        exact (lt_irrefl 0) hrPos
      have hradius_le_one : PParabolic.spatialLength z.1 ≤ 1 :=
        (hgeometry.2.2.2.1 z (subset_closure hz)).2.2
      have hradius_ne_one : PParabolic.spatialLength z.1 ≠ 1 := by
        intro heq
        rw [heq] at hside
        norm_num at hside
      have hr1 : PParabolic.spatialLength z.1 < 1 := by
        exact lt_of_le_of_ne hradius_le_one hradius_ne_one
      let s := -z.2 / PParabolic.spatialLength z.1 ^ 2
      have hs : 0 < s := div_pos ht0 (sq_pos_of_pos hrPos)
      have hs1 : s < 1 := (div_lt_one (sq_pos_of_pos hrPos)).2 htcusp
      refine ⟨(z.1, PParabolic.spatialLength z.1, s), ?_, ?_⟩
      · refine ⟨?_, ⟨hrPos, hr1⟩, ⟨hs, hs1⟩⟩
        simpa using hx
      · apply Prod.ext
        · dsimp [F]
          rw [div_self hrPos.ne', one_smul]
        · dsimp [F, s]
          field_simp [hrPos.ne']
  rw [← himage]
  exact hE.image' hF

/-- The closed Euclidean space-time ball centered at `(0,-1/2)` with radius
`1/2` lies strictly outside the `l = 2`, `θ = 1` cusp. -/
theorem northPoleBall_subset_compl {n : ℕ} :
    {z : PParabolic.Space n × ℝ |
      PParabolic.spatialLength (z.1 - (0 : PParabolic.Space n)) ^ 2 +
        (z.2 - (-1 / 2 : ℝ)) ^ 2 ≤ (1 / 2 : ℝ) ^ 2} ⊆
      (PParabolic.Examples.cuspDomain (n := n) 2 1)ᶜ := by
  intro z hz hzCusp
  have hball : PParabolic.spatialLength z.1 ^ 2 + (z.2 + 1 / 2) ^ 2 ≤
      (1 / 2 : ℝ) ^ 2 := by
    have hcenter : z.2 - (-1 / 2 : ℝ) = z.2 + 1 / 2 := by ring
    simpa only [Set.mem_ofPred_eq, sub_zero, hcenter] using hz
  have hradial :
      PParabolic.spatialLength z.1 ^ 2 + z.2 ^ 2 ≤ -z.2 := by
    nlinarith [hball]
  have hzCusp' : 0 < -z.2 ∧ -z.2 < PParabolic.spatialLength z.1 ^ 2 ∧
      PParabolic.spatialLength z.1 ^ 2 < 1 := by
    simpa only [Set.mem_ofPred_eq, PParabolic.Examples.cuspDomain, one_mul,
      Real.rpow_ofNat] using hzCusp
  exact (not_lt_of_ge (by nlinarith [hradial, sq_nonneg z.2])) hzCusp'.2.1

end PParabolic.Examples.SodaCan

private meta def isSC7NorthPoleGeometryDeclaration (name : Name) : Bool :=
  let s := name.toString
  s == "PParabolic.Examples.SodaCan.cuspDomain_two_isPathConnected" ||
    s == "PParabolic.Examples.SodaCan.northPoleBall_subset_compl" ||
    s.startsWith "_private.PParabolic.Examples.SodaCan.NorthPoleGeometry."

elab "assert_sc7_northPoleGeometry_axioms" : command => do
  let declarations := (← getEnv).constants.toList.filterMap fun (name, _) =>
    if isSC7NorthPoleGeometryDeclaration name then some name else none
  let names := declarations.map Name.toString
  for suffix in ["spatialLength_eq_zero_iff", "spatialLength_pos_of_ne_zero"] do
    unless names.any (fun s => s.endsWith suffix) do
      throwError m!"SC7 NorthPole geometry axiom scan did not find private helper {suffix}"
  let required := [
    "PParabolic.Examples.SodaCan.cuspDomain_two_isPathConnected",
    "PParabolic.Examples.SodaCan.northPoleBall_subset_compl"]
  for name in required do
    unless names.contains name do
      throwError m!"SC7 NorthPole geometry axiom scan did not find {name}"
  let permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for name in declarations do
    let axioms ← Lean.collectAxioms name
    let unexpected := axioms.toList.filter (fun ax => !permitted.contains ax)
    unless unexpected.isEmpty do
      throwError m!"{name} depends on disallowed axioms: {unexpected}"
  logInfo m!"SC7 NorthPole geometry allowlist passed for {declarations.length} declarations including its two private helpers"

assert_sc7_northPoleGeometry_axioms
