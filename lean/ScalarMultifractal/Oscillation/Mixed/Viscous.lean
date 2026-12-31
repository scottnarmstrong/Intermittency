module

public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import ScalarMultifractal.Oscillation.Window.Mixed
import IntermittentField.Exponents.Conventions.Frob.Pull
import IntermittentField.Ext.Max.Condition
import ScalarMultifractal.Oscillation.Window.Geometry

/-!
# The mixed estimate at positive viscosity in the molecular regime

`sections/06-pressure.tex:115-119` (proof of Proposition 6.5(a), Step 2): the conditional estimate *The intermittent
field* (11.17) at the order `t`, for the window `9 I` of a cell `I` of scale `-m` anywhere in `D` and the distance
`g = h + ⌈2 log₃(9m + 10)⌉`, which does not depend on the depth `j` (`exists_window_cond`), and the mixed estimate at
`ν > 0` under the molecular condition at `n = -m - j`, `h ≤ j ≤ 8m` (`exists_mixed_viscous`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.Weighted
  AnomalousScaling.Root IntermittentField ScalarMultifractal.Oscillation.Window
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Mixed

/-- The structure functions of the coordinate vectors are equal. -/
private theorem structureFn_single_eq {d : ℕ} (M : ABKModel d) (hrot : IsRotationInvariant M) (t : ℝ) {l n : ℤ}
    (hl : n + 2 ≤ l) (a b : Fin d) : structureFn M (Pi.single a 1) t l n hl = structureFn M (Pi.single b 1) t l n hl := by
  let R : Mat d := Matrix.of fun i k ↦ if i = Equiv.swap a b k then 1 else 0
  have hR : IsSignedPermutationMatrix R := ⟨Equiv.swap a b, fun _ ↦ 1, fun _ ↦ Or.inl rfl, fun _ _ ↦ rfl⟩
  have e : matVecMul R (Pi.single b 1) = Pi.single a 1 := by
    ext i
    simp [matVecMul, R, Pi.single_apply]
  rw [← e, exconv_structureFn_signedPerm M hrot hR]

/-- `4 ≤ ⌈2 log₃(9m + 10)⌉`. -/
private theorem four_le_ceil (m : ℕ) : 4 ≤ ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉ := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h : (2 : ℝ) ≤ Real.logb 3 (9 * (m : ℝ) + 10) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith only [hm])]
    norm_num
    linarith only [hm]
  exact Int.le_ceil_iff.2 (by push_cast; linarith only [h])

/-- **The conditional estimate (11.17) of the window `9 I`**, with the distance `g = h + ⌈2 log₃(9m + 10)⌉`, at the order `t`
and for every coordinate vector `e_a`, in the molecular regime at `n = -m - j`, `j ≥ h`. The coefficient `c_sg` and `j_d`
depend only on the data, `C_{t,γ}` also on `t` and `γ`. -/
theorem exists_window_cond (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csg : ℝ, 0 < csg ∧ ∃ jd : ℕ, 1 ≤ jd ∧ ∃ Cδ : ℝ, ∀ t : ℝ, 1 ≤ t → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ Cpg : ℝ, 0 < Cpg ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m j : ℕ, (blockLength κ γ).toNat ≤ j →
    ∀ g : ℤ, g = (blockLength κ γ).toNat + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉ → 2 - (m : ℤ) + g ≤ 0 →
    molecularRatio M.nu γ cstar (-((m : ℤ) + j) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    ∀ y z : Fin d → ℤ, (∀ i, |latticePt (-(m : ℤ)) y i - (3 : ℝ) ^ (2 - (m : ℤ) + g) * z i| ≤
      (3 : ℝ) ^ (2 - (m : ℤ) + g) / 2) →
    let Qs := cube (latticePt (2 - (m : ℤ) + g) z) (2 - (m : ℤ) + g + jd)
    ∀ a b : Fin d, ∃ G : Set (ℤ → ShellField d),
      MeasurableSet[sigmaGT M (2 - (m : ℤ) + g) ⊔ sigmaLE M (2 - (m : ℤ) + g) Qsᶜ] G ∧
      completedLaw M Gᶜ ≤ ENNReal.ofReal (2 * Real.exp (-(csg * (3 : ℝ) ^ (2 * (1 - γ) * (g : ℝ))))) ∧
      ∀ᵐ ω ∂completedLaw M, ω ∈ G →
        condLExp (sigmaGT M (2 - (m : ℤ) + g) ⊔ sigmaLE M (2 - (m : ℤ) + g) Qsᶜ) (completedLaw M)
          (flatObservable (sigmaBar M) Cδ M.nu (-((m : ℤ) + j)) (Pi.single a 1) t 0 (cellWindow m y)) ω ≤
          ENNReal.ofReal Cpg * structureFn M (Pi.single b 1) t (2 - m) (-((m : ℤ) + j)) (by omega) := by
  obtain ⟨csg, hcsg, jd, hjd, Cδ, -, H⟩ := exmax_cond_window_of_one_le d hd hcstar hκ
  refine ⟨csg, hcsg.1, jd, hjd, Cδ, fun t ht ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H Cδ le_rfl t
  refine ⟨γ₀, hγ₀.1, fun γ hγ hle ↦ ?_⟩
  obtain ⟨Cpg, hCpg, H⟩ := H γ hγ hle
  refine ⟨Cpg, hCpg, ?_⟩
  intro M hM hrot m j hj g hg hl hmol y z hz Qs a b
  have h4 := four_le_ceil m
  obtain ⟨-, G, hG, hGb, hGc⟩ := H t ht le_rfl M hM hrot (-((m : ℤ) + j)) (2 - m) g (by omega) (by omega) hl hmol
    (Pi.single a 1) (by simp [vecNorm]) (cellWindow m y) rfl rfl z hz
  refine ⟨G, hG, hGb, hGc.mono fun ω hω hωG ↦ (hω hωG).trans_eq ?_⟩
  rw [structureFn_single_eq M hrot t _ a b]

/-- **(e.pr.mixed) at `ν > 0`**, to the power `p`, for a cell `I` of scale `-m` which meets a compact `K ⊆ D`, in the
molecular regime at `n = -m - j`, `h ≤ j ≤ 8m`; `b` is any coordinate. `C` does not depend on `K`. -/
theorem exists_mixed_viscous (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ jd : ℕ, 1 ≤ jd ∧ ∀ P t : ℝ, 1 ≤ P → P ≤ t → ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ C : ℝ, 0 < C ∧ ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 → ∃ m₁ : ℕ, ∀ p : ℝ, 1 ≤ p → p ≤ P →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m j : ℕ, m₁ ≤ m → (blockLength κ γ).toNat ≤ j → j ≤ 8 * m →
    ∀ g : ℤ, g = (blockLength κ γ).toNat + ⌈2 * Real.logb 3 (9 * (m : ℝ) + 10)⌉ →
    ∀ y : Fin d → ℤ, (cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)) ∩ K).Nonempty →
    ∀ z : Fin d → ℤ, (∀ i, |latticePt (-(m : ℤ)) y i - (3 : ℝ) ^ (2 - (m : ℤ) + g) * z i| ≤
      (3 : ℝ) ^ (2 - (m : ℤ) + g) / 2) →
    let Us := cube (latticePt (2 - (m : ℤ) + g) z) (2 - (m : ℤ) + g + jd + 4)
    Us ⊆ cube 0 0 ∧ (molecularRatio M.nu γ cstar (-((m : ℤ) + j) + 2) ≤ (blockLength κ γ : ℝ)⁻¹ →
    ∀ (b : Fin d) (ξ : Vec d), vecNorm ξ = 1 →
    ∫⁻ ω, cellMax y (-(m : ℤ)) (-((m : ℤ) + j))
        (fun c ↦ cubeAverage M.nu_pos 0 0 ω (cube c (-((m : ℤ) + j))) ξ) ^ p ∂M.P.toMeasure ≤
      ENNReal.ofReal (C * ((m : ℝ) + 3) ^ ((30 + (d + γ)) * p) * (3 : ℝ) ^ ((d : ℝ) * j * p / t)) *
        structureFn M (Pi.single b 1) t (2 - m) (-((m : ℤ) + j)) (by omega) ^ (p / t) *
        ∫⁻ ω, ENNReal.ofReal (cubeOscillation Us (2 - (m : ℤ) + g + jd + 4)
          (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField M.nu 0 ω)
            (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) ξ 0)) ^ p ∂M.P.toMeasure +
      ENNReal.ofReal ((C * (3 : ℝ) ^ (-(2 * (m : ℝ)))) ^ p)) := by
  obtain ⟨csg, hcsg, jd, hjd, Cδ, HW⟩ := exists_window_cond d hd hcstar hκ
  obtain ⟨γ₁, hγ₁, HM⟩ := exists_mixed_near_of_cond d hd cstar hcstar hjd
  refine ⟨jd, hjd, fun P t hP hPt ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, HW⟩ := HW t (hP.trans hPt)
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle ↦ ?_⟩
  obtain ⟨Cpg, hCpg, HW⟩ := HW γ hγ (hle.trans (min_le_right _ _))
  obtain ⟨C, hC, HM⟩ := HM γ hγ (hle.trans (min_le_left _ _)) P t hP hPt (blockLength κ γ).toNat csg Cpg hcsg hCpg
  refine ⟨C, hC, fun K hK hKD ↦ ?_⟩
  obtain ⟨m₁, HM⟩ := HM K hK hKD
  obtain ⟨m₂, hm₂⟩ := exists_scale_le (blockLength κ γ).toNat jd 0
  refine ⟨max m₁ m₂, ?_⟩
  intro p hp hpP M hM hrot m j hm hhj hj g hg y hy z hz Us
  obtain ⟨hU, HM⟩ := HM p hp hpP M hM hrot m j ((le_max_left _ _).trans hm) hj g hg y hy z hz
  have hs := hm₂ m ((le_max_right _ _).trans hm) g hg
  exact ⟨hU, fun hmol b ξ hξ ↦ HM Cδ (Pi.single b 1)
    (fun a ↦ HW M hM hrot m j hhj g hg (by omega) hmol y z hz a b) ξ hξ⟩

end ScalarMultifractal.Oscillation.Mixed
