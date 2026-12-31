module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import QuenchedIntermittency.Lower.Cells.Good
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Pythagoras
import IntermittentField.Frozen.pathError_eq_cubeError
import ScalarMultifractal.Forced.Cube.Cutoff
import ScalarMultifractal.Forced.Cube.Slope

/-! # Energy, overlap and excess of a cell, with a load (Lemma 13.5(a))

Source: `sections/14-forced.tex:149-154`. On a cell `Q = x + □_l` with the top errors (T1), let `u`
solve `-∇·a_m∇u = ∇·F` on `V = x + □_{l+2+b}` with a load of size at most `Φ`. The energy of `Q` is
bounded by the slope of `u` on `x + □_{l+2}` and by `M(V; u) + ε₂⁻¹ Φ` (Lemma 13.2(c), (d) and Lemma
13.3), and `M(V; u)` by the energy of `V`. The load is absorbed through `Φ = ε₂ (ε₂⁻¹ Φ)`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (isDivFormWeakSolutionOn_restrict)
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- **Energy, overlap and excess of a cell with a load.** The constants `B, C_c, Γ` depend on `d`
and `c_*` only; then, for the tolerance `ε₁`, come the depth `b` and the top tolerance `ε_max`. -/
theorem loadedCell_fit (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ B Cc Γ : ℝ, 0 < B ∧ 0 < Cc ∧ 0 < Γ ∧
    ∀ ε₁ : ℝ, 0 < ε₁ → ∃ (b : ℕ) (εmax : ℝ), 4 ≤ b ∧ εmax ∈ Set.Ioc (0 : ℝ) (1 / 4) ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ Γ →
    ∀ {ε₂ : ℝ}, 0 < ε₂ → ε₂ ≤ εmax → ∀ (ω : ℤ → ShellField d) {l m : ℤ} {z : Fin d → ℤ},
      l + 2 + b ≤ m → LowTopErrors M ω ε₂ b l z →
      let x := latticePt l z
      let L := l + 2 + (b : ℤ)
      ∀ (u : H1Function (cube x L)) (F : Vec d → Vec d) (Φ : ℝ), 0 ≤ Φ → MemVectorL2 (cube x L) F →
      IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube x L) u F →
      (∀ r ∈ Finset.Icc (l + 2) L, sizeDelta (sigmaBar M) r (cube x r) F ≤ ENNReal.ofReal Φ) →
      let T := cubeOscillation (cube x L) L u.toFun + ε₂⁻¹ * Φ
      sigmaBar M (l + 2) * cubeOscillation (cube x L) L u.toFun ^ 2 ≤
          B * (volumeAverage (cube x L) (fun y ↦ M.nu * vecNormSq (u.grad y)) +
            sigmaBar M (l + 2) * Φ ^ 2) ∧
      affineExcessScaled (l + 2) (cube x (l + 2)) u.toFun ≤ ε₁ * T ∧
      ∀ (c : ℝ) (ζ : Vec d), IsAffineMinimizer (cube x (l + 2)) u.toFun c ζ →
        volumeAverage (cube x l) (fun y ↦ M.nu * vecNormSq (u.grad y)) ≤
          16 * Cc * (sigmaBar M (l + 2) * (1 / 12 * vecNorm ζ ^ 2 + ε₁ ^ 2 * T ^ 2)) := by
  obtain ⟨k, ε, Cexc, Cs, -, hε, hCe, hCs, Hslope⟩ := foCube_slope d
  obtain ⟨γ0, hγ0, Hslope⟩ := Hslope hcstar
  obtain ⟨C, hC, Henergy⟩ := loadedCube_osc_energy d
  refine ⟨Cs, C / 8, γ0, by positivity, by positivity, hγ0, fun ε₁ hε₁ ↦ ?_⟩
  -- the depth `b`: `C_s 3^{-b/4} ≤ ε₁/2`
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε₁ / (2 * Cs) by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num) : (3 : ℝ) ^ (-(1 / 4) : ℝ) < 1)
  let b := N + (k + 4)
  have hb : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have hdecay : (3 : ℝ) ^ (-((b : ℝ) / 4)) ≤ ε₁ / (2 * Cs) := by
    rw [show -((b : ℝ) / 4) = -(1 / 4) * (b : ℕ) by ring, Real.rpow_mul_natCast three_pos.le]
    exact (pow_le_pow_of_le_one (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      (by norm_num))
      (Nat.le_add_right N _)).trans hN.le
  refine ⟨b, min (1 / 4) (min ε (min (Cexc * b)⁻¹ (min ε₁ (ε₁ / (2 * Cs))))), by omega,
    ⟨lt_min (by norm_num) (lt_min hε.1 (lt_min (by positivity) (lt_min hε₁ (by positivity)))),
      min_le_left ..⟩, ?_⟩
  intro γ M hM hγ ε₂ hε₂ hε₂m ω l m z hlm htop x L u F Φ hΦ hF hu hload T
  simp only [le_min_iff] at hε₂m
  obtain ⟨-, h1, h2, h3, h4⟩ := hε₂m
  have hσ : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
  have hT : 0 ≤ T :=
    add_nonneg (mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _))
    (by positivity)
  obtain ⟨hosc, -, hexc⟩ := Hslope M hM hγ b ε₂ (by omega) ⟨hε₂, h1⟩
    ((le_inv_mul_iff₀ (by positivity)).1 (by rwa [mul_one])) ω l m z hlm htop u F Φ hΦ hF hu hload
  have hexc' : affineExcessScaled (l + 2) (cube x (l + 2)) u.toFun ≤ ε₁ * T := by
    refine hexc.trans (mul_le_mul_of_nonneg_right ?_ hT)
    calc _ ≤ Cs * (ε₁ / (2 * Cs) + ε₁ / (2 * Cs)) := by gcongr
      _ = ε₁ := by field_simp; ring
  refine ⟨hosc, hexc', fun c ζ hζ ↦ ?_⟩
  -- Caccioppoli on `x + □_{l+2}`
  have hWL : l + 2 ≤ L := by omega
  have hl : l + 2 ∈ Finset.Icc (l + 2) L := Finset.mem_Icc.2 ⟨le_rfl, hWL⟩
  have hsub := TwoLevel.chainA_cube_subset x hWL
  have hopen := (compare_cube_domain x (l + 2)).1.isOpen
  have ⟨_, hen⟩ := Henergy M ω x (hWL.trans hlm)
    ((htop _ hl m (hWL.trans hlm)).trans (h1.trans hε.2))
    (u.restrict hopen hsub) F (hF.mono_measure (Measure.restrict_mono hsub le_rfl))
    (isDivFormWeakSolutionOn_restrict hopen hsub hu) Φ hΦ (hload _ hl)
  rw [show l + 2 - 2 = l by ring] at hen
  have hp := (TwoLevel.two_pyth (TwoLevel.isBox_cube x (l + 2))
    (u.memL2.mono_measure (Measure.restrict_mono hsub le_rfl)) hζ).2
  have hE0 : 0 ≤ affineExcessScaled (l + 2) (cube x (l + 2)) u.toFun :=
    mul_nonneg (zpow_nonneg three_pos.le _) (affineExcessRaw_nonneg _ _)
  have hE := pow_le_pow_left₀ hE0 hexc' 2
  have hΦT : Φ ≤ ε₁ * T := by
    refine (?_ : Φ ≤ ε₂ * T).trans (mul_le_mul_of_nonneg_right h3 hT)
    rw [mul_add, mul_inv_cancel_left₀ hε₂.ne']
    exact le_add_of_nonneg_left (mul_nonneg hε₂.le
      (mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)))
  have hΦ2 := pow_le_pow_left₀ hΦ hΦT 2
  rw [mul_pow] at hE hΦ2
  rw [← vecNorm_sq_eq_vecNormSq] at hp
  refine hen.trans ?_
  calc _ ≤ C * (sigmaBar M (l + 2) * (2 * (1 / 12 * vecNorm ζ ^ 2 + ε₁ ^ 2 * T ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hσ.le)
          (by linarith only [hC])
        refine (add_le_add hp le_rfl).trans ?_
        linarith only [hE, hΦ2, sq_nonneg (vecNorm ζ)]
    _ = _ := by ring

end ScalarMultifractal.Forced
