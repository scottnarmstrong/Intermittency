module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Algsuperdiff.Section3.Annealed.RunningDiffusivity.Definition
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.Root.CountA.Cover
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.Prelim.HomogModel.Diffusivity

/-!
# Shell moments for partition forcing

The enlarged cube requires at most a constant times (3^{d(i-k)_+})
shell-scale cubes. Its logarithmic covering cost therefore enters under a square root.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.FirstOrder AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.Block

private theorem blk_forcing_shell_cover {d : ℕ} (y : Vec d) {i k : ℤ} (hki : k ≤ i) :
    foNbhd k (cube y i) ⊆ cube y (i + 2) := by
  rintro _ ⟨u, hu, v, hv, rfl⟩
  rw [chain_mem_cube] at hu ⊢
  intro j
  have hj := abs_lt.2 (hv j (Set.mem_univ _))
  have hk : (3 : ℝ) ^ (k + 1) ≤ (3 : ℝ) ^ (i + 1) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  change |u j + v j - y j| < _
  rw [show u j + v j - y j = u j - y j + v j by ring]
  refine (abs_add_le ..).trans_lt ?_
  have hv' := hj.trans_le hk
  simp only [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one] at hv' ⊢
  norm_num only [zpow_ofNat] at hv' ⊢
  linarith only [hu j, hv', zpow_pos (three_pos : (0 : ℝ) < 3) i]

/-- The normalized size of a fresh shell on the forcing neighbourhood
has the moment bound used in Step 3 of the block estimate. -/
theorem blk_exists_forcing_shell_moment (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d),
      IsShellModel M γ cstar → 0 < γ → γ ≤ γ₀ →
      ∀ (L m : ℤ) (g : ℕ), m - L = g → (3 : ℝ) ^ (γ * (g + 2 : ℝ)) ≤ 2 →
      ∀ (y : Vec d) (i k : ℤ), i ≤ m → L < k → k ≤ m →
      ∀ q : ℝ, 1 ≤ q →
        eLpNorm (fun ω : ℤ → ShellField d ↦ (Annealed.sigmaBar M L : ℝ)⁻¹ *
          (Root.shellSize 0 k (foNbhd k (cube y i)) (ω k)).toReal)
          (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt ((q + g) * γ)) := by
  obtain ⟨Cs, hCs, hs⟩ := Root.eLpNorm_shellSize_le
  obtain ⟨_, _, hd⟩ := Prelim.effectiveDiffusivity_comparisons d
  obtain ⟨δ, hδ, hd⟩ := hd cstar hcstar
  let D := 1 + 2 * (d : ℝ) * Real.log 3
  have hD : 0 < D := by
    dsimp only [D]
    have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    positivity
  have hCs0 : 0 < Cs := zero_lt_one.trans_le hCs
  let C := (3 * cstar ^ (-(1 / 2) : ℝ)) * Cs * (1 + Real.sqrt D)
  refine ⟨C, δ, by dsimp only [C]; positivity, hδ.1, ?_⟩
  intro γ M hM hγ hγδ L m g hg hsmall y i k him hkL hkm q hq
  let l := max i k + 2
  obtain ⟨z, hz⟩ := Root.exists_countA_cube_cover y l k
  have hsub : cube y i ⊆ cube y (max i k) := chainA_cube_subset y (le_max_left _ _)
  have hcover : foNbhd k (cube y i) ⊆ ⋃ j, closure (cube (z j) k) :=
    (Set.add_subset_add_right hsub).trans ((blk_forcing_shell_cover _ (le_max_right i k)).trans hz)
  let n : ℕ := 3 ^ (d * (l - k).toNat)
  have hnk : (l - k).toNat ≤ g + 2 := by dsimp only [l]; omega
  have hlog : Real.log (1 + (n : ℝ)) ≤ D * (q + g) := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by dsimp only [n]; exact one_le_pow₀ (by decide))
    have hlog' := Real.log_le_log (show (0 : ℝ) < 1 + n by positivity)
      (show 1 + (n : ℝ) ≤ 2 * n by linarith only [hn])
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog'
    have hlogn : Real.log (n : ℝ) = Real.log 3 * ((d : ℝ) * (l - k).toNat) := by
      dsimp only [n]
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]
      ring_nf
    rw [hlogn] at hlog'
    have hf : 0 ≤ (d : ℝ) * Real.log 3 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
      positivity
    have hgR : ((l - k).toNat : ℝ) ≤ 2 * (q + g) := by
      have : ((l - k).toNat : ℝ) ≤ (g : ℝ) + 2 := by exact_mod_cast hnk
      linarith [Nat.cast_nonneg (α := ℝ) g]
    have h2 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (2 : ℝ) ≠ 1)
    have h := mul_le_mul_of_nonneg_left hgR hf
    dsimp only [D]
    linarith only [hlog', h2, h, hq, Nat.cast_nonneg (α := ℝ) g]
  let S := fun ω : ℤ → ShellField d ↦ Root.shellSize M.gamma k (foNbhd k (cube y i)) (ω k)
  have hSm : Measurable S :=
    (Root.measurable_shellSize M.gamma k (foNbhd k (cube y i))).comp (measurable_pi_apply k)
  have hS : eLpNorm (fun ω ↦ (S ω).toReal) (ENNReal.ofReal q) M.P.toMeasure ≤
      ENNReal.ofReal (Cs * (1 + Real.sqrt D) * Real.sqrt (q + g)) := by
    calc
      _ ≤ eLpNorm S (ENNReal.ofReal q) M.P.toMeasure := by
        refine eLpNorm_mono_enorm hSm.ennreal_toReal.aestronglyMeasurable (fun ω ↦ ?_)
        rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg, enorm_eq_self]
        exact ENNReal.ofReal_toReal_le
      _ ≤ ENNReal.ofReal (Cs * (Real.sqrt q + Real.sqrt (Real.log (1 + (n : ℝ))))) :=
        hs d M k _ n z hcover q hq
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_assoc, add_mul, one_mul, ← Real.sqrt_mul hD.le]
        exact mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) g)))
          (Real.sqrt_le_sqrt hlog)) hCs0.le
  have hσ := ((hd γ M hM).2 hγδ L L le_rfl).2.2
  have hfactor : (Annealed.sigmaBar M L : ℝ)⁻¹ * (3 : ℝ) ^ (γ * k) ≤
      3 * cstar ^ (-(1 / 2) : ℝ) * Real.sqrt γ := by
    have hkl : (k : ℝ) - L ≤ (g : ℝ) + 2 := by
      have : k - L ≤ (g : ℤ) := by omega
      have : (k : ℝ) - L ≤ (g : ℝ) := by exact_mod_cast this
      linarith
    have hpow : (3 : ℝ) ^ (γ * ((k : ℝ) - L)) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left hkl hγ.le)).trans hsmall
    rw [show (3 : ℝ) ^ (γ * (k : ℝ)) =
      (3 : ℝ) ^ (γ * (L : ℝ)) * (3 : ℝ) ^ (γ * ((k : ℝ) - L)) by
        rw [← Real.rpow_add three_pos]; congr 1; ring, ← mul_assoc]
    calc
      _ ≤ (3 / 2 * cstar ^ (-(1 / 2) : ℝ) * Real.sqrt γ) * 2 := by
        gcongr
      _ = _ := by ring
  have he (ω : ℤ → ShellField d) :
      (Root.shellSize 0 k (foNbhd k (cube y i)) (ω k)).toReal = (3 : ℝ) ^ (γ * k) * (S ω).toReal := by
    unfold S Root.shellSize
    rw [hM.1]
    simp only [zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg three_pos.le _), ← mul_assoc,
      ← Real.rpow_add three_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  simp_rw [he, ← mul_assoc]
  change eLpNorm (((Annealed.sigmaBar M L : ℝ)⁻¹ * (3 : ℝ) ^ (γ * k)) • fun ω ↦ (S ω).toReal)
      (ENNReal.ofReal q) M.P.toMeasure ≤ _
  have hnon : 0 ≤ (Annealed.sigmaBar M L : ℝ)⁻¹ * (3 : ℝ) ^ (γ * k) :=
    mul_nonneg (inv_nonneg.2 (Annealed.sigmaBar M L).2.le) (by positivity)
  rw [eLpNorm_const_smul, Real.enorm_of_nonneg hnon]
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hfactor) hS).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp only [C]
  rw [Real.sqrt_mul (by positivity : 0 ≤ q + (g : ℝ))]
  ring

end AnomalousScaling.Block
