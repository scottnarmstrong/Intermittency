module

public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.Frozen.Defs.sigmaIoc
import AnomalousScaling.Root.CountA.Cover
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Root.Moments.Weights

/-!
# Moments of the shell factor in the two-level remainder

The enlarged cube of 09:420 is covered by scale-`k` cubes. Normalizing the
shell maximum by the square root of the positive scale gap gives the
uniform moment bound required in 09:558 and 09:566.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

private theorem twoRem_enlargedCube_subset {d : ℕ} (x : Vec d) (j k : ℤ) :
    cube x j + (Set.univ.pi fun _ : Fin d ↦
      Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))) ⊆ cube x (max j k + 2) := by
  rintro y ⟨a, ha, b, hb, rfl⟩
  rw [mem_cube_iff_norm_sub_lt] at ha ⊢
  have hb' : ‖b‖ ≤ (3 : ℝ) ^ (k + 1) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun t ↦ by
      have ht := hb t (Set.mem_univ _)
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨ht.1.le, ht.2.le⟩
  have hjl : (3 : ℝ) ^ j ≤ (3 : ℝ) ^ max j k :=
    zpow_le_zpow_right₀ (by norm_num) (le_max_left _ _)
  have hkl : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ max j k :=
    zpow_le_zpow_right₀ (by norm_num) (le_max_right _ _)
  rw [show a + b - x = (a - x) + b by abel]
  refine (norm_add_le _ _).trans_lt ?_
  rw [zpow_add₀ three_ne_zero] at hb'
  rw [zpow_add₀ three_ne_zero]
  norm_num at hb' ⊢
  linarith only [ha, hb', hjl, hkl, zpow_pos (three_pos (α := ℝ)) (max j k)]

private theorem twoRem_shell_log_bound (d : ℕ) (j k : ℤ) (q : ℝ) (hq : 1 ≤ q) :
    let l := max j k + 2
    let b := d * (l - k).toNat
    let t : ℝ := 1 + ((j - k).toNat : ℝ)
    let A := Real.sqrt ((2 * (d : ℝ) + 1) * Real.log 3)
    Real.sqrt q + Real.sqrt (Real.log (1 + (3 : ℝ) ^ b)) ≤
      (1 + A) * Real.sqrt q * Real.sqrt t := by
  intro l b t A
  have hb : (b : ℝ) + 1 ≤ (2 * (d : ℝ) + 1) * t := by
    have hgap : (l - k).toNat = (j - k).toNat + 2 := by dsimp [l]; omega
    dsimp [b, t]
    rw [hgap, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) d)
      (Nat.cast_nonneg (α := ℝ) (j - k).toNat), Nat.cast_nonneg (α := ℝ) (j - k).toNat]
  have hlog : Real.log (1 + (3 : ℝ) ^ b) ≤ ((2 * (d : ℝ) + 1) * Real.log 3) * t := calc
    _ ≤ Real.log ((3 : ℝ) ^ (b + 1)) :=
      Real.log_le_log (by positivity) (by
        rw [pow_succ]
        linarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := b)])
    _ = ((b : ℝ) + 1) * Real.log 3 := by rw [Real.log_pow, Nat.cast_add_one]
    _ ≤ _ := by
      rw [mul_right_comm _ (Real.log 3) t]
      exact mul_le_mul_of_nonneg_right hb (Real.log_nonneg (by norm_num))
  have ht : 1 ≤ t := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hql : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr hq
  have htl : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht
  have hlogs : Real.sqrt (Real.log (1 + (3 : ℝ) ^ b)) ≤ A * Real.sqrt t :=
    (Real.sqrt_le_sqrt hlog).trans_eq (Real.sqrt_mul (by positivity) _)
  calc
    _ ≤ Real.sqrt q + A * Real.sqrt t := add_le_add_right hlogs _
    _ ≤ Real.sqrt q * Real.sqrt t + (A * Real.sqrt q) * Real.sqrt t :=
      add_le_add (le_mul_of_one_le_right (Real.sqrt_nonneg _) htl)
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hql)
          (Real.sqrt_nonneg _))
    _ = _ := by ring

private theorem twoRem_shell_normalized_bound (d : ℕ) (j k : ℤ) (q : ℝ) (hq : 1 ≤ q)
    (C γ : ℝ) (hC : 0 ≤ C) :
    let l := max j k + 2
    let b := d * (l - k).toNat
    let t : ℝ := 1 + ((j - k).toNat : ℝ)
    let A := Real.sqrt ((2 * (d : ℝ) + 1) * Real.log 3)
    (Real.sqrt γ * t ^ (-(1 / 2 : ℝ))) * (C * (Real.sqrt q +
      Real.sqrt (Real.log (1 + (3 : ℝ) ^ b)))) ≤ C * (1 + A) * Real.sqrt (q * γ) := by
  intro l b t A
  have ht0 : 0 < t := by dsimp [t]; positivity
  have hbound := twoRem_shell_log_bound d j k q hq
  calc
    _ ≤ (Real.sqrt γ * t ^ (-(1 / 2 : ℝ))) *
      (C * ((1 + A) * Real.sqrt q * Real.sqrt t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbound hC) (by positivity)
    _ = _ := by
      rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul (zero_le_one.trans hq)]
      have ht' : Real.sqrt t ≠ 0 := (Real.sqrt_pos.2 ht0).ne'
      field_simp

private theorem twoRem_measurable_shellInBand {d : ℕ} (M : ABKModel d) {c m k : ℤ}
    (hck : c < k) (hkm : k ≤ m) :
    Measurable[sigmaIoc M c m] (fun ω : ℤ → ShellField d ↦ ω k) := by
  apply measurable_iff_comap_le.2
  unfold sigmaIoc completion
  exact (le_iSup₂ (f := fun l (_ : l ∈ Set.Ioc c m) ↦
    MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω l) inferInstance) k
    (show k ∈ Set.Ioc c m from ⟨hck, hkm⟩)).trans le_sup_left

/-- The factor on shell `k` has the band measurability and moments of Step 4. -/
theorem exists_twoRem_shellFactor_bound (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ABKModel d) (x : Vec d) (c m j k : ℤ),
      c < k → k ≤ m →
      let S := cube x j + Set.univ.pi fun _ : Fin d ↦
        Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
      let G (ω : ℤ → ShellField d) :=
        ENNReal.ofReal (Real.sqrt M.gamma * (1 + ((j - k).toNat : ℝ)) ^ (-(1 / 2 : ℝ))) *
          shellSize M.gamma k S (ω k)
      Measurable[sigmaIoc M c m] G ∧ ∀ q : ℝ, 1 ≤ q →
        eLpNorm G (ENNReal.ofReal q) (completedLaw M) ≤
          ENNReal.ofReal (C * Real.sqrt (q * M.gamma)) := by
  obtain ⟨C, hC, hMoment⟩ := eLpNorm_shellSize_le
  let A := Real.sqrt ((2 * (d : ℝ) + 1) * Real.log 3)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨C * (1 + A), hC.trans (le_mul_of_one_le_right (zero_le_one.trans hC)
    (le_add_of_nonneg_right hA)), ?_⟩
  intro M x c m j k hck hkm S G
  have hw : Measurable (shellSize M.gamma k S) := measurable_shellSize _ _ _
  let a := Real.sqrt M.gamma * (1 + ((j - k).toNat : ℝ)) ^ (-(1 / 2 : ℝ))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hG : Measurable[sigmaIoc M c m] G := by
    change Measurable[sigmaIoc M c m] (fun ω : ℤ → ShellField d ↦
      ENNReal.ofReal a * shellSize M.gamma k S (ω k))
    exact (hw.comp (twoRem_measurable_shellInBand M hck hkm)).const_mul _
  refine ⟨hG, ?_⟩
  intro q hq
  let l := max j k + 2
  have hcover := twoRem_enlargedCube_subset x j k
  obtain ⟨z, hz⟩ := exists_countA_cube_cover x l k
  let b := d * (l - k).toNat
  have he := hMoment d M k S (3 ^ b) z (hcover.trans hz) q hq
  simp only [Nat.cast_pow, Nat.cast_ofNat] at he
  let X (ω : ℤ → ShellField d) := shellSize M.gamma k S (ω k)
  have hm : Measurable X := hw.comp (measurable_pi_apply k)
  have hGm : Measurable G := hm.const_mul _
  rw [eLpNorm_completedLaw M hGm.aemeasurable]
  change eLpNorm (fun ω ↦ ENNReal.ofReal a * X ω) (ENNReal.ofReal q) M.P.toMeasure ≤ _
  rw [rootMoment_const_mul hm (zero_lt_one.trans_le hq)]
  refine (mul_le_mul' (le_refl (ENNReal.ofReal a)) he).trans ?_
  rw [← ENNReal.ofReal_mul ha]
  exact ENNReal.ofReal_le_ofReal (twoRem_shell_normalized_bound d j k q hq C M.gamma
    (zero_le_one.trans hC))


end AnomalousScaling.TwoLevel
