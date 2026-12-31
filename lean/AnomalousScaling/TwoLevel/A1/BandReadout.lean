module

public import AnomalousScaling.TwoLevel.A1.WindowReadout
import AnomalousScaling.TwoLevel.A1.FractionalSum
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepEvenBoundBox

/-!
# Upper-band forcing estimates on one chain cube

AZ 09:422–427. The shell estimates sum with the same window majorants
for every shell in the upper band.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

theorem normalizedL2On_vecNorm_finsetSum_le {ι : Type*} {V : Set (Vec d)}
    (hV : MeasurableSet V)
    (J : Finset ι) (G : ι → Vec d → Vec d)
    (hG : ∀ k ∈ J, MemVectorL2 V (G k)) :
    MemVectorL2 V (∑ k ∈ J, G k) ∧
      normalizedL2On V (fun x ↦ Book.Ch02.vecNorm ((∑ k ∈ J, G k) x)) ≤
        ∑ k ∈ J, normalizedL2On V (fun x ↦ Book.Ch02.vecNorm (G k x)) := by
  classical
  have hm {g : Vec d → Vec d} (hg : MemVectorL2 V g) :
      MemLp (fun x ↦ Book.Ch02.vecNorm (g x)) 2 (volume.restrict V) :=
    ((HilbertVec.ofVecL d).comp_memLp' hg).norm
  induction J using Finset.induction_on with
  | empty => simp [normalizedL2On, volumeAverage, Book.Ch02.vecNorm, MemLp.zero]
  | insert k J hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    have hgk := hG k (Finset.mem_insert_self _ _)
    obtain ⟨hgJ, hle⟩ := ih (fun i hi ↦ hG i (Finset.mem_insert_of_mem hi))
    refine ⟨hgk.add hgJ, le_trans ?_
      ((normalizedL2On_add_le (hm hgk) (hm hgJ)).trans (add_le_add_right hle _))⟩
    refine Algsuperdiff.Section4.Provider.ExcessDecay.normalizedL2On_mono_of_abs_le hV
      (hm (hgk.add hgJ)).integrable_sq ((hm hgk).add (hm hgJ)).integrable_sq ?_
    intro x _
    rw [abs_of_nonneg (Book.Ch02.vecNorm_nonneg _), Pi.add_apply]
    exact chain_vecNorm_add_le _ _

/-- Summing the upper-shell bounds on a chain cube. The constants controlling the
normalized shell size and the scale amplification are supplied separately. -/
theorem exists_freshBand_window_frac (d : ℕ) {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ω : ℤ → ShellField d) (L m : ℤ) (z : Vec d)
      (V : Set (Vec d)) (i : ℤ), IsBox V i → V ⊆ cube z m →
      ∀ u : Vec d → ℝ, MemLp u 2 (volume.restrict (cube z m)) →
      ∀ (γ σ b B : ℝ), 0 < σ → 0 ≤ b → 0 ≤ B →
      (∀ k ∈ Finset.Ioc L m, σ⁻¹ * (3 : ℝ) ^ (γ * (k : ℝ)) ≤ b) →
      (∀ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (s * max ((i : ℝ) - k) 0) ≤ B) →
      ∀ Y0 : ℝ≥0∞,
      (∀ k ∈ Finset.Ioc L m,
        (∑' l : {l : ℤ // l ≤ min k i}, ENNReal.ofReal
          ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((min k i - l : ℤ) : ℝ)) *
            averagedOscillation z m l u V ^ 2)) ≤ Y0 ^ 2) →
      (∀ k ∈ Finset.Ioc L m, ∀ l, min k i < l → l ≤ k + 2 →
        ENNReal.ofReal (averagedOscillation z m l u V) ≤ Y0) →
      let S (k : ℤ) := V + Set.univ.pi fun _ : Fin d ↦
        Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
      let X := ∑ k ∈ Finset.Ioc L m, Root.shellSize γ k (S k) (ω k)
      ENNReal.ofReal (σ⁻¹) * ENNReal.ofReal ((3 : ℝ) ^ (s * i)) *
          fracSeminorm s V (partitionForcingBand ω L m z m u) ≤
          ENNReal.ofReal (C * b * B) * X * Y0 := by
  obtain ⟨C₂, _, h2⟩ := exists_freshForcing_window_L2 d
  obtain ⟨Cf, hCf, hf⟩ := exists_freshForcing_window_frac d hs
  refine ⟨Cf, hCf, ?_⟩
  intro ω L m z V i hV hsub u hu γ σ b B hσ hb hB hRatio hAmp Y0 hlo hhi S X
  let J := Finset.Ioc L m
  let G (k : ℤ) := partitionForcing (ω k) k z m u
  let Z (k : ℤ) := Root.shellSize γ k (S k) (ω k)
  have hZ (k : ℤ) : Root.shellSize 0 k (S k) (ω k) =
      ENNReal.ofReal ((3 : ℝ) ^ (γ * (k : ℝ))) * Z k := by
    simp only [Z, Root.shellSize, zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hscale (k : ℤ) (hk : k ∈ J) :
      ENNReal.ofReal σ⁻¹ * Root.shellSize 0 k (S k) (ω k) ≤ ENNReal.ofReal b * Z k := by
    rw [hZ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hRatio k hk)) le_rfl
  have hmem (k : ℤ) : MemVectorL2 V (G k) :=
    (h2 (ω k) k z m V i hV hsub u hu ⊤ (fun _ _ _ ↦ le_top)).1
  have hband : partitionForcingBand ω L m z m u = ∑ k ∈ J, G k := by
    funext x
    simp only [partitionForcingBand, J, G, Finset.sum_apply]
  rw [hband]
  have hf' (k : ℤ) (hk : k ∈ J) := hf (ω k) k z m V i hV hsub u hu Y0
    (hlo k hk) (hhi k hk)
  refine (mul_le_mul' le_rfl (fresh_fracSeminorm_finsetSum_le s V J G
    (fun k _ ↦ (hmem k).aemeasurable))).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ J, ENNReal.ofReal (Cf * b * B) * Z k * Y0 := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [mul_assoc]
      refine (mul_le_mul' le_rfl (hf' k hk)).trans ?_
      let D := ENNReal.ofReal ((3 : ℝ) ^ (s * max ((i : ℝ) - k) 0))
      change ENNReal.ofReal σ⁻¹ * (ENNReal.ofReal Cf * Root.shellSize 0 k (S k) (ω k) * D * Y0) ≤ _
      rw [show ENNReal.ofReal σ⁻¹ *
          (ENNReal.ofReal Cf * Root.shellSize 0 k (S k) (ω k) * D * Y0) =
          (ENNReal.ofReal Cf * D) * (ENNReal.ofReal σ⁻¹ * Root.shellSize 0 k (S k) (ω k)) * Y0 by
        ac_rfl]
      have hD : D ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal (hAmp k hk)
      refine (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hD) (hscale k hk)) le_rfl).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ Cf * b), ENNReal.ofReal_mul hCf.le]
      ac_rfl
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- Summing the upper-shell box bounds on a chain cube. -/
theorem exists_freshBand_window_L2 (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ω : ℤ → ShellField d) (L m : ℤ) (z : Vec d)
      (V : Set (Vec d)) (i : ℤ), IsBox V i → V ⊆ cube z m →
      ∀ f : Vec d → ℝ, MemLp f 2 (volume.restrict (cube z m)) →
      ∀ (γ σ b : ℝ), 0 < σ → 0 ≤ b →
      (∀ k ∈ Finset.Ioc L m, σ⁻¹ * (3 : ℝ) ^ (γ * (k : ℝ)) ≤ b) →
      ∀ Y : ℝ≥0∞,
      (∀ k ∈ Finset.Ioc L m, ∀ l, min k i < l → l ≤ k + 2 →
        ENNReal.ofReal (averagedOscillation z m l f V) ≤ Y) →
      let S (k : ℤ) := V + Set.univ.pi fun _ : Fin d ↦
        Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
      let X := ∑ k ∈ Finset.Ioc L m, Root.shellSize γ k (S k) (ω k)
      MemVectorL2 V (partitionForcingBand ω L m z m f) ∧
      ENNReal.ofReal (σ⁻¹) * ENNReal.ofReal
        (normalizedL2On V (fun x ↦ Book.Ch02.vecNorm (partitionForcingBand ω L m z m f x))) ≤
          ENNReal.ofReal (C * b) * X * Y := by
  obtain ⟨C, hC, h2⟩ := exists_freshForcing_window_L2 d
  refine ⟨C, hC, ?_⟩
  intro ω L m z V i hV hsub f hf γ σ b hσ hb hRatio Y hY S X
  let J := Finset.Ioc L m
  let G (k : ℤ) := partitionForcing (ω k) k z m f
  let Z (k : ℤ) := Root.shellSize γ k (S k) (ω k)
  have hscale (k : ℤ) (hk : k ∈ J) :
      ENNReal.ofReal σ⁻¹ * Root.shellSize 0 k (S k) (ω k) ≤ ENNReal.ofReal b * Z k := by
    have hZ : Root.shellSize 0 k (S k) (ω k) =
        ENNReal.ofReal ((3 : ℝ) ^ (γ * (k : ℝ))) * Z k := by
      simp only [Z, Root.shellSize, zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
        add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    rw [hZ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hRatio k hk)) le_rfl
  have hL2 (k : ℤ) (hk : k ∈ J) := h2 (ω k) k z m V i hV hsub f hf Y (hY k hk)
  obtain ⟨hMem, hsum⟩ := normalizedL2On_vecNorm_finsetSum_le hV.measurableSet J G (fun k hk ↦ (hL2 k hk).1)
  have hband : partitionForcingBand ω L m z m f = ∑ k ∈ J, G k := by
    funext x
    simp only [partitionForcingBand, J, G, Finset.sum_apply]
  rw [hband]
  refine ⟨hMem, (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hsum)).trans ?_⟩
  have hn (k : ℤ) : 0 ≤ normalizedL2On V (fun x ↦ Book.Ch02.vecNorm (G k x)) :=
    normalizedL2On_nonneg ..
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hn k), Finset.mul_sum]
  calc
    _ ≤ ∑ k ∈ J, ENNReal.ofReal (C * b) * Z k * Y := by
      refine Finset.sum_le_sum fun k hk ↦ (mul_le_mul' le_rfl (hL2 k hk).2).trans ?_
      change ENNReal.ofReal σ⁻¹ * (ENNReal.ofReal C * Root.shellSize 0 k (S k) (ω k) * Y) ≤ _
      rw [show ENNReal.ofReal σ⁻¹ * (ENNReal.ofReal C * Root.shellSize 0 k (S k) (ω k) * Y) =
        ENNReal.ofReal C * (ENNReal.ofReal σ⁻¹ * Root.shellSize 0 k (S k) (ω k)) * Y by ac_rfl,
        ENNReal.ofReal_mul hC.le, mul_assoc (ENNReal.ofReal C) (ENNReal.ofReal b) (Z k)]
      exact mul_le_mul' (mul_le_mul' le_rfl (hscale k hk)) le_rfl
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]

end AnomalousScaling.TwoLevel
