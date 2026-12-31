module

public import AnomalousScaling.TwoLevel.B3.Equations
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.TwoLevel.A1.BandReadout
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepEvenBoundBox

/-!
# The parent-chain defect in the two-level remainder

The full band acts on the parent solution in the fractional term. In
the (L^2) term the upper band acts on the affine correction and the
diffusivity mismatch, while the lower band acts on the difference of the
affine correction and the upper-band response.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay (normalizedL2On_mono_of_abs_le)
open AnomalousScaling.Root AnomalousScaling.FirstOrder AnomalousScaling.Block
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem twoRem_parent_L2_add {Q : Set (Vec d)} (hQ : MeasurableSet Q)
    {G H : Vec d → Vec d} (hG : MemVectorL2 Q G) (hH : MemVectorL2 Q H) :
    normalizedL2On Q (fun x ↦ vecNorm (G x + H x)) ≤
      normalizedL2On Q (fun x ↦ vecNorm (G x)) + normalizedL2On Q (fun x ↦ vecNorm (H x)) := by
  have hn {F : Vec d → Vec d} (hF : MemVectorL2 Q F) :
      MemLp (fun x ↦ vecNorm (F x)) 2 (volume.restrict Q) :=
    ((HilbertVec.ofVecL d).comp_memLp' hF).norm
  refine (normalizedL2On_mono_of_abs_le hQ (hn (hG.add hH)).integrable_sq
    ((hn hG).add (hn hH)).integrable_sq fun x _ ↦ ?_).trans (normalizedL2On_add_le (hn hG) (hn hH))
  rw [abs_of_nonneg (vecNorm_nonneg _), Pi.add_apply]
  exact chain_vecNorm_add_le _ _

private theorem twoRem_parent_forcing_sum {Q : Set (Vec d)} (hQ : MeasurableSet Q)
    {G H I : Vec d → Vec d} (hG : MemVectorL2 Q G) (hH : MemVectorL2 Q H)
    (hI : MemVectorL2 Q I) (a : ℝ) :
    normalizedL2On Q (fun x ↦ vecNorm (G x + a • H x + I x)) ≤
      normalizedL2On Q (fun x ↦ vecNorm (G x)) +
        |a| * normalizedL2On Q (fun x ↦ vecNorm (H x)) +
        normalizedL2On Q (fun x ↦ vecNorm (I x)) := by
  have hs : MemVectorL2 Q (a • H) := hH.const_smul a
  refine (twoRem_parent_L2_add hQ (hG.add hs) hI).trans (add_le_add ?_ le_rfl)
  refine (twoRem_parent_L2_add hQ hG hs).trans_eq ?_
  simp only [Pi.smul_apply, chain_vecNorm_smul, normalizedL2On_const_mul,
    abs_of_nonneg (abs_nonneg a)]

private theorem exists_twoRem_subBand_window_L2 (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ω : ℤ → ShellField d) (lo hi m : ℤ) (x y : Vec d) (j : ℤ),
      cube y j ⊆ cube x m → ∀ f : Vec d → ℝ, MemLp f 2 (volume.restrict (cube x m)) →
      ∀ (γ σ b : ℝ), 0 < σ → 0 ≤ b →
      (∀ k ∈ Finset.Ioc lo hi, σ⁻¹ * (3 : ℝ) ^ (γ * (k : ℝ)) ≤ b) →
      ∀ Y : ℝ≥0∞,
      (∀ k ∈ Finset.Ioc lo hi, ∀ l, min k j < l → l ≤ k + 2 →
        ENNReal.ofReal (averagedOscillation x m l f (cube y j)) ≤ Y) →
      let S (k : ℤ) := cube y j + Set.univ.pi fun _ : Fin d ↦
        Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
      MemVectorL2 (cube y j) (partitionForcingBand ω lo hi x m f) ∧
      ENNReal.ofReal σ⁻¹ * ENNReal.ofReal
        (normalizedL2On (cube y j) (fun p ↦ vecNorm (partitionForcingBand ω lo hi x m f p))) ≤
        ENNReal.ofReal (C * b) * (∑ k ∈ Finset.Ioc lo hi, shellSize γ k (S k) (ω k)) * Y := by
  obtain ⟨C, hC, H⟩ := exists_freshForcing_window_L2 d
  refine ⟨C, hC, ?_⟩
  intro ω lo hi m x y j hsub f hf γ σ b hσ hb hr Y hY S
  let I := Finset.Ioc lo hi
  let G (k : ℤ) := partitionForcing (ω k) k x m f
  have hG (k : ℤ) (hk : k ∈ I) :=
    H (ω k) k x m (cube y j) j (isBox_cube y j) hsub f hf Y (hY k hk)
  obtain ⟨hm, hsum⟩ := AnomalousScaling.TwoLevel.normalizedL2On_vecNorm_finsetSum_le (isBox_cube y j).measurableSet I G
    (fun k hk ↦ (hG k hk).1)
  have heq : partitionForcingBand ω lo hi x m f = ∑ k ∈ I, G k := by
    funext p
    simp only [partitionForcingBand, I, G, Finset.sum_apply]
  rw [heq]
  refine ⟨hm, (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hsum)).trans ?_⟩
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ normalizedL2On_nonneg ..),
    Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ (mul_le_mul' le_rfl (hG k hk).2).trans ?_
  have hZ : shellSize 0 k (S k) (ω k) =
      ENNReal.ofReal ((3 : ℝ) ^ (γ * (k : ℝ))) * shellSize γ k (S k) (ω k) := by
    simp only [shellSize, zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num),
      add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  change ENNReal.ofReal σ⁻¹ * (ENNReal.ofReal C * shellSize 0 k (S k) (ω k) * Y) ≤ _
  rw [hZ, ENNReal.ofReal_mul hC.le]
  calc
    _ = ENNReal.ofReal C *
        (ENNReal.ofReal σ⁻¹ * ENNReal.ofReal ((3 : ℝ) ^ (γ * (k : ℝ)))) *
        shellSize γ k (S k) (ω k) * Y := by ac_rfl
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]
      exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hr k hk)))
        le_rfl) le_rfl

/-- Step 4 on the parent chain. The box estimates for the three (L^2)
input functions are permitted separate bounds before they are combined. -/
theorem exists_twoRem_parent_defect_le (d : ℕ) [NeZero d] {s : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (ω : ℤ → ShellField d) (c L m : ℤ) (x y : Vec d) (j : ℤ)
      (_hq : cube y j ⊆ cube x m) (ξ : Vec d) (u : H1Function (cube x m))
      (ψ : Vec d → ℝ), MemLp ψ 2 (volume.restrict (cube x m)) →
      ∀ (γ ν σ σL b A : ℝ), 0 < σ → 0 ≤ b → 0 ≤ A → c ≤ L → L ≤ m →
      (∀ k ∈ Finset.Ioc c m, σ⁻¹ * (3 : ℝ) ^ (γ * (k : ℝ)) ≤ b) →
      (∀ k ∈ Finset.Ioc c m, (3 : ℝ) ^ (s * max ((j : ℝ) - k) 0) ≤ A) →
      ∀ (Ye Yf Yu Yaff Yψ : ℝ≥0∞),
      ENNReal.ofReal (foEnergy σ ν (cube y j) u.grad) ≤ Ye →
      (∀ k ∈ Finset.Ioc c m, (∑' l : {l : ℤ // l ≤ min k j},
        ENNReal.ofReal ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((min k j - l : ℤ) : ℝ)) *
          averagedOscillation x m l u.toFun (cube y j) ^ 2)) ≤ Yf ^ 2) →
      (∀ k ∈ Finset.Ioc c m, ∀ l, min k j < l → l ≤ k + 2 →
        ENNReal.ofReal (averagedOscillation x m l u.toFun (cube y j)) ≤ Yf) →
      (∀ k ∈ Finset.Ioc L m, ∀ l, min k j < l → l ≤ k + 2 →
        ENNReal.ofReal (averagedOscillation x m l
          (fun p ↦ u.toFun p - vecDot ξ p) (cube y j)) ≤ Yu) →
      (∀ k ∈ Finset.Ioc L m, ∀ l, min k j < l → l ≤ k + 2 →
        ENNReal.ofReal (averagedOscillation x m l (fun p ↦ vecDot ξ p) (cube y j)) ≤ Yaff) →
      (∀ k ∈ Finset.Ioc c L, ∀ l, min k j < l → l ≤ k + 2 →
        ENNReal.ofReal (averagedOscillation x m l
          (fun p ↦ u.toFun p - vecDot ξ p - ψ p) (cube y j)) ≤ Yψ) →
      let S (k : ℤ) := cube y j + Set.univ.pi fun _ : Fin d ↦
        Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
      let X := ∑ k ∈ Finset.Ioc c m, shellSize γ k (S k) (ω k)
      let E (t : ℝ) := ENNReal.ofReal (homogErrorS t 1 y j (coeffField ν c ω) σ)
      ENNReal.ofReal (twoRemDOne s ν σ σL ω c L m x ξ u ψ y j) ≤
        E (1 / 16) * Ye + ENNReal.ofReal (C * b) * X *
          (ENNReal.ofReal A * E (s / 8) * (1 + E (s / 8)) * Yf +
            (Yu + ENNReal.ofReal |1 - σ / σL| * Yaff + Yψ)) := by
  obtain ⟨Cf, hCf, Hf⟩ := exists_freshBand_window_frac d hs
  obtain ⟨Cb, hCb, Hb⟩ := exists_twoRem_subBand_window_L2 d
  let C := max 1 (max Cf Cb)
  refine ⟨C, le_max_left _ _, ?_⟩
  intro ω c L m x y j hq ξ u ψ hψ γ ν σ σL b A hσ hb hA hcL hLm hr ha
    Ye Yf Yu Yaff Yψ he hlo hhi hu hℓ hψhi S X E
  let Q := cube y j
  let f := fun p ↦ u.toFun p - vecDot ξ p
  let g := fun p ↦ f p - ψ p
  let ℓ := fun p ↦ vecDot ξ p
  let V (k : ℤ) := shellSize γ k (S k) (ω k)
  have hlam : MemLp ℓ 2 (volume.restrict (cube x m)) := by
    have H := (twoRemAffine x m ξ).memL2
    rw [twoRemAffine_toFun] at H
    exact H
  have hf : MemLp f 2 (volume.restrict (cube x m)) := u.memL2.sub hlam
  have hsub₁ : Finset.Ioc L m ⊆ Finset.Ioc c m := Finset.Ioc_subset_Ioc_left hcL
  have hsub₂ : Finset.Ioc c L ⊆ Finset.Ioc c m := Finset.Ioc_subset_Ioc_right hLm
  have hsum₁ : ∑ k ∈ Finset.Ioc L m, V k ≤ X := Finset.sum_le_sum_of_subset hsub₁
  have hsum₂ : ∑ k ∈ Finset.Ioc c L, V k ≤ X := Finset.sum_le_sum_of_subset hsub₂
  have hC₁ : Cf ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC₂ : Cb ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hcoeff : ENNReal.ofReal (Cb * b) ≤ ENNReal.ofReal (C * b) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₂ hb)
  obtain ⟨hg₁, hb₁⟩ := Hb ω L m m x y j hq f hf γ σ b hσ hb
    (fun k hk ↦ hr k (hsub₁ hk)) Yu hu
  obtain ⟨hg₂, hb₂⟩ := Hb ω L m m x y j hq ℓ hlam γ σ b hσ hb
    (fun k hk ↦ hr k (hsub₁ hk)) Yaff hℓ
  obtain ⟨hg₃, hb₃⟩ := Hb ω c L m x y j hq g (hf.sub hψ) γ σ b hσ hb
    (fun k hk ↦ hr k (hsub₂ hk)) Yψ hψhi
  let G₁ := partitionForcingBand ω L m x m f
  let G₂ := partitionForcingBand ω L m x m ℓ
  let G₃ := partitionForcingBand ω c L x m g
  let a := 1 - σ / σL
  have hb₁' := hb₁.trans (mul_le_mul' (mul_le_mul' hcoeff hsum₁) (le_refl Yu))
  have hb₂' := hb₂.trans (mul_le_mul' (mul_le_mul' hcoeff hsum₁) (le_refl Yaff))
  have hb₃' := hb₃.trans (mul_le_mul' (mul_le_mul' hcoeff hsum₂) (le_refl Yψ))
  have hB : ENNReal.ofReal σ⁻¹ *
      ENNReal.ofReal (normalizedL2On Q (fun p ↦ vecNorm (G₁ p + a • G₂ p + G₃ p))) ≤
      ENNReal.ofReal (C * b) * X * (Yu + ENNReal.ofReal |a| * Yaff + Yψ) := by
    have hL := twoRem_parent_forcing_sum (isBox_cube y j).measurableSet hg₁ hg₂ hg₃ a
    refine (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hL)).trans ?_
    have h₁ := normalizedL2On_nonneg Q (fun p ↦ vecNorm (G₁ p))
    have h₂ := normalizedL2On_nonneg Q (fun p ↦ vecNorm (G₂ p))
    have h₃ := normalizedL2On_nonneg Q (fun p ↦ vecNorm (G₃ p))
    rw [ENNReal.ofReal_add (add_nonneg h₁ (mul_nonneg (abs_nonneg _) h₂)) h₃,
      ENNReal.ofReal_add h₁ (mul_nonneg (abs_nonneg _) h₂), ENNReal.ofReal_mul (abs_nonneg _),
      mul_add (ENNReal.ofReal σ⁻¹), mul_add (ENNReal.ofReal σ⁻¹), mul_add (ENNReal.ofReal (C * b) * X),
      mul_add (ENNReal.ofReal (C * b) * X)]
    refine add_le_add (add_le_add hb₁' ?_) hb₃'
    rw [mul_left_comm (ENNReal.ofReal σ⁻¹), mul_left_comm (ENNReal.ofReal (C * b) * X)]
    exact mul_le_mul' le_rfl hb₂'
  have hF := Hf ω c m x Q j (isBox_cube y j) hq u.toFun u.memL2 γ σ b A hσ hb hA hr ha Yf hlo hhi
  change _ ≤ ENNReal.ofReal (Cf * b * A) * X * Yf at hF
  have hF' : ENNReal.ofReal (foForcing σ s y j (partitionForcingBand ω c m x m u.toFun)) ≤
      ENNReal.ofReal (C * b) * X * ENNReal.ofReal A * Yf := by
    unfold foForcing
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hσ.le), ENNReal.ofReal_mul (by positivity), ← mul_assoc]
    refine (mul_le_mul' le_rfl ENNReal.ofReal_toReal_le).trans (hF.trans ?_)
    rw [ENNReal.ofReal_mul (mul_nonneg hCf.le hb)]
    calc
      _ = ENNReal.ofReal (Cf * b) * X * ENNReal.ofReal A * Yf := by ac_rfl
      _ ≤ _ := mul_le_mul' (mul_le_mul' (mul_le_mul'
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₁ hb)) le_rfl) le_rfl) le_rfl
  have hE₁ := homogErrorS_nonneg (d := d) (s := 1 / 16) (by norm_num) 1 y j (coeffField ν c ω) σ
  have hE₂ := homogErrorS_nonneg (d := d) (s := s / 8) (div_pos hs.1 (by norm_num))
    1 y j (coeffField ν c ω) σ
  unfold twoRemDOne blkDefectR
  rw [ENNReal.ofReal_add (add_nonneg (mul_nonneg hE₁ (foEnergy_nonneg ..))
        (mul_nonneg (mul_nonneg hE₂ (by positivity)) (foForcing_nonneg hσ.le _ _ _ _)))
      (mul_nonneg (inv_nonneg.2 hσ.le) (normalizedL2On_nonneg ..)),
    ENNReal.ofReal_add (mul_nonneg hE₁ (foEnergy_nonneg ..))
      (mul_nonneg (mul_nonneg hE₂ (by positivity)) (foForcing_nonneg hσ.le _ _ _ _)),
    ENNReal.ofReal_mul hE₁, ENNReal.ofReal_mul (mul_nonneg hE₂ (by positivity)),
    ENNReal.ofReal_mul hE₂, ENNReal.ofReal_add zero_le_one hE₂, ENNReal.ofReal_one,
    ENNReal.ofReal_mul (inv_nonneg.2 hσ.le)]
  change E (1 / 16) * _ + E (s / 8) * (1 + E (s / 8)) * _ + _ ≤ _
  refine (add_le_add (add_le_add (mul_le_mul' le_rfl he) (mul_le_mul' le_rfl hF')) hB).trans_eq ?_
  rw [mul_add (ENNReal.ofReal (C * b) * X), ← add_assoc]
  have hh : E (s / 8) * (1 + E (s / 8)) *
      (ENNReal.ofReal (C * b) * X * ENNReal.ofReal A * Yf) =
        ENNReal.ofReal (C * b) * X * (ENNReal.ofReal A * E (s / 8) * (1 + E (s / 8)) * Yf) := by
    ac_rfl
  rw [hh]
  simp only [a, mul_add]
  ac_rfl

end AnomalousScaling.TwoLevel
