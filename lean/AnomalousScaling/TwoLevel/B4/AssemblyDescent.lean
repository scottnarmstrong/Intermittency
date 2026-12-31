module

public import AnomalousScaling.TwoLevel.B3.Equations
public import AnomalousScaling.TwoLevel.Defs.Box
public import AnomalousScaling.TwoLevel.Defs.Config
public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Prelim.Defs.Size
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.TwoLevel.B4.AssemblyParent
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.TwoLevel.B4.DescentReadout
import AnomalousScaling.TwoLevel.B4.DescentOscillation
import AnomalousScaling.TwoLevel.B4.BandDrift
import AnomalousScaling.TwoLevel.B4.Drift
import AnomalousScaling.TwoLevel.B4.Oscillation
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# The cubes of the chain (3)

AZ proof of Theorem `t.two.level`(b), Step 4 (`sections/09-two-levels.tex:555-564`): below the
child the energy of `w` comes from Lemma `l.two.descent`, the oscillations of `w` from those of
`u` and `v`, and the fractional term of `g` from the bound for `δ_l(Q; g)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling.Root AnomalousScaling.FirstOrder
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- The oscillation of a function on a cube `Q` is its averaged oscillation in `Q` at the next
scale. -/
private theorem twoRem_cubeOscillation_eq_averaged (z : Vec d) (j : ℤ) (φ : Vec d → ℝ) :
    averagedOscillation z j (j + 1) φ (cube z j) = cubeOscillation (cube z j) j φ := by
  have hQ := isBox_cube z j
  have h : ∀ p ∈ cube z j, cube p (j + 1) ∩ cube z j = cube z j := by
    intro p hp
    refine Set.inter_eq_right.2 fun q hq ↦ ?_
    rw [mem_cube_iff_norm_sub_lt] at hp hq ⊢
    refine (norm_sub_le_norm_sub_add_norm_sub q z p).trans_lt ?_
    rw [norm_sub_rev z p, zpow_add_one₀ (three_ne_zero' ℝ)]
    linarith only [hp, hq, zpow_pos (three_pos (α := ℝ)) j]
  have h0 : 0 ≤ cubeOscillation (cube z j) j φ :=
    mul_nonneg (zpow_nonneg zero_le_three _) (normalizedL2On_nonneg _ _)
  have havg : volumeAverage (cube z j) (fun p ↦
      cubeOscillation (cube p (j + 1) ∩ cube z j) (min (j + 1) j) φ ^ 2) =
      cubeOscillation (cube z j) j φ ^ 2 := by
    have hc : ∫ p in cube z j,
        cubeOscillation (cube p (j + 1) ∩ cube z j) (min (j + 1) j) φ ^ 2 =
        ∫ _ in cube z j, cubeOscillation (cube z j) j φ ^ 2 :=
      setIntegral_congr_fun hQ.measurableSet fun p hp ↦ by
        simp only [h p hp, min_eq_right (show j ≤ j + 1 by omega)]
    unfold volumeAverage
    rw [hc, setIntegral_const, smul_eq_mul, measureReal_def,
      inv_mul_cancel_left₀ hQ.volume_toReal_pos.ne']
  unfold averagedOscillation
  rw [havg, Real.sqrt_sq h0]

omit [NeZero d] in
/-- `δ_l(Q; g)` depends on `g` only up to a null set. -/
theorem twoRem_sizeDelta_congr {U : Set (Vec d)} (σ : ℤ → ℝ) (l : ℤ)
    {f g : Vec d → Vec d} (h : f =ᵐ[volume.restrict U] g) :
    sizeDelta σ l U f = sizeDelta σ l U g := by
  have : holderHalfSeminorm U f = holderHalfSeminorm U g :=
    iInf_congr fun g' ↦ iInf_congr_Prop ⟨fun H ↦ H.trans h, fun H ↦ H.trans h.symm⟩ fun _ ↦ rfl
  rw [sizeDelta, sizeDelta, this]

/-- A cube of the chain (3). The child solution is `t` times a solution with a unit slope `e'`,
and `Z` stands for `Y₁ + 𝔇`. -/
theorem exists_twoRem_descent_cube {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 8)) {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ ∀ (M : ABKModel d) {γ : ℝ}, IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ (n L' L m c : ℤ) (_ : L < m) (pair : pairIndex d n L' L m) (j : ℤ),
      j ≤ L - 5 → c < j → c + 1 ≤ L →
      let x₀ := latticePt n (0 : Fin d → ℤ)
      let y := latticePt n pair.1.1
      let z := latticePt n pair.1.2
      cube y L ⊆ cube x₀ m → cube z j ⊆ cube y L →
      ∀ (e e' τ : Vec d) (t : ℝ), 0 ≤ t → vecNorm e = 1 → vecNorm e' = 1 → e + τ = t • e' →
      ∀ (u : H1Function (cube x₀ m)) (v : H1Function (cube y L)) (ψ : Vec d → ℝ),
      MemLp ψ 2 (volume.restrict (cube y L)) →
      ∀ (σL b A B δ : ℝ), 0 ≤ b → 0 ≤ A →
      (∀ k ∈ Finset.Ioc c L, (sigmaBar M c)⁻¹ * (3 : ℝ) ^ (γ * (k : ℝ)) ≤ b) →
      (∀ k ∈ Finset.Ioc c L, (3 : ℝ) ^ (s * max ((j : ℝ) - k) 0) ≤ A) →
      0 ≤ B → sigmaBar M (j + 2) / sigmaBar M c ≤ B → sigmaBar M j / sigmaBar M c ≤ B →
      |1 - sigmaBar M c / σL| ≤ δ → b ≤ B * Real.sqrt γ →
      ∀ (Yn₁ Y₁ Yn₂ Y₂ Yf Z DD Ψ : ℝ≥0∞), 1 + Yn₁ ≤ Y₁ → 1 + Yn₂ ≤ Y₂ →
      -- the parent
      (∀ (U : Set (Vec d)) (i : ℤ), IsBox U i → U ⊆ cube x₀ m → c - 1 ≤ i →
        ENNReal.ofReal (cubeOscillation U i fun p ↦ u.toFun p - vecDot e p) ≤ Yn₁) →
      (∀ i, c < i → i ≤ j → ∑' l : {l : ℤ // l ≤ i}, ENNReal.ofReal
        ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ)) *
          averagedOscillation x₀ m l u.toFun (cube z j) ^ 2) ≤ Y₁ ^ 2) →
      -- the child
      (∀ l, c - 1 ≤ l → ENNReal.ofReal (averagedOscillation y L l
          (fun p ↦ v.toFun p - vecDot e' p) (cube z j)) ≤ Yn₂ ∧
        ENNReal.ofReal (averagedOscillation y L l v.toFun (cube z j)) ≤ 1 + Yn₂) →
      (∀ i, c < i → i ≤ j → ∑' l : {l : ℤ // l ≤ i}, ENNReal.ofReal
        ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ)) *
          averagedOscillation y L l v.toFun (cube z j) ^ 2) ≤ Y₂ ^ 2) →
      -- the descent and part (a)
      ENNReal.ofReal (foEnergy (sigmaBar M c) M.nu (cube z j)
        (fun p ↦ u.grad p - t • v.grad p)) ≤ Yf * Z →
      sizeDelta (sigmaBar M) j (cube z j) (fun p ↦
        (u.toFun p - volumeAverage (cube y L) u.toFun) • bandForcing ω m L p) ≤ DD →
      (∀ l, ENNReal.ofReal (averagedOscillation y L l ψ (cube z j)) ≤ Ψ) →
      let S (k : ℤ) := cube z j + Set.univ.pi fun _ : Fin d ↦
        Set.Ioo (-(3 : ℝ) ^ (k + 1)) ((3 : ℝ) ^ (k + 1))
      let X := ∑ k ∈ Finset.Ioc c m, shellSize γ k (S k) (ω k)
      let E (r : ℝ) := ENNReal.ofReal (homogErrorS r 1 z j (coeffField M.nu c ω) (sigmaBar M c))
      ENNReal.ofReal (twoRemDThree s M.nu (sigmaBar M c) σL ω c L m y e τ u (t • v) ψ z j) ≤
        E (1 / 16) * (Yf * Z) +
          ENNReal.ofReal (C * B) * (E (s / 8) * (1 + E (s / 8)) * DD) +
          ENNReal.ofReal (C * B * Real.sqrt γ) * X *
            (ENNReal.ofReal A * E (s / 8) * (1 + E (s / 8)) * (Y₁ + ENNReal.ofReal t * Y₂) +
              (Yn₁ + ENNReal.ofReal t * Yn₂ + Ψ + ENNReal.ofReal δ)) := by
  obtain ⟨C₁, hC₁, H⟩ := exists_twoRem_descending_defect_le d hs
  obtain ⟨Ca, hCa, Haff⟩ := exists_twoRem_affine_oscillation d
  obtain ⟨Cb, γ₀, hCb, hγ₀, Hband⟩ := exists_twoRem_band_drift_bound d hcstar
  obtain ⟨Cf, hCf, Hdrift⟩ := exists_twoRem_drift_forcing_le d
  set K := C₁ * (3 + Ca) + Cb * (1 + Ca) + Cf with hK
  have hK1 : 1 ≤ K := by
    have h1 : 1 ≤ C₁ * (3 + Ca) := by nlinarith only [hC₁, hCa]
    have h2 : 0 ≤ Cb * (1 + Ca) := mul_nonneg hCb (by linarith only [hCa])
    linarith only [h1, h2, hCf, hK]
  refine ⟨K * K, γ₀, by nlinarith only [hK1], hγ₀, ?_⟩
  intro M γ hM hγ ω hω n L' L m c hLm pair j hj hcj hcL x₀ y z hy hz e e' τ t ht he he' hτ u v
    ψ hψ σL b A B δ hb hA hbk hAk hB hB2 hB0 hδ hbB Yn₁ Y₁ Yn₂ Y₂ Yf Z DD Ψ h1 h2 hbox hfr₁
    hosc₂ hfr₂ hen hdr hpsi S X E
  set σ := sigmaBar M c with hσdef
  have hσ : 0 < σ := (Annealed.sigmaBar M c).2
  have hQm : MeasurableSet (cube z j) := (isBox_cube z j).measurableSet
  have hQb : cube z j ⊆ cube x₀ m := hz.trans hy
  have haff : ∀ (w : Vec d) (k : ℤ) (a : Vec d),
      MemLp (fun p ↦ vecDot a p) 2 (volume.restrict (cube w k)) := by
    intro w k a
    rw [← twoRemAffine_toFun w k a]
    exact (twoRemAffine w k a).memL2
  have huW : MemLp u.toFun 2 (volume.restrict (cube y L)) :=
    u.memL2.mono_measure (Measure.restrict_mono hy le_rfl)
  have hfW : MemLp (fun p ↦ u.toFun p - vecDot e p) 2 (volume.restrict (cube y L)) :=
    huW.sub (haff y L e)
  have hvW : MemLp (t • v).toFun 2 (volume.restrict (cube y L)) := (t • v).memL2
  -- oscillations of the parent computed in the child
  have hf : ∀ l, c - 1 ≤ l → ENNReal.ofReal (averagedOscillation y L l
      (fun p ↦ u.toFun p - vecDot e p) (cube z j)) ≤ Yn₁ := fun l hl ↦
    twoRem_averagedOscillation_le_of_boxes (c := c) hQm hz (le_min hl (by omega))
      fun U i hU hUW hi ↦ hbox U i hU (hUW.trans hy) hi
  have hvscale : ∀ l, averagedOscillation y L l (t • v).toFun (cube z j) =
      t * averagedOscillation y L l v.toFun (cube z j) := by
    intro l
    rw [H1Function.smul_toFun, twoRem_averagedOscillation_const_mul, abs_of_nonneg ht]
  -- the oscillations of `w`
  have hwosc : ∀ l, c - 1 ≤ l → ENNReal.ofReal (averagedOscillation y L l
      (fun p ↦ u.toFun p - (t • v).toFun p) (cube z j)) ≤
      ENNReal.ofReal (3 + Ca) * (Y₁ + ENNReal.ofReal t * Y₂) := by
    intro l hl
    have hu : ENNReal.ofReal (averagedOscillation y L l u.toFun (cube z j)) ≤
        Yn₁ + ENNReal.ofReal Ca := by
      have hfun : u.toFun = (fun p ↦ u.toFun p - vecDot e p) -
          fun p ↦ (-1) * vecDot e p := by
        funext p
        simp only [Pi.sub_apply]
        ring
      have h := twoRem_averagedOscillation_sub_le (l := l) hQm hz hfW
        ((haff y L e).const_mul (-1))
      rw [← hfun, twoRem_averagedOscillation_const_mul, abs_neg, abs_one, one_mul] at h
      exact (ENNReal.ofReal_le_ofReal h).trans (ENNReal.ofReal_add_le.trans
        (add_le_add (hf l hl) (ENNReal.ofReal_le_ofReal (Haff y L e he hQm hz l))))
    have hv : ENNReal.ofReal (averagedOscillation y L l (t • v).toFun (cube z j)) ≤
        ENNReal.ofReal t * Y₂ := by
      rw [hvscale, ENNReal.ofReal_mul ht]
      exact mul_le_mul' le_rfl ((hosc₂ l hl).2.trans h2)
    refine (ENNReal.ofReal_le_ofReal
      (twoRem_averagedOscillation_sub_le (l := l) hQm hz huW hvW)).trans
        (ENNReal.ofReal_add_le.trans ((add_le_add hu hv).trans ?_))
    have hYn : Yn₁ ≤ Y₁ := le_add_self.trans h1
    have h1Y : 1 ≤ Y₁ := le_self_add.trans h1
    have hCaY : ENNReal.ofReal Ca ≤ ENNReal.ofReal Ca * Y₁ := le_mul_of_one_le_right' h1Y
    have h3 : ENNReal.ofReal (3 + Ca) = 3 + ENNReal.ofReal Ca := by
      rw [ENNReal.ofReal_add (by norm_num) hCa, ENNReal.ofReal_ofNat]
    have hone : (1 : ℝ≥0∞) ≤ 3 + ENNReal.ofReal Ca := le_add_right (by norm_num)
    rw [h3]
    calc Yn₁ + ENNReal.ofReal Ca + ENNReal.ofReal t * Y₂
        ≤ (1 + ENNReal.ofReal Ca) * Y₁ + ENNReal.ofReal t * Y₂ := by
          rw [add_mul, one_mul]
          exact add_le_add (add_le_add hYn hCaY) le_rfl
      _ ≤ (3 + ENNReal.ofReal Ca) * Y₁ + (3 + ENNReal.ofReal Ca) * (ENNReal.ofReal t * Y₂) :=
          add_le_add (mul_le_mul' (add_le_add (by norm_num) le_rfl) le_rfl)
            (le_mul_of_one_le_left' hone)
      _ = _ := (mul_add _ _ _).symm
  -- the oscillations of `f - f_v - ψ`
  have hgosc : ∀ l, c - 1 ≤ l → ENNReal.ofReal (averagedOscillation y L l
      (fun p ↦ u.toFun p - vecDot e p - ((t • v).toFun p - vecDot (e + τ) p) - ψ p)
      (cube z j)) ≤ Yn₁ + ENNReal.ofReal t * Yn₂ + Ψ := by
    intro l hl
    have hfv : (fun p ↦ (t • v).toFun p - vecDot (e + τ) p) =
        fun p ↦ t * (v.toFun p - vecDot e' p) := by
      funext p
      rw [hτ, H1Function.smul_toFun, vecDot_smul_left]
      exact (mul_sub _ _ _).symm
    have hfvW : MemLp (fun p ↦ (t • v).toFun p - vecDot (e + τ) p) 2
        (volume.restrict (cube y L)) := hvW.sub (haff y L (e + τ))
    have h₁ := twoRem_averagedOscillation_sub_le (l := l) hQm hz (hfW.sub hfvW) hψ
    have h₂ := twoRem_averagedOscillation_sub_le (l := l) hQm hz hfW hfvW
    refine (ENNReal.ofReal_le_ofReal h₁).trans (ENNReal.ofReal_add_le.trans
      (add_le_add ((ENNReal.ofReal_le_ofReal h₂).trans (ENNReal.ofReal_add_le.trans
        (add_le_add (hf l hl) ?_))) (hpsi l)))
    rw [hfv, twoRem_averagedOscillation_const_mul, abs_of_nonneg ht, ENNReal.ofReal_mul ht]
    exact mul_le_mul' le_rfl (hosc₂ l hl).1
  -- the weighted oscillations of `w`
  have hfrac : ∀ i, c < i → i ≤ j → (∑' l : {l : ℤ // l ≤ i}, ENNReal.ofReal
      ((3 : ℝ) ^ (-(3 / 2 : ℝ) * ((i - l : ℤ) : ℝ)) *
        averagedOscillation y L l (fun p ↦ u.toFun p - (t • v).toFun p) (cube z j) ^ 2)) ≤
      (ENNReal.ofReal (3 + Ca) * (Y₁ + ENNReal.ofReal t * Y₂)) ^ 2 := by
    intro i hci hij
    have h := twoRem_descending_weightedOscillation_le hLm pair hj hij u.memL2 hvW hz
      (hfr₁ i hci hij) (B := ENNReal.ofReal t * Y₂) (by
        rw [H1Function.smul_toFun]
        exact twoRem_weightedOscillation_const_mul y L i t ht _ _ (hfr₂ i hci hij))
    refine h.trans (pow_le_pow_left' (mul_le_mul' ?_ le_rfl) 2)
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hCa])
  -- the band of the fresh shells
  obtain ⟨R, hR, hRb, hRsum⟩ := Hband M hM hγ z j L m (by omega) hLm.le ω hω hσ hB hB2
  have hdrift : ENNReal.ofReal (foForcing σ s z j (fun p ↦
      (u.toFun p - volumeAverage (cube y L) u.toFun) • bandForcing ω m L p)) ≤
      ENNReal.ofReal (Cf * B) * DD := by
    refine (Hdrift ⟨hs.1, hs.2.trans (by norm_num)⟩ (sigmaBar M) z j _ hσ
      (Annealed.sigmaBar M j).2).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hdr)
    exact mul_le_mul_of_nonneg_left hB0 hCf.le
  have hc : ∀ k ∈ Finset.Ioc c L, ∀ l, min k j < l → c - 1 ≤ l := fun k hk l hl ↦ by
    have := (Finset.mem_Ioc.1 hk).1
    omega
  have key := H ω c L m x₀ y z j hy hz e τ u (t • v) ψ hψ γ M.nu σ σL b A R hσ hb hA hR hbk hAk
    hRb (Yf * Z) (ENNReal.ofReal (3 + Ca) * (Y₁ + ENNReal.ofReal t * Y₂))
    (Yn₁ + ENNReal.ofReal t * Yn₂ + Ψ) (ENNReal.ofReal (Cf * B) * DD)
    (by
      have hg : (fun p ↦ u.grad p - (t • v).grad p) = fun p ↦ u.grad p - t • v.grad p := rfl
      rw [hg]
      exact hen)
    (fun k hk ↦ hfrac (min k j) (lt_min (Finset.mem_Ioc.1 hk).1 hcj) (min_le_right _ _))
    (fun k hk l hl _ ↦ hwosc l (hc k hk l hl))
    (fun k hk l hl _ ↦ hgosc l (hc k hk l hl)) hdrift
  refine key.trans ?_
  -- the shell sums
  have hX₁ : (∑ k ∈ Finset.Ioc c L, shellSize γ k (S k) (ω k)) ≤ X :=
    Finset.sum_le_sum_of_subset (Finset.Ioc_subset_Ioc_right hLm.le)
  have hX₂ : (∑ k ∈ Finset.Ioc L m, shellSize γ k (S k) (ω k)) ≤ X :=
    Finset.sum_le_sum_of_subset (Finset.Ioc_subset_Ioc_left (by omega))
  have hoscf : ENNReal.ofReal (cubeOscillation (cube z j) j
      (fun p ↦ u.toFun p - vecDot e p)) ≤ Yn₁ :=
    hbox _ j (isBox_cube z j) hQb (by omega)
  have hosca : ENNReal.ofReal (cubeOscillation (cube z j) j (fun p ↦ vecDot e p)) ≤
      ENNReal.ofReal Ca := by
    rw [← twoRem_cubeOscillation_eq_averaged]
    exact ENNReal.ofReal_le_ofReal (Haff z j e he hQm Set.Subset.rfl (j + 1))
  have hCK : C₁ * (3 + Ca) ≤ K := by
    have h : 0 ≤ Cb * (1 + Ca) := mul_nonneg hCb (by linarith only [hCa])
    linarith only [h, hCf, hK]
  have hbK : Cb * (1 + Ca) ≤ K := by
    have h : 0 ≤ C₁ * (3 + Ca) := mul_nonneg (zero_le_one.trans hC₁) (by linarith only [hCa])
    linarith only [h, hCf, hK]
  have hfK : Cf ≤ K := by
    have h : 0 ≤ C₁ * (3 + Ca) := mul_nonneg (zero_le_one.trans hC₁) (by linarith only [hCa])
    have h' : 0 ≤ Cb * (1 + Ca) := mul_nonneg hCb (by linarith only [hCa])
    linarith only [h, h', hK]
  have hKK : K ≤ K * K := le_mul_of_one_le_left (zero_le_one.trans hK1) hK1
  set F := ENNReal.ofReal A * E (s / 8) * (1 + E (s / 8)) with hF
  set Y := Y₁ + ENNReal.ofReal t * Y₂ with hY
  set W := Yn₁ + ENNReal.ofReal t * Yn₂ + Ψ + ENNReal.ofReal δ with hW
  have hdr' : E (s / 8) * (1 + E (s / 8)) * (ENNReal.ofReal (Cf * B) * DD) ≤
      ENNReal.ofReal (K * K * B) * (E (s / 8) * (1 + E (s / 8)) * DD) := by
    rw [mul_left_comm, mul_assoc]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (hfK.trans hKK) hB)) le_rfl
  have hosc3 : ENNReal.ofReal (C₁ * b) *
      (∑ k ∈ Finset.Ioc c L, shellSize γ k (S k) (ω k)) *
      (ENNReal.ofReal A * E (s / 8) * (1 + E (s / 8)) * (ENNReal.ofReal (3 + Ca) * Y) +
        (Yn₁ + ENNReal.ofReal t * Yn₂ + Ψ)) ≤
      ENNReal.ofReal (C₁ * (3 + Ca) * B * Real.sqrt γ) * X * (F * Y + W) := by
    have h3 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 + Ca) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hCa])
    have hin : F * (ENNReal.ofReal (3 + Ca) * Y) + (Yn₁ + ENNReal.ofReal t * Yn₂ + Ψ) ≤
        ENNReal.ofReal (3 + Ca) * (F * Y + W) := by
      rw [mul_add (ENNReal.ofReal (3 + Ca)) (F * Y) W, mul_left_comm F]
      exact add_le_add le_rfl (le_trans le_self_add (le_mul_of_one_le_left' h3))
    refine (mul_le_mul' (mul_le_mul' le_rfl hX₁) hin).trans ?_
    have hcb : ENNReal.ofReal (C₁ * b) * ENNReal.ofReal (3 + Ca) ≤
        ENNReal.ofReal (C₁ * (3 + Ca) * B * Real.sqrt γ) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans hC₁) hb)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h := mul_le_mul_of_nonneg_left hbB
        (mul_nonneg (zero_le_one.trans hC₁) (show 0 ≤ 3 + Ca by linarith only [hCa]))
      linear_combination h
    calc _ = (ENNReal.ofReal (C₁ * b) * ENNReal.ofReal (3 + Ca)) * X * (F * Y + W) := by ring
      _ ≤ _ := mul_le_mul' (mul_le_mul' hcb le_rfl) le_rfl
  have hlast : ENNReal.ofReal (σ⁻¹ * R * (3 : ℝ) ^ j) *
      (ENNReal.ofReal (cubeOscillation (cube z j) j (fun p ↦ u.toFun p - vecDot e p)) +
        ENNReal.ofReal |1 - σ / σL| *
          ENNReal.ofReal (cubeOscillation (cube z j) j (fun p ↦ vecDot e p))) ≤
      ENNReal.ofReal (Cb * (1 + Ca) * B * Real.sqrt γ) * X * (F * Y + W) := by
    have h1Ca : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + Ca) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith only [hCa])
    have hin : ENNReal.ofReal (cubeOscillation (cube z j) j
          (fun p ↦ u.toFun p - vecDot e p)) + ENNReal.ofReal |1 - σ / σL| *
          ENNReal.ofReal (cubeOscillation (cube z j) j (fun p ↦ vecDot e p)) ≤
        ENNReal.ofReal (1 + Ca) * (F * Y + W) := by
      have h1 : Yn₁ + ENNReal.ofReal δ ≤ W := by
        rw [hW]
        exact add_le_add (le_trans le_self_add le_self_add) le_rfl
      refine (add_le_add hoscf (mul_le_mul' (ENNReal.ofReal_le_ofReal hδ) hosca)).trans ?_
      refine le_trans ?_ (mul_le_mul' le_rfl (le_trans h1 le_add_self))
      rw [mul_add, mul_comm (ENNReal.ofReal δ)]
      refine add_le_add (le_mul_of_one_le_left' h1Ca) (mul_le_mul' ?_ le_rfl)
      exact ENNReal.ofReal_le_ofReal (by linarith only)
    refine (mul_le_mul' (hRsum.trans (mul_le_mul' le_rfl hX₂)) hin).trans ?_
    have hcb : ENNReal.ofReal (Cb * B * Real.sqrt γ) * ENNReal.ofReal (1 + Ca) =
        ENNReal.ofReal (Cb * (1 + Ca) * B * Real.sqrt γ) := by
      rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hCb hB) (Real.sqrt_nonneg _))]
      congr 1
      ring
    rw [← hcb]
    exact le_of_eq (by ring)
  have hsum : ENNReal.ofReal (C₁ * (3 + Ca) * B * Real.sqrt γ) +
      ENNReal.ofReal (Cb * (1 + Ca) * B * Real.sqrt γ) ≤
      ENNReal.ofReal (K * K * B * Real.sqrt γ) := by
    have hB' : 0 ≤ B * Real.sqrt γ := mul_nonneg hB (Real.sqrt_nonneg _)
    have h1 : 0 ≤ C₁ * (3 + Ca) := mul_nonneg (zero_le_one.trans hC₁) (by linarith only [hCa])
    have h2 : 0 ≤ Cb * (1 + Ca) := mul_nonneg hCb (by linarith only [hCa])
    have hle : C₁ * (3 + Ca) + Cb * (1 + Ca) ≤ K * K := by
      refine le_trans ?_ hKK
      linarith only [hCf, hK]
    have h3 := mul_le_mul_of_nonneg_right hle hB'
    rw [mul_assoc (C₁ * (3 + Ca)), mul_assoc (Cb * (1 + Ca)), mul_assoc (K * K),
      ← ENNReal.ofReal_add (mul_nonneg h1 hB') (mul_nonneg h2 hB'), ← add_mul]
    exact ENNReal.ofReal_le_ofReal h3
  refine (add_le_add (add_le_add (add_le_add le_rfl hdr') hosc3) hlast).trans ?_
  rw [add_assoc, ← add_mul, ← add_mul]
  exact add_le_add le_rfl (mul_le_mul' (mul_le_mul' hsum le_rfl) le_rfl)

end AnomalousScaling.TwoLevel
