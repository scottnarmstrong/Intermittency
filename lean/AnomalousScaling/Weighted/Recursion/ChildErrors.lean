module

public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Weighted.Defs.ShellSums
import AnomalousScaling.Weighted.Affine.OneStep
import AnomalousScaling.Weighted.Shells.Radius
import AnomalousScaling.Weighted.Shells.Transfer
import AnomalousScaling.Weighted.TransferA.Deterministic
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Root.Defs.Stability
import AnomalousScaling.Prelim.Measurability.Cutoff
import Algsuperdiff.Section3.Provider.Stream.IncrementGauge
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Error estimates on a good child

The shell perturbation and constant choice in Step 2 of AZ Lemma
l.wt.recursion (08:315–323).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.TwoLevel

variable {d : ℕ}

private theorem recursion_band_gauge [NeZero d] {γ σ : ℝ} (hσ : 0 < σ)
    (w : Window d) {i m top : ℤ} (hi : i ≤ w.scale) (hm : w.scale ≤ m)
    (htop : m ≤ top) {Q : Set (Vec d)} (hQ : Q ⊆ w.carrier) (ω : ℤ → ShellField d) :
    let q := shellBand ω w.scale m
    IsSkewW2Infty Q q ∧ skewSize σ i Q q ≤
      ENNReal.ofReal (σ⁻¹ * (3 : ℝ) ^ (γ * (w.scale : ℝ)) * windowShellSum γ top w ω) := by
  intro q
  have hsub : Q ⊆ w.nbhd (rhoC d + 3) := hQ.trans
    ((subset_closure.trans (closure_carrier_subset_nbhd_one w)).trans
      (w.nbhd_mono (by unfold rhoC rho2; linarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (cG d)])))
  have hmem : q ∈ w.perturbations γ (windowShellSum γ top w ω) := by
    obtain he | hl := hm.eq_or_lt
    · have hq : q = 0 := by
        funext x
        rw [show q x = shellBand ω w.scale m x from rfl, ← he]
        exact sub_self _
      rw [hq]
      have hzero : ShellField.matrixDerivativeNorm (0 : ShellField.MatrixDerivative d) = 0 :=
        le_antisymm Algsuperdiff.Section3.Provider.Stream.matrixDerivativeNorm_zero_le
          (ShellField.matrixDerivativeNorm_nonneg _)
      refine ⟨fun x _ ↦ differentiableAt_const _, fun x _ ↦ ?_, ?_⟩
      · simp [matTranspose]
      · simp [Window.radius, hzero]
    · exact shellBand_mem_windowPerturbations γ w hl htop ω
  obtain ⟨⟨hs, hd, L, hL⟩, hsize⟩ := skewSize_le_of_mem_perturbations
    (windowShellSum_nonneg γ top w ω) hσ hmem
  refine ⟨⟨fun x hx ↦ hs x (hsub hx), fun x hx ↦ hd x (hsub hx), L, hL.mono hsub⟩, ?_⟩
  refine le_trans ?_ hsize
  unfold skewSize
  exact mul_le_mul' le_rfl (add_le_add
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) hi))
      (essSup_mono_measure' (Measure.restrict_mono hsub le_rfl)))
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ (by norm_num) (by omega)))
      (essSup_mono_measure' (Measure.restrict_mono hsub le_rfl))))

private theorem recursion_centered_band [NeZero d] {ν : ℝ} (hν : 0 < ν)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d) (i a b m : ℤ) (ω : ℤ → ShellField d) :
    let Q := rotCube (R : Mat d) x i
    let H := fun s t ↦ volumeAverageMat Q (shellBand ω s t)
    let A : CoeffField d := fun y ↦ coeffField ν b ω y - H a b
    let q := shellBand ω b m
    IsUniformlyElliptic Q A ∧ matTranspose (H a m) = -H a m ∧
      (fun y ↦ A y + (q y - volumeAverageMat Q q)) =
        (fun y ↦ coeffField ν m ω y - H a m) := by
  intro Q H A q
  have hQ := rotCube_isDomain R.2 x i
  have hskew (s t : ℤ) : matTranspose (H s t) = -H s t := by
    ext j k
    change volumeAverage Q (fun y ↦ shellBand ω s t y k j) =
      -volumeAverage Q (fun y ↦ shellBand ω s t y j k)
    unfold volumeAverage
    have e : Set.EqOn (fun y ↦ shellBand ω s t y k j)
        (fun y ↦ -shellBand ω s t y j k) Q := fun y _ ↦
      congrFun (congrFun (matTranspose_shellBand ω s t y) j) k
    rw [setIntegral_congr_fun hQ.1.measurableSet e, integral_neg, mul_neg]
  refine ⟨?_, hskew _ _, ?_⟩
  · refine isUniformlyElliptic_rotCube_of_continuousOn R.2 hν
      ((continuous_coeffField ν b ω).sub continuous_const).continuousOn (fun y _ ↦ ?_)
    ext j k
    have h1 := coeffField_add_swap ν b ω y j k
    have h2 : H a b k j = -H a b j k := congrFun (congrFun (hskew a b) j) k
    change ((coeffField ν b ω y j k - H a b j k) +
      (coeffField ν b ω y k j - H a b k j)) / 2 = ν * (1 : Mat d) j k
    linarith only [h1, h2]
  have hband (y : Vec d) : shellBand ω a m y = shellBand ω a b y + q y := by
    dsimp only [q, shellBand]
    abel
  have havg : H a m = H a b + H b m := by
    ext j k
    change volumeAverage Q (fun y ↦ shellBand ω a m y j k) =
      volumeAverage Q (fun y ↦ shellBand ω a b y j k) +
        volumeAverage Q (fun y ↦ shellBand ω b m y j k)
    have hInt (s t : ℤ) : IntegrableOn (fun y ↦ shellBand ω s t y j k) Q :=
      ((contDiff_shellBand ω s t j k).continuous.continuousOn.integrableOn_compact
        hQ.2.1.isCompact_closure).mono_set subset_closure
    simp only [hband, Matrix.add_apply, q, volumeAverage, integral_add (hInt a b) (hInt b m), mul_add]
  funext y
  dsimp only [A, q]
  change coeffField ν b ω y - H a b + (shellBand ω b m y - H b m) = _
  rw [coeffField_eq_add_shellBand ν ω b m y, havg]
  abel

private theorem exists_recursion_centered_error (d : ℕ) [NeZero d] (hd : 2 ≤ d) {csl : ℝ}
    (hcsl : csl ∈ Set.Ioc 0 1) :
    ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∀ {ν cT σ : ℝ}, 0 < ν → 0 < σ → 0 ≤ cT → cT ≤ cb →
      ∀ {h : ℕ}, 1 ≤ h → ∀ (R : Matrix.orthogonalGroup (Fin d) ℝ) (x : Vec d)
      (i a b m : ℤ) (ω : ℤ → ShellField d),
      let Q := rotCube (R : Mat d) x i
      let q := shellBand ω b m
      IsSkewW2Infty Q q → skewSize σ i Q q ≤ ENNReal.ofReal (4 * cT * (h : ℝ)⁻¹) →
      homogErrorS (1 / 32) R x i (fun y ↦ coeffField ν b ω y -
        volumeAverageMat Q (shellBand ω a b)) σ ≤ cb / h →
      ∃ H : Mat d, matTranspose H = -H ∧
        homogErrorS (1 / 32) R x i (fun y ↦ coeffField ν m ω y - H) σ ≤ csl * (h : ℝ)⁻¹ := by
  obtain ⟨c, hc, K, hK, hpert⟩ := exists_homogErrorS_add_skew_le_two_mul d hd
  let cb := min 1 (min (c / 4) (csl / (2 + 8 * K)))
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hD : 0 < 2 + 8 * K := by positivity
  have hcb : cb ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨lt_min one_pos (lt_min (by positivity) (div_pos hcsl.1 hD)), min_le_left _ _⟩
  have hcb4 : 4 * cb ≤ c := by
    have H := (min_le_right 1 _).trans (min_le_left (c / 4) (csl / (2 + 8 * K)))
    linarith only [H]
  have hcbsl : 2 * cb + 8 * K * cb ≤ csl := by
    have H := (min_le_right 1 _).trans (min_le_right (c / 4) (csl / (2 + 8 * K)))
    change cb ≤ _ at H
    rw [le_div_iff₀ hD] at H
    linarith only [H]
  refine ⟨cb, hcb, ?_⟩
  intro ν cT σ hν hσ hcT hTc h hh R x i a b m ω Q q hq hsize hE
  have hhi : 0 ≤ (h : ℝ)⁻¹ := by positivity
  have hhi1 : (h : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hh)
  obtain ⟨ha, hH, heq⟩ := recursion_centered_band hν R x i a b m ω
  have h4 : 4 * cT * (h : ℝ)⁻¹ ≤ c := by
    calc
      _ ≤ 4 * cb * (h : ℝ)⁻¹ := by gcongr
      _ ≤ c * (h : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hcb4 hhi
      _ ≤ c := mul_le_of_le_one_right hc.le hhi1
  have h1 : cb / (h : ℝ) ≤ 1 := by
    rw [div_eq_mul_inv]
    exact (mul_le_of_le_one_right hcb.1.le hhi1).trans hcb.2
  have hperturbed := hpert R R.2 x i _ ha σ hσ _ hq
    (hsize.trans (ENNReal.ofReal_le_ofReal h4)) (hE.trans h1)
  rw [heq] at hperturbed
  refine ⟨_, hH, hperturbed.trans ?_⟩
  have hn := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsize
  rw [ENNReal.toReal_ofReal (by positivity)] at hn
  rw [div_eq_mul_inv] at hE
  have hT := mul_le_mul_of_nonneg_right hTc (mul_nonneg (show 0 ≤ 4 * K by positivity) hhi)
  have hCb := mul_le_mul_of_nonneg_right hcbsl hhi
  have hKcb := mul_nonneg (mul_nonneg hK0 hcb.1.le) hhi
  refine (add_le_add (mul_le_mul_of_nonneg_left hE two_pos.le)
    (mul_le_mul_of_nonneg_left hn hK0)).trans ?_
  rw [div_eq_mul_inv]
  linarith only [hCb, hT, hKcb]

private theorem recursion_small_band [NeZero d] {γ cstar σ cT : ℝ} (hγ : 0 < γ)
    (hcs : 0 < cstar) (hσ : 0 < σ) (hcT : 0 ≤ cT) {h : ℕ}
    (hpow : (3 : ℝ) ^ (γ * (h : ℝ)) ≤ 2) (s : Window d) {i m top : ℤ}
    (his : i ≤ s.scale) (hsi : (s.scale : ℝ) - i ≤ h)
    (hσratio : σ⁻¹ * (3 : ℝ) ^ (γ * (i : ℝ)) ≤ (3 / 2) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ)
    (hsm : s.scale ≤ m) (hmt : m ≤ top) {Q : Set (Vec d)} (hQ : Q ⊆ s.carrier)
    (ω : ℤ → ShellField d) (hx' : windowShellSum γ top s ω ≤ thetaOne cT cstar γ h) :
    IsSkewW2Infty Q (shellBand ω s.scale m) ∧
    skewSize σ i Q (shellBand ω s.scale m) ≤ ENNReal.ofReal (4 * cT * (h : ℝ)⁻¹) := by
  let θ := thetaOne cT cstar γ h
  have hhi : 0 ≤ (h : ℝ)⁻¹ := by positivity
  have hθnorm : ((3 / 2 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ) * θ =
      (3 / 2 : ℝ) * cT * (h : ℝ)⁻¹ := by
    dsimp only [θ, thetaOne]
    rw [Real.rpow_neg hcs.le, ← Real.sqrt_eq_rpow]
    field_simp [Real.sqrt_ne_zero'.2 hcs, Real.sqrt_ne_zero'.2 hγ]
  obtain ⟨hs, hsize⟩ := recursion_band_gauge (γ := γ) hσ s his hsm hmt hQ ω
  refine ⟨hs, hsize.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h3 : (3 : ℝ) ^ (γ * ((s.scale : ℝ) - i)) ≤ 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left hsi hγ.le)).trans hpow
  have HM : 0 ≤ (3 / 2 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ := by positivity
  calc
    _ = ((σ)⁻¹ * (3 : ℝ) ^ (γ * (i : ℝ))) *
          (3 : ℝ) ^ (γ * ((s.scale : ℝ) - i)) * windowShellSum γ top s ω := by
      have he : (3 : ℝ) ^ (γ * (s.scale : ℝ)) =
          (3 : ℝ) ^ (γ * (i : ℝ)) * (3 : ℝ) ^ (γ * ((s.scale : ℝ) - i)) := by
        rw [← Real.rpow_add three_pos]
        congr 1
        ring
      rw [he, ← mul_assoc]
    _ ≤ ((3 / 2 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ) * 2 * θ :=
      mul_le_mul (mul_le_mul (hσratio) h3 (by positivity) HM) hx'
        (windowShellSum_nonneg γ top s ω) (by positivity)
    _ ≤ _ := by
      rw [mul_right_comm _ 2 θ, hθnorm]
      linarith only [mul_nonneg hcT hhi]

/-- On the good event the parent-centred errors are small enough for good-child
regularity. The child-centred error at the child scale also controls its defect.
The choice of cb uses the doubled perturbation term in 08:321. -/
theorem exists_goodChild_recursion_errors (d : ℕ) [NeZero d] (hd : 2 ≤ d) {csl : ℝ}
    (hcsl : csl ∈ Set.Ioc 0 1) :
    ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∀ {γ cstar ν cT : ℝ}, 0 < γ → 0 < cstar → 0 < ν →
      0 ≤ cT → cT ≤ cb → ∀ {σbar : ℤ → ℝ}, (∀ i, 0 < σbar i) →
      (∀ i, (σbar i)⁻¹ * (3 : ℝ) ^ (γ * (i : ℝ)) ≤
        (3 / 2) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ) →
      ∀ {h : ℕ}, 2 ≤ h → (3 : ℝ) ^ (γ * (h : ℝ)) ≤ 2 →
      rhoC d + 3 ≤ (3 : ℝ) ^ h →
      ∀ {w : Window d} {j : Fin d → ℤ}, j ∈ cellIndex d 0 h →
      ∀ {m top : ℤ}, w.scale ≤ m → m ≤ top →
      ∀ ω : ℤ → ShellField d,
      let v := childWindow h w j
      let θ := thetaOne cT cstar γ h
      windowShellSum γ top w ω ≤ θ →
      windowShellSum γ w.scale v ω ≤ θ / 2 →
      ω ∉ badEvent ν σbar cb h v →
      (∀ i ∈ Finset.Icc v.scale (w.scale - 1), ∃ H : Mat d, matTranspose H = -H ∧
        homogErrorS (1 / 32) v.rot v.centre i (fun x ↦ coeffField ν m ω x - H) (σbar i) ≤
          csl * (h : ℝ)⁻¹) ∧
      (∃ H : Mat d, matTranspose H = -H ∧
        homogErrorS (1 / 16) v.rot v.centre v.scale
          (fun x ↦ coeffField ν m ω x - H) (σbar v.scale) ≤ csl * (h : ℝ)⁻¹) := by
  obtain ⟨cb, hcb, hpert⟩ := exists_recursion_centered_error d hd hcsl
  refine ⟨cb, hcb, ?_⟩
  intro γ cstar ν cT hγ hcs hν hcT hTc σbar hσ hσratio h hh hpow hρ w j hj m top hwm hmt ω v θ hx hz hbad
  have hv : v.scale + (h : ℤ) = w.scale := sub_add_cancel _ _
  have hvw : v.scale ≤ w.scale := sub_le_self _ (Int.natCast_nonneg h)
  have hq : shellRatio γ h ≤ 1 / 2 := by
    have hγh : γ * (h : ℝ) ≤ 1 := by
      by_contra! H
      have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 3) H
      rw [Real.rpow_one] at this
      linarith only [this, hpow]
    have H : (2 : ℝ) ≤ h := by exact_mod_cast hh
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
      (show -(1 - γ) * (h : ℝ) ≤ (-1 : ℝ) by nlinarith only [H, hγh])).trans
        (by rw [Real.rpow_neg_one]; norm_num)
  have hxv : windowShellSum γ top v ω ≤ θ := by
    have Hv := windowShellSum_child_le γ (hwm.trans hmt) hρ hj ω
    change windowShellSum γ top v ω ≤ windowShellSum γ (v.scale + h) v ω + _ at Hv
    rw [hv] at Hv
    have H := mul_le_mul hq hx (windowShellSum_nonneg γ top w ω) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [Hv, H, hz]
  have hsmall (i : ℤ) (hi : i ∈ Finset.Icc v.scale w.scale) :
      badError ν σbar h v i ω ≤ cb / h := by
    by_contra! h
    exact hbad ⟨i, hv.symm ▸ hi, h⟩
  have happly (s : Window d) (i a : ℤ) (his : i ≤ s.scale)
      (hsi : (s.scale : ℝ) - i ≤ h) (hsm : s.scale ≤ m)
      (hQ : rotCube (v.rot : Mat d) v.centre i ⊆ s.carrier)
      (hx' : windowShellSum γ top s ω ≤ θ)
      (hE : homogErrorS (1 / 32) v.rot v.centre i (fun y ↦ coeffField ν s.scale ω y -
        volumeAverageMat (rotCube (v.rot : Mat d) v.centre i) (shellBand ω a s.scale)) (σbar i) ≤ cb / h) :
      ∃ H : Mat d, matTranspose H = -H ∧
        homogErrorS (1 / 32) v.rot v.centre i (fun y ↦ coeffField ν m ω y - H) (σbar i) ≤
          csl * (h : ℝ)⁻¹ := by
    obtain ⟨hq, hsize⟩ := recursion_small_band hγ hcs (hσ i) hcT hpow s his hsi
      (hσratio i) hsm hmt hQ ω hx'
    exact hpert hν (hσ i) hcT hTc (by omega) v.rot v.centre i a s.scale m ω hq hsize hE
  constructor
  · intro i hi
    have hii := Finset.mem_Icc.1 hi
    have hil : i < w.scale := by omega
    refine happly w i i hil.le ?_ hwm (rotCube_child_subset hj (.inl hii.2)) hx ?_
    · have H := Int.cast_le (R := ℝ).2 hii.1
      rw [show v.scale = w.scale - (h : ℤ) from rfl, Int.cast_sub, Int.cast_natCast] at H
      linarith only [H]
    · have H := hsmall i (Finset.mem_Icc.2 ⟨hii.1, hil.le⟩)
      rw [badError_of_lt ν σbar (hv.symm ▸ hil), hv] at H
      have e : (fun y ↦ coeffField ν w.scale ω y - coeffField ν i ω y) =
          shellBand ω i w.scale := funext fun y ↦ by
        rw [coeffField_eq_add_shellBand ν ω i w.scale y, add_sub_cancel_left]
      rwa [e] at H
  · have H := hsmall w.scale (Finset.mem_Icc.2 ⟨hvw, le_rfl⟩)
    have H' : badError ν σbar h v (v.scale + h) ω ≤ cb / h := hv.symm ▸ H
    rw [badError_top] at H'
    have h0 : shellBand ω v.scale v.scale = 0 := funext fun y ↦ sub_self _
    have havg : volumeAverageMat v.carrier (shellBand ω v.scale v.scale) = 0 := by
      rw [h0]
      ext j k
      change volumeAverage v.carrier (fun _ ↦ 0) = 0
      simp only [volumeAverage, integral_zero, mul_zero]
    have H'' : homogErrorS (1 / 32) v.rot v.centre v.scale
        (fun y ↦ coeffField ν v.scale ω y - volumeAverageMat v.carrier (shellBand ω v.scale v.scale))
        (σbar v.scale) ≤ cb / h := by
      simpa only [havg, sub_zero] using H'
    obtain ⟨J, hJ, hE⟩ := happly v v.scale v.scale le_rfl (by simp)
      (hvw.trans hwm) (show rotCube (v.rot : Mat d) v.centre v.scale ⊆ v.carrier from subset_rfl) hxv H''
    refine ⟨J, hJ, ?_⟩
    exact (homogErrorS_antitone (by norm_num : (0 : ℝ) < 1 / 32)
      (by norm_num : (1 / 32 : ℝ) ≤ 1 / 16) v.rot v.centre v.scale
      (fun x ↦ coeffField ν m ω x - J) (σbar v.scale)).trans hE

end AnomalousScaling.Weighted
