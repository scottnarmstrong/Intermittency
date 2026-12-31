module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.TwoLevel.Defs.Partition
import AnomalousScaling.FirstOrder.PropAB.Cells
import AnomalousScaling.FirstOrder.Shell.Small
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Besov

/-!
# Differences of forcings

The linear and subadditive properties used in Step 3 of the proof of Proposition `p.oneshell`(b)
(`sections/13-first-order.tex:332-352`): the triangle inequality for `𝗊(U;·)`, the linearity of
the partition forcing `𝔊_k(φ)` in `φ`, and the amplitude of a difference of two forcings.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section4.Support (normalizedL2On normalizedL2On_nonneg normalizedL2On_add_le)
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open AnomalousScaling.TwoLevel (partitionForcing partitionShell partitionSupport partitionShell_eq_zero)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- The Euclidean norm of a square integrable field is square integrable. -/
theorem os3_memLp_vecNorm {μ : Measure (Vec d)} {g : Vec d → Vec d} (hg : MemLp g 2 μ) :
    MemLp (fun y ↦ vecNorm (g y)) 2 μ :=
  ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm.toContinuousLinearMap.comp_memLp'
    hg).norm

private theorem os3_vecNorm_sub_le (v w : Vec d) : vecNorm (v - w) ≤ vecNorm v + vecNorm w :=
  norm_sub_le (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 w)

/-- `‖g - h‖ ≤ ‖g‖ + ‖h‖` in `L̲²(U)`. -/
theorem os3_normalizedL2On_vecNorm_sub_le {U : Set (Vec d)} {g h : Vec d → Vec d}
    (hg : MemVectorL2 U g) (hh : MemVectorL2 U h) :
    normalizedL2On U (fun y ↦ vecNorm (g y - h y)) ≤
      normalizedL2On U (fun y ↦ vecNorm (g y)) + normalizedL2On U (fun y ↦ vecNorm (h y)) := by
  have hg' := os3_memLp_vecNorm hg
  have hh' := os3_memLp_vecNorm hh
  refine le_trans ?_ (normalizedL2On_add_le hg' hh')
  unfold normalizedL2On volumeAverage
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ENNReal.toReal_nonneg))
  refine integral_mono (os3_memLp_vecNorm (hg.sub hh)).integrable_sq
    (hg'.add hh').integrable_sq fun y ↦ ?_
  exact pow_le_pow_left₀ (vecNorm_nonneg _) (os3_vecNorm_sub_le _ _) 2

/-! ### The negative size -/

/-- The weighted averages whose `ℓ²` norm is `[F]_{B^{-s}_{2,2}(x+□_l)}`. -/
private noncomputable def os3Term (s : ℝ) (x : Vec d) (l : ℤ) (F : Vec d → Vec d)
    (p : ℕ × (Fin d → ℤ)) : ℝ≥0∞ :=
  (ENNReal.ofReal ((3 : ℝ) ^ (2 * s * ((l - p.1 : ℤ) : ℝ))) /
      (cellIndex d (l - p.1) l).ncard) ^ (1 / 2 : ℝ) *
    (cellIndex d (l - p.1) l).indicator (fun z ↦ ENNReal.ofReal (vecNorm (volumeAverageVec
      (rotCube 1 (x + (3 : ℝ) ^ (l - p.1) • fun i ↦ (z i : ℝ)) (l - p.1)) F))) p.2

private theorem os3_besov_eq (s : ℝ) (x : Vec d) (l : ℤ) (F : Vec d → Vec d) :
    besovNegSeminorm s 1 x l F =
      (∫⁻ p, os3Term s x l F p ^ (2 : ℝ) ∂Measure.count) ^ (1 / 2 : ℝ) := by
  rw [besovNegSeminorm, lintegral_count, ENNReal.tsum_prod']
  refine congrArg (· ^ (1 / 2 : ℝ)) (tsum_congr fun n ↦ ?_)
  have hfin := finite_cellIndex_of_le (d := d) (show l - n ≤ l by omega)
  rw [tsum_eq_sum (s := hfin.toFinset) fun z hz ↦ by
      simp only [os3Term]
      rw [Set.indicator_of_notMem (by simpa using hz), mul_zero, ENNReal.zero_rpow_of_pos two_pos],
    finsum_mem_eq_finite_toFinset_sum _ hfin, div_eq_mul_inv, mul_comm (∑ z ∈ _, _), ← mul_assoc,
    ← div_eq_mul_inv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' : z ∈ cellIndex d (l - n) l := by simpa using hz
  simp only [os3Term]
  rw [Set.indicator_of_mem hz', ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
    one_div, inv_mul_cancel₀ (two_ne_zero' ℝ), ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) zero_le_two, Real.rpow_two,
    Book.Ch02.vecNorm_sq_eq_vecNormSq]

private theorem os3_besov_add_le (s : ℝ) (x : Vec d) (l : ℤ) {F G H : Vec d → Vec d}
    (h : ∀ n : ℕ, ∀ z ∈ cellIndex d (l - n) l,
      let Q := rotCube (1 : Mat d) (x + (3 : ℝ) ^ (l - n) • fun i ↦ (z i : ℝ)) (l - n)
      vecNorm (volumeAverageVec Q H) ≤
        vecNorm (volumeAverageVec Q F) + vecNorm (volumeAverageVec Q G)) :
    besovNegSeminorm s 1 x l H ≤ besovNegSeminorm s 1 x l F + besovNegSeminorm s 1 x l G := by
  simp only [os3_besov_eq]
  refine le_trans ?_ (ENNReal.lintegral_Lp_add_le
    (measurable_of_countable (os3Term s x l F)).aemeasurable
    (measurable_of_countable (os3Term s x l G)).aemeasurable one_le_two)
  refine ENNReal.rpow_le_rpow (lintegral_mono fun p ↦ ENNReal.rpow_le_rpow ?_ zero_le_two)
    (by norm_num)
  simp only [os3Term, Pi.add_apply, ← mul_add]
  refine mul_le_mul' le_rfl ?_
  by_cases hp : p.2 ∈ cellIndex d (l - p.1) l
  · simp only [Set.indicator_of_mem hp]
    rw [← ENNReal.ofReal_add (vecNorm_nonneg _) (vecNorm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (h p.1 p.2 hp)
  · simp only [Set.indicator_of_notMem hp, add_zero, le_refl]

private theorem os3_integrableOn_cell {x : Vec d} {l k : ℤ} (hk : k ≤ l) {z : Fin d → ℤ}
    (hz : z ∈ cellIndex d k l) {F : Vec d → Vec d} (hF : MemVectorL2 (cube x l) F) (i : Fin d) :
    IntegrableOn (fun y ↦ F y i) (cube (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k) := by
  obtain ⟨h3, he⟩ := three_smul_mem_foCentres hk hz
  have h := foCentres_cube_subset h3 x
  rw [he] at h
  have : IsFiniteMeasure (volume.restrict (cube x l)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top x l).ne
  exact IntegrableOn.mono_set ((MemLp.eval hF i).integrable one_le_two) h

/-- `𝗊(U;g - h) ≤ 𝗊(U;g) + 𝗊(U;h)`. -/
theorem os3_negForcing_sub_le [NeZero d] {σ : ℝ} (hσ : 0 < σ) (x : Vec d) (t : ℤ)
    {g h : Vec d → Vec d} (hg : MemVectorL2 (cube x t) g) (hh : MemVectorL2 (cube x t) h) :
    foNegForcing σ x t (fun y ↦ g y - h y) ≤ foNegForcing σ x t g + foNegForcing σ x t h := by
  have : IsFiniteMeasure (volume.restrict (cube x t)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top x t).ne
  have hfin : ∀ f : Vec d → Vec d, MemVectorL2 (cube x t) f →
      besovNegSeminorm (1 / 4) 1 x t (fun y ↦ f y - volumeAverageVec (cube x t) f) ≠ ∞ :=
    fun f hf ↦ foProp_besovNegSeminorm_ne_top (by norm_num) (MemLp.sub hf (memLp_const _))
  have havg : volumeAverageVec (cube x t) (fun y ↦ g y - h y) =
      volumeAverageVec (cube x t) g - volumeAverageVec (cube x t) h := by
    funext i
    simp only [volumeAverageVec, volumeAverage, Pi.sub_apply]
    rw [integral_sub ((MemLp.eval hg i).integrable one_le_two)
      ((MemLp.eval hh i).integrable one_le_two), mul_sub]
  have hadd := os3_besov_add_le (d := d) (1 / 4) x t
    (F := fun y ↦ g y - volumeAverageVec (cube x t) g)
    (G := fun y ↦ h y - volumeAverageVec (cube x t) h)
    (H := fun y ↦ (g y - h y) - volumeAverageVec (cube x t) (fun y ↦ g y - h y))
    fun n z hz ↦ by
      intro Q
      have hQ : Q = cube (x + (3 : ℝ) ^ (t - n) • fun i ↦ (z i : ℝ)) (t - n) :=
        compare_rotCube_one _ _
      have : IsFiniteMeasure (volume.restrict Q) :=
        isFiniteMeasure_restrict.2 (hQ ▸ (volume_cube_lt_top _ _).ne)
      have hint : ∀ f : Vec d → Vec d, MemVectorL2 (cube x t) f → ∀ c : Vec d, ∀ i,
          Integrable (fun y ↦ f y i - c i) (volume.restrict Q) := fun f hf c i ↦ by
        refine Integrable.sub ?_ (integrable_const _)
        rw [hQ]
        exact os3_integrableOn_cell (by omega) hz hf i
      have e : volumeAverageVec Q
            (fun y ↦ (g y - h y) - volumeAverageVec (cube x t) (fun y ↦ g y - h y)) =
          volumeAverageVec Q (fun y ↦ g y - volumeAverageVec (cube x t) g) -
            volumeAverageVec Q (fun y ↦ h y - volumeAverageVec (cube x t) h) := by
        rw [havg]
        generalize volumeAverageVec (cube x t) g = cg
        generalize volumeAverageVec (cube x t) h = ch
        funext i
        simp only [volumeAverageVec, volumeAverage, Pi.sub_apply]
        rw [← mul_sub, ← integral_sub (hint g hg cg i) (hint h hh ch i)]
        refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_))
        ring
      rw [e]
      exact os3_vecNorm_sub_le _ _
  unfold foNegForcing
  rw [← mul_add, ← mul_add, ← ENNReal.toReal_add (hfin g hg) (hfin h hh)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨hfin g hg, hfin h hh⟩) hadd) (Real.rpow_nonneg zero_le_three _))
    (inv_nonneg.2 hσ.le)

/-! ### The partition forcing -/

private theorem os3_summable_forcing (j : ShellField d) (k : ℤ) (x : Vec d)
    (c : (Fin d → ℤ) → ℝ) : Summable fun y ↦ c y • partitionShell j k y x := by
  refine summable_of_ne_finset_zero (s := Fintype.piFinset fun i ↦
    Finset.Icc (⌊(3 : ℝ) ^ (-k) * x i⌋ - 1) (⌊(3 : ℝ) ^ (-k) * x i⌋ + 2)) fun y hy ↦ ?_
  rw [partitionShell_eq_zero j ?_, smul_zero]
  refine fun hx ↦ hy (Fintype.mem_piFinset.2 fun i ↦ Finset.mem_Icc.2 ?_)
  have h := hx i (Set.mem_univ i)
  have h3 : (0 : ℝ) < 3 ^ k := zpow_pos three_pos _
  set u := (3 : ℝ) ^ (-k) * x i with hu
  have hxu : x i = 3 ^ k * u := by rw [hu, zpow_neg, mul_inv_cancel_left₀ h3.ne']
  simp only [latticePt, Pi.smul_apply, smul_eq_mul, Set.mem_Icc] at h
  rw [hxu] at h
  have h1 : (y i : ℝ) - 3 / 4 ≤ u := le_of_mul_le_mul_left (by linarith only [h.1]) h3
  have h2 : u ≤ (y i : ℝ) + 3 / 4 := le_of_mul_le_mul_left (by linarith only [h.2]) h3
  have h4 := Int.floor_le u
  have h5 := Int.lt_floor_add_one u
  have h6 : ((⌊u⌋ - 2 : ℤ) : ℝ) < (y i : ℝ) := by push_cast; linarith only [h2, h4]
  have h7 : (y i : ℝ) < ((⌊u⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith only [h1, h5]
  rw [Int.cast_lt] at h6 h7
  omega

/-- `𝔊_k(φ - ψ) = 𝔊_k(φ) - 𝔊_k(ψ)` for functions integrable on the cube of the constants. -/
theorem os3_partitionForcing_sub (j : ShellField d) (k : ℤ) (z : Vec d) (mΞ : ℤ)
    {φ ψ : Vec d → ℝ} (hφ : IntegrableOn φ (cube z mΞ)) (hψ : IntegrableOn ψ (cube z mΞ))
    (x : Vec d) :
    partitionForcing j k z mΞ (fun y ↦ φ y - ψ y) x =
      partitionForcing j k z mΞ φ x - partitionForcing j k z mΞ ψ x := by
  unfold partitionForcing
  rw [← (os3_summable_forcing j k x _).tsum_sub (os3_summable_forcing j k x _)]
  refine tsum_congr fun y ↦ ?_
  have h : volumeAverage (cube (latticePt k y) (k + 1) ∩ cube z mΞ) (fun y ↦ φ y - ψ y) =
      volumeAverage (cube (latticePt k y) (k + 1) ∩ cube z mΞ) φ -
        volumeAverage (cube (latticePt k y) (k + 1) ∩ cube z mΞ) ψ := by
    unfold volumeAverage
    rw [integral_sub (hφ.mono_set Set.inter_subset_right) (hψ.mono_set Set.inter_subset_right),
      mul_sub]
  rw [h, ← sub_smul]
  congr 1
  ring

/-! ### The amplitude of a difference -/

private theorem os3_fracSeminorm_sub_le (s : ℝ) (U : Set (Vec d)) {g h : Vec d → Vec d}
    (hg : AEMeasurable g (volume.restrict U)) (hh : AEMeasurable h (volume.restrict U)) :
    fracSeminorm s U (fun y ↦ g y - h y) ≤ 2 * (fracSeminorm s U g + fracSeminorm s U h) := by
  rw [foShell_fracSeminorm_congr s (g := fun y ↦ g y - h y) (g' := fun y ↦ hg.mk g y - hh.mk h y)
      (by filter_upwards [hg.ae_eq_mk, hh.ae_eq_mk] with y h1 h2; rw [h1, h2]),
    foShell_fracSeminorm_congr s hg.ae_eq_mk, foShell_fracSeminorm_congr s hh.ae_eq_mk]
  have hg' := hg.measurable_mk
  have hh' := hh.measurable_mk
  generalize hg.mk g = g at hg' ⊢
  generalize hh.mk h = h at hh' ⊢
  set W : Vec d × Vec d → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (vecNorm (q.1 - q.2)) ^ (-((d : ℝ) + 2 * s)) with hW
  have hWm : Measurable W :=
    (ENNReal.measurable_ofReal.comp (((PiLp.continuous_toLp 2 _).comp
      (continuous_fst.sub continuous_snd)).norm).measurable).pow_const _
  set I : (Vec d → Vec d) → Vec d × Vec d → ℝ≥0∞ := fun F q ↦
    ENNReal.ofReal (vecNormSq (F q.1 - F q.2)) * W q with hI
  have hIm : ∀ F : Vec d → Vec d, Measurable F → Measurable (I F) := fun F hF ↦ by
    have hsq : Continuous fun v : Vec d ↦ vecNormSq v := by
      unfold vecNormSq vecDot
      fun_prop
    exact (ENNReal.measurable_ofReal.comp (hsq.measurable.comp
      ((hF.comp measurable_fst).sub (hF.comp measurable_snd)))).mul hWm
  have hpt : ∀ q, I (fun y ↦ g y - h y) q ≤ 2 * I g q + 2 * I h q := fun q ↦ by
    have hsq : vecNormSq ((g q.1 - h q.1) - (g q.2 - h q.2)) ≤
        2 * vecNormSq (g q.1 - g q.2) + 2 * vecNormSq (h q.1 - h q.2) := by
      simp only [vecNormSq, vecDot, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        nlinarith only [sq_nonneg (g q.1 i - g q.2 i + (h q.1 i - h q.2 i))]
    have h2 := ENNReal.ofReal_le_ofReal hsq
    rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (vecNormSq_nonneg _))
      (mul_nonneg zero_le_two (vecNormSq_nonneg _)), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h2
    simp only [hI, ← mul_assoc, ← add_mul]
    exact mul_le_mul' h2 le_rfl
  have hbound : (∫⁻ x in U, ∫⁻ y in U, I (fun y ↦ g y - h y) (x, y)) ≤
      2 * (∫⁻ x in U, ∫⁻ y in U, I g (x, y)) + 2 * ∫⁻ x in U, ∫⁻ y in U, I h (x, y) := by
    have htwo : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    have hm : Measurable fun x ↦ ∫⁻ y in U, I g (x, y) := (hIm g hg').lintegral_prod_right'
    rw [← lintegral_const_mul' _ _ htwo, ← lintegral_const_mul' _ _ htwo,
      ← lintegral_add_left (hm.const_mul 2)]
    refine lintegral_mono fun x ↦ ?_
    rw [← lintegral_const_mul' _ _ htwo, ← lintegral_const_mul' _ _ htwo,
      ← lintegral_add_left (f := fun y ↦ 2 * I g (x, y))
        (((hIm g hg').comp (measurable_prodMk_left (x := x))).const_mul 2)]
    exact lintegral_mono fun y ↦ hpt (x, y)
  have hsplit : ∀ F : Vec d → Vec d, fracSeminorm s U F =
      (volume U)⁻¹ ^ (1 / 2 : ℝ) * (∫⁻ x in U, ∫⁻ y in U, I F (x, y)) ^ (1 / 2 : ℝ) := fun F ↦
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  simp only [hsplit]
  rw [← mul_add, mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  refine (ENNReal.rpow_le_rpow hbound (by norm_num)).trans ?_
  rw [← mul_add, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine mul_le_mul' ?_ (ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num))
  exact (ENNReal.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 2 : ℝ) ≤ 1)).trans_eq
    (ENNReal.rpow_one 2)

private theorem os3_cellSize_sub_le {σ : ℝ} (hσ : 0 < σ) (s : ℝ) (x : Vec d) (k : ℤ)
    {g h : Vec d → Vec d} (hg : MemVectorL2 (cube x k) g) (hh : MemVectorL2 (cube x k) h)
    (hgf : fracSeminorm s (cube x k) g ≠ ∞) (hhf : fracSeminorm s (cube x k) h ≠ ∞) :
    foCellSize σ s x k (fun y ↦ g y - h y) ≤
      2 * (foCellSize σ s x k g + foCellSize σ s x k h) := by
  have h1 := os3_normalizedL2On_vecNorm_sub_le hg hh
  have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.add_ne_top.2 ⟨hgf, hhf⟩))
    (os3_fracSeminorm_sub_le s (cube x k) hg.aestronglyMeasurable.aemeasurable
      hh.aestronglyMeasurable.aemeasurable)
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hgf hhf, ENNReal.toReal_ofNat] at h2
  unfold foCellSize
  rw [← mul_add, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hσ.le)
  have h3 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_three (s * k))
  have h4 := normalizedL2On_nonneg (cube x k) fun y ↦ vecNorm (g y)
  have h5 := normalizedL2On_nonneg (cube x k) fun y ↦ vecNorm (h y)
  linarith only [h1, h3, h4, h5]

/-- A difference of forcings of amplitudes `θ₁`, `θ₂` has amplitude `4(θ₁ + θ₂)`. -/
theorem os3_amplitude_sub {σ s θ₁ θ₂ : ℝ} (hσ : 0 < σ) {x : Vec d} {t k : ℤ}
    {g h : Vec d → Vec d} (hg : HasFoAmplitude σ s θ₁ x t k g)
    (hh : HasFoAmplitude σ s θ₂ x t k h) :
    HasFoAmplitude σ s (4 * (θ₁ + θ₂)) x t k (fun y ↦ g y - h y) := by
  obtain ⟨hg2, hgf, hga, hgc⟩ := hg
  obtain ⟨hh2, hhf, hha, hhc⟩ := hh
  have hfrac := os3_fracSeminorm_sub_le s (cube x t) hg2.aestronglyMeasurable.aemeasurable
    hh2.aestronglyMeasurable.aemeasurable
  have htop : 2 * (fracSeminorm s (cube x t) g + fracSeminorm s (cube x t) h) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2 ⟨hgf, hhf⟩)
  have hf : foForcing σ s x t (fun y ↦ g y - h y) ≤
      2 * (foForcing σ s x t g + foForcing σ s x t h) := by
    have h2 := ENNReal.toReal_mono htop hfrac
    rw [ENNReal.toReal_mul, ENNReal.toReal_add hgf hhf, ENNReal.toReal_ofNat] at h2
    unfold foForcing
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2
      (Real.rpow_nonneg zero_le_three _)) (inv_nonneg.2 hσ.le)).trans_eq (by ring)
  have hn : ∀ f : Vec d → Vec d, 0 ≤ σ⁻¹ * normalizedL2On (cube x t) (fun y ↦ vecNorm (f y)) :=
    fun f ↦ mul_nonneg (inv_nonneg.2 hσ.le) (normalizedL2On_nonneg _ _)
  have hw : 0 ≤ (3 : ℝ) ^ (-(s * max ((t : ℝ) - k) 0)) := Real.rpow_nonneg zero_le_three _
  have hF : ∀ f : Vec d → Vec d,
      0 ≤ (3 : ℝ) ^ (-(s * max ((t : ℝ) - k) 0)) * foForcing σ s x t f :=
    fun f ↦ mul_nonneg hw (foForcing_nonneg hσ.le ..)
  have hθ₁ : 0 ≤ θ₁ := (add_nonneg (hn g) (hF g)).trans hga
  have hθ₂ : 0 ≤ θ₂ := (add_nonneg (hn h) (hF h)).trans hha
  refine ⟨MemLp.sub hg2 hh2, ne_top_of_le_ne_top htop hfrac, ?_, fun hkt ↦ ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (os3_normalizedL2On_vecNorm_sub_le hg2 hh2)
      (inv_nonneg.2 hσ.le)
    have h2 := mul_le_mul_of_nonneg_left hf hw
    linarith only [h1, h2, hga, hha, hn g, hn h, hF g, hF h]
  · set Z := foCentres d k t with hZ
    have hZf : Z.Finite := finite_foCentres hkt
    set a : (Fin d → ℤ) → ℝ := fun z ↦ foCellSize σ s (x + latticePt (k - 1) z) k g with ha
    set b : (Fin d → ℤ) → ℝ := fun z ↦ foCellSize σ s (x + latticePt (k - 1) z) k h with hb
    have hsum := fun (c : (Fin d → ℤ) → ℝ) ↦
      finsum_mem_eq_finite_toFinset_sum (fun z ↦ c z) hZf
    have hmean : ∀ (c : (Fin d → ℤ) → ℝ) (θ : ℝ), 0 ≤ θ →
        Real.sqrt ((∑ᶠ z ∈ Z, c z ^ 2) / Z.ncard) ≤ θ →
        (∑ᶠ z ∈ Z, c z ^ 2) / Z.ncard ≤ θ ^ 2 := fun c θ hθ h ↦ (Real.sqrt_le_left hθ).1 h
    have hA := hmean a θ₁ hθ₁ (hgc hkt)
    have hB := hmean b θ₂ hθ₂ (hhc hkt)
    have hpt : ∀ z ∈ hZf.toFinset,
        foCellSize σ s (x + latticePt (k - 1) z) k (fun y ↦ g y - h y) ^ 2 ≤
          8 * a z ^ 2 + 8 * b z ^ 2 := fun z hz ↦ by
      have hsub : cube (x + latticePt (k - 1) z) k ⊆ cube x t :=
        foCentres_cube_subset (by simpa [hZ] using hz) x
      have hfin : ∀ f : Vec d → Vec d, fracSeminorm s (cube x t) f ≠ ∞ →
          fracSeminorm s (cube (x + latticePt (k - 1) z) k) f ≠ ∞ := fun f hf ↦ by
        refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
          (by norm_num) (ENNReal.div_ne_top (volume_cube_lt_top x t).ne
            (volume_cube_pos _ _).ne')) hf)
          (foFracSeminorm_subset_le hsub (volume_cube_pos x t).ne' (volume_cube_lt_top x t).ne
            s f)
      have h1 := os3_cellSize_sub_le hσ s (x + latticePt (k - 1) z) k
        (hg2.mono_measure (Measure.restrict_mono hsub le_rfl))
        (hh2.mono_measure (Measure.restrict_mono hsub le_rfl)) (hfin g hgf) (hfin h hhf)
      have h0 : 0 ≤ foCellSize σ s (x + latticePt (k - 1) z) k (fun y ↦ g y - h y) :=
        mul_nonneg (inv_nonneg.2 hσ.le) (add_nonneg (normalizedL2On_nonneg _ _)
          (mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg))
      refine (pow_le_pow_left₀ h0 h1 2).trans ?_
      change (2 * (a z + b z)) ^ 2 ≤ _
      nlinarith only [sq_nonneg (a z - b z)]
    refine (Real.sqrt_le_left (by positivity)).2 ?_
    have hle : (∑ᶠ z ∈ Z, foCellSize σ s (x + latticePt (k - 1) z) k
          (fun y ↦ g y - h y) ^ 2) / Z.ncard ≤
        8 * ((∑ᶠ z ∈ Z, a z ^ 2) / Z.ncard) + 8 * ((∑ᶠ z ∈ Z, b z ^ 2) / Z.ncard) := by
      rw [hsum, hsum (fun z ↦ a z ^ 2), hsum (fun z ↦ b z ^ 2), ← mul_div_assoc,
        ← mul_div_assoc, ← add_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (Nat.cast_nonneg _)
    refine hle.trans ?_
    nlinarith only [hA, hB, mul_nonneg hθ₁ hθ₂, sq_nonneg θ₁, sq_nonneg θ₂]

end AnomalousScaling.FirstOrder
