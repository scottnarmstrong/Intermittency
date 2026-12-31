module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.brownianSL
public import AnomalousScaling.SecondOrder.Crude.Chain
import IntermittentField.Frozen.tendsto_cells_nested
public import IntermittentField.Corollaries.DissPair.Conv
import IntermittentField.Corollaries.DissPair.Space
import MatrixChaos.Frozen.exists_isSlBrownian
import IntermittentField.Corollaries.DissPair.Scale
import IntermittentField.Frozen.soCentre_iff
import IntermittentField.Corollaries.DissPair.Poly
import IntermittentField.Corollaries.DissPair.Limit
import IntermittentField.Corollaries.DissPair.Cell
import AnomalousScaling.Prelim.CountGeo.Paths

/-! # Parent and child: the second moments of `X_a - X` from Corollary 3.7(b) -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The index (at scale `k`) of the parent cell of the cell `y` of scale `k - N₀`. -/
@[expose] def dpairParent (N₀ : ℕ) (k : ℤ) (y : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ SecondOrder.soCentre (k - N₀) (k + 2) y i / 3 ^ N₀

theorem dpair_soCentre_eq (N₀ : ℕ) (k : ℤ) (y : Fin d → ℤ) :
    SecondOrder.soCentre (k - N₀) (k + 2) y = (3 : ℤ) ^ N₀ • dpairParent N₀ k y := by
  obtain ⟨hdvd, -⟩ := (soCentre_iff (n := k - N₀) (k := k) (by omega) y _).2 rfl
  ext i
  have h := hdvd i
  rw [show (k - (k - N₀)).toNat = N₀ by omega] at h
  simp only [dpairParent, Pi.smul_apply, smul_eq_mul]
  exact (Int.mul_ediv_cancel' h).symm

/-- The parent of the child `a` of the cell `y` of scale `k` is `y`. -/
theorem dpair_parent_iota (N₀ : ℕ) (k : ℤ) (y a : Fin d → ℤ) (ha : a ∈ cellIndex d (k - N₀) k) :
    dpairParent N₀ k (dpairIota N₀ y a) = y := by
  have h := (soCentre_iff (n := k - N₀) (k := k) (by omega) (dpairIota N₀ y a)
    ((3 : ℤ) ^ N₀ • y)).1 ⟨fun i ↦ by
      rw [show (k - (k - N₀)).toNat = N₀ by omega]
      exact ⟨y i, rfl⟩, by simpa [dpairIota] using ha⟩
  ext i
  simp only [dpairParent, ← h, Pi.smul_apply, smul_eq_mul]
  exact Int.mul_ediv_cancel_left _ (by positivity)

theorem dpair_latticePt_zero (k : ℤ) : latticePt k (0 : Fin d → ℤ) = 0 := by
  simp only [latticePt, Pi.zero_apply, Int.cast_zero]; exact smul_zero _

theorem dpair_vecDot_smul_transpose_mul (c : ℝ) (A : Mat d) (e : Vec d) :
    vecDot e (matVecMul (c • (A.transpose * A)) e) = c * vecNormSq (matVecMul A e) := by
  have h1 : vecDot e (matVecMul (c • (A.transpose * A)) e) =
      c * (e ⬝ᵥ (A.transpose * A) *ᵥ e) := by
    show e ⬝ᵥ (c • (A.transpose * A)) *ᵥ e = _
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [h1]
  congr 1
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rfl

theorem dpair_soCentre_self (k : ℤ) (y : Fin d → ℤ) : SecondOrder.soCentre k (k + 2) y = y := by
  symm
  refine (soCentre_iff (le_refl k) y y).1 ⟨fun i ↦ by simp, ?_⟩
  have h0 := dpair_latticePt_zero (d := d) k
  rw [mem_cellIndex_iff_cube, sub_self, h0, mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
  positivity

theorem latticePt_pow_smul (N₀ : ℕ) (k : ℤ) (q : Fin d → ℤ) :
    latticePt (k - N₀) ((3 : ℤ) ^ N₀ • q) = latticePt k q := by
  have h := latticePt_dpairIota (d := d) N₀ (n := k) (n' := k - N₀) rfl q 0
  have h0 := dpair_latticePt_zero (d := d) (k - N₀)
  rw [h0, add_zero] at h
  simpa [dpairIota] using h

theorem dpair_nested (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (N₀ : ℕ) :
    haveI : NeZero d := ⟨by omega⟩
    (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N - N₀) (m N - 2),
      Integrable (fun ω ↦ dpairX (M N) (m N) (n N - N₀) e y ω ^ 2) (M N).P.toMeasure ∧
      Integrable (fun ω ↦ dpairW (M N) (m N) (n N) lam e (dpairParent N₀ (n N) y) ω ^ 2)
        (M N).P.toMeasure ∧
      Integrable (fun ω ↦ (dpairX (M N) (m N) (n N - N₀) e y ω -
        dpairW (M N) (m N) (n N) lam e (dpairParent N₀ (n N) y) ω) ^ 2) (M N).P.toMeasure ∧
      AEMeasurable (dpairX (M N) (m N) (n N - N₀) e y) (M N).P.toMeasure ∧
      AEMeasurable (dpairW (M N) (m N) (n N) lam e (dpairParent N₀ (n N) y))
        (M N).P.toMeasure) ∧
    Tendsto (fun N ↦ cellAvg (cellIndex d (n N - N₀) (m N - 2)) fun y ↦
      ∫ ω, (dpairX (M N) (m N) (n N - N₀) e y.1 ω -
        dpairW (M N) (m N) (n N) lam e (dpairParent N₀ (n N) y.1) ω) ^ 2 ∂(M N).P.toMeasure)
      atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  obtain ⟨R', hR'⟩ := dpair_molecularRatio_le hcstar.1 (fun N ↦ (M N).nu) γ hγ hγ0 n R N₀ hϱ
  have hlim' := dpair_tendsto_height hcstar.1 (fun N ↦ (M N).nu) γ hγ hγ0 m n hn N₀ lam hlim
  obtain ⟨Ω₀, _, P₀, G₀, hP₀, hG₀⟩ := MatrixChaos.exists_isSlBrownian hd (σS2 := 1 / 2)
    (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Ω₁, _, P₁, hP₁, Xl, hind, hid⟩ := dpair_exists_indep hG₀ ![lam.toNNReal, 0]
  have hanti : ∀ N, Antitone (fun j : Fin 2 ↦ (![n N, n N - N₀] : Fin 2 → ℤ) j) := by
    intro N i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hn' : ∀ N, (![n N, n N - N₀] : Fin 2 → ℤ) ⟨0, by norm_num⟩ ≤ m N - 2 := fun N ↦ by
    simpa using hn N
  have hR'' : ∀ N, molecularRatio (M N).nu (γ N) cstar
      ((![n N, n N - N₀] : Fin 2 → ℤ) ⟨2 - 1, by norm_num⟩ + 2) ≤ R' := fun N ↦ by
    simpa using hR' N
  have hlim2 : ∀ j : Fin 2, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N)
      ((![n N, n N - N₀] : Fin 2 → ℤ) j)) atTop (𝓝 ((fun _ : Fin 2 ↦ lam) j)) := by
    intro j; fin_cases j
    · exact hlim
    · exact hlim'
  have hid' : ∀ j : Fin 2, IdentDistrib (Xl j) (MatrixChaos.brownianSL hG₀
      ((fun _ : Fin 2 ↦ lam) j - if (j : ℕ) = 0 then 0 else
        (fun _ : Fin 2 ↦ lam) ⟨j - 1, by omega⟩).toNNReal) P₁ P₀ := by
    intro j; fin_cases j
    · simpa using hid 0
    · simpa using hid 1
  obtain ⟨h1, h2, h3, h4⟩ := IntermittentField.tendsto_cells_nested d hd cstar hcstar 2 (by norm_num) R' γ hγ hγ0 M
      hM hRot m
    (fun N ↦ ![n N, n N - N₀]) hanti hn' hR'' (fun _ ↦ lam) (fun _ ↦ hlam) hlim2
    Ω₀ P₀ G₀ hG₀ Ω₁ P₁ Xl hind hid'
  -- the test functions
  let gu : (Fin 2 → Mat d × Mat d) → ℝ := fun x ↦ (vecDot e (matVecMul (x 1).2 e)) ^ 2
  let gw : (Fin 2 → Mat d × Mat d) → ℝ := fun x ↦
    (Real.exp (-lam) * vecNormSq (matVecMul (x 0).1 e)) ^ 2
  let gd : (Fin 2 → Mat d × Mat d) → ℝ := fun x ↦
    (vecDot e (matVecMul (x 1).2 e) - Real.exp (-lam) * vecNormSq (matVecMul (x 0).1 e)) ^ 2
  have hE : 0 < Real.exp (-lam) := Real.exp_pos _
  have hc1 : Continuous fun x : Fin 2 → Mat d × Mat d ↦ vecDot e (matVecMul (x 1).2 e) :=
    (dpair_continuous_vecDot e).comp (continuous_snd.comp (continuous_apply 1))
  have hc0 : Continuous fun x : Fin 2 → Mat d × Mat d ↦
      Real.exp (-lam) * vecNormSq (matVecMul (x 0).1 e) :=
    continuous_const.mul ((dpair_continuous_vecNormSq e).comp (continuous_fst.comp (continuous_apply 0)))
  have hb1 : ∀ x : Fin 2 → Mat d × Mat d, |vecDot e (matVecMul (x 1).2 e)| ≤
      d ^ 2 * ‖e‖ ^ 2 * ‖x‖ := fun x ↦
    (dpair_abs_vecDot_le (x 1).2 e).trans (by
      gcongr
      exact (norm_snd_le _).trans (norm_le_pi_norm x 1))
  have hb0 : ∀ x : Fin 2 → Mat d × Mat d, |Real.exp (-lam) * vecNormSq (matVecMul (x 0).1 e)| ≤
      Real.exp (-lam) * (d ^ 3 * ‖e‖ ^ 2) * ‖x‖ ^ 2 := fun x ↦ by
    have h3 : |vecNormSq (matVecMul (x 0).1 e)| ≤ d ^ 3 * ‖e‖ ^ 2 * ‖x‖ ^ 2 :=
      (dpair_abs_vecNormSq_le (x 0).1 e).trans (by
        gcongr
        exact (norm_fst_le _).trans (norm_le_pi_norm x 0))
    rw [abs_mul, abs_of_pos hE, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using h3) hE.le
  have hpu : ∃ Cg q : ℝ, ∀ x, |gu x| ≤ Cg * (1 + ‖x‖ ^ q) := by
    refine dpair_poly_of_le (A := (d ^ 2 * ‖e‖ ^ 2) ^ 2) (B := 0) (by positivity) le_rfl
      fun x ↦ ?_
    simp only [gu]
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |vecDot e (matVecMul (x 1).2 e)| ^ 2 ≤ (d ^ 2 * ‖e‖ ^ 2 * ‖x‖) ^ 2 := by
          gcongr; exact hb1 x
      _ = _ := by ring
  have hpw : ∃ Cg q : ℝ, ∀ x, |gw x| ≤ Cg * (1 + ‖x‖ ^ q) := by
    refine dpair_poly_of_le (A := 0) (B := (Real.exp (-lam) * (d ^ 3 * ‖e‖ ^ 2)) ^ 2) le_rfl
      (by positivity) fun x ↦ ?_
    simp only [gw]
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |Real.exp (-lam) * vecNormSq (matVecMul (x 0).1 e)| ^ 2 ≤
          (Real.exp (-lam) * (d ^ 3 * ‖e‖ ^ 2) * ‖x‖ ^ 2) ^ 2 := by gcongr; exact hb0 x
      _ = _ := by ring
  have hpd : ∃ Cg q : ℝ, ∀ x, |gd x| ≤ Cg * (1 + ‖x‖ ^ q) := by
    refine dpair_poly_of_le (A := 2 * (d ^ 2 * ‖e‖ ^ 2) ^ 2)
      (B := 2 * (Real.exp (-lam) * (d ^ 3 * ‖e‖ ^ 2)) ^ 2) (by positivity) (by positivity)
      fun x ↦ ?_
    simp only [gd]
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have h1 := hb1 x
    have h0 := hb0 x
    have hs := abs_sub (vecDot e (matVecMul (x 1).2 e))
      (Real.exp (-lam) * vecNormSq (matVecMul (x 0).1 e))
    have ha := abs_nonneg (vecDot e (matVecMul (x 1).2 e))
    have hb := abs_nonneg (Real.exp (-lam) * vecNormSq (matVecMul (x 0).1 e))
    set a := |vecDot e (matVecMul (x 1).2 e)|
    set b := |Real.exp (-lam) * vecNormSq (matVecMul (x 0).1 e)|
    have hab : |vecDot e (matVecMul (x 1).2 e) -
        Real.exp (-lam) * vecNormSq (matVecMul (x 0).1 e)| ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
      have ht := abs_nonneg (vecDot e (matVecMul (x 1).2 e) -
        Real.exp (-lam) * vecNormSq (matVecMul (x 0).1 e))
      nlinarith [sq_nonneg (a - b), mul_le_mul hs hs ht (add_nonneg ha hb)]
    calc _ ≤ 2 * a ^ 2 + 2 * b ^ 2 := hab
      _ ≤ 2 * (d ^ 2 * ‖e‖ ^ 2 * ‖x‖) ^ 2 +
          2 * (Real.exp (-lam) * (d ^ 3 * ‖e‖ ^ 2) * ‖x‖ ^ 2) ^ 2 := by gcongr
      _ = _ := by ring
  let Xn : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Fin 2 → Mat d × Mat d := fun N y ω j ↦
    (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N - N₀)
        (SecondOrder.soCentre (n N - N₀) ((![n N, n N - N₀] : Fin 2 → ℤ) j + 2) y))
        ((![n N, n N - N₀] : Fin 2 → ℤ) j)) ω,
      energyTensor (M N) (m N) (cube (latticePt (n N - N₀)
        (SecondOrder.soCentre (n N - N₀) ((![n N, n N - N₀] : Fin 2 → ℤ) j + 2) y))
        ((![n N, n N - N₀] : Fin 2 → ℤ) j)) ω)
  let Yn : Ω₁ → Fin 2 → Mat d × Mat d := fun ω j ↦
    ((((List.finRange 2).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod,
      Real.exp (-lam) •
        ((((List.finRange 2).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod.transpose *
          (((List.finRange 2).filter fun i ↦ i ≤ j).reverse.map fun i ↦ Xl i ω).prod))
  have hmeas : ∀ N, ∀ y ∈ cellIndex d (n N - N₀) (m N - 2),
      AEMeasurable (Xn N y) (M N).P.toMeasure := h1
  have hXu : ∀ N y ω, vecDot e (matVecMul (Xn N y ω 1).2 e) =
      dpairX (M N) (m N) (n N - N₀) e y ω := fun N y ω ↦ by
    show vecDot e (matVecMul (energyTensor (M N) (m N) (cube (latticePt (n N - N₀)
      (SecondOrder.soCentre (n N - N₀) (n N - N₀ + 2) y)) (n N - N₀)) ω) e) = _
    rw [dpair_soCentre_self]; rfl
  have hXw : ∀ N y ω, Real.exp (-lam) * vecNormSq (matVecMul (Xn N y ω 0).1 e) =
      dpairW (M N) (m N) (n N) lam e (dpairParent N₀ (n N) y) ω := fun N y ω ↦ by
    show Real.exp (-lam) * vecNormSq (matVecMul (cubeMatrix (M N).nu_pos (m N) 0 (cube
      (latticePt (n N - N₀) (SecondOrder.soCentre (n N - N₀) (n N + 2) y)) (n N)) ω) e) = _
    rw [dpair_soCentre_eq N₀ (n N) y, latticePt_pow_smul]; rfl
  have hgu : ∀ N y ω, gu (Xn N y ω) = dpairX (M N) (m N) (n N - N₀) e y ω ^ 2 :=
    fun N y ω ↦ by simp only [gu, hXu]
  have hgw : ∀ N y ω, gw (Xn N y ω) =
      dpairW (M N) (m N) (n N) lam e (dpairParent N₀ (n N) y) ω ^ 2 :=
    fun N y ω ↦ by simp only [gw, hXw]
  have hgd : ∀ N y ω, gd (Xn N y ω) = (dpairX (M N) (m N) (n N - N₀) e y ω -
      dpairW (M N) (m N) (n N) lam e (dpairParent N₀ (n N) y) ω) ^ 2 :=
    fun N y ω ↦ by simp only [gd, hXu, hXw]
  obtain ⟨iu, -, -⟩ : (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N - N₀) (m N - 2),
      Integrable (fun ω ↦ gu (Xn N y ω)) (M N).P.toMeasure) ∧
      Integrable (fun ω ↦ gu (Yn ω)) P₁ ∧ _ := h3 gu (hc1.pow 2) hpu
  obtain ⟨iw, -, -⟩ : (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N - N₀) (m N - 2),
      Integrable (fun ω ↦ gw (Xn N y ω)) (M N).P.toMeasure) ∧
      Integrable (fun ω ↦ gw (Yn ω)) P₁ ∧ _ := h3 gw (hc0.pow 2) hpw
  obtain ⟨id, -, htend⟩ : (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N - N₀) (m N - 2),
      Integrable (fun ω ↦ gd (Xn N y ω)) (M N).P.toMeasure) ∧ Integrable (fun ω ↦ gd (Yn ω)) P₁ ∧
      Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N - N₀) (m N - 2))
        (fun y ↦ gd (Xn N y ω)) ∂(M N).P.toMeasure) atTop (𝓝 (∫ ω, gd (Yn ω) ∂P₁)) :=
    h3 gd ((hc1.sub hc0).pow 2) hpd
  have hone : ∀ᵐ ω ∂P₁, Xl 1 ω = 1 := by
    have h01 : IdentDistrib (Xl 1) (MatrixChaos.brownianSL hG₀ 0) P₁ P₀ := hid 1
    exact h01.symm.ae_snd (measurableSet_singleton (1 : Mat d)) (dpair_brownianSL_zero_ae hd hG₀)
  have hY : ∀ ω, Xl 1 ω = 1 → gd (Yn ω) = 0 := by
    intro ω h1
    have hfr : List.finRange 2 = [0, 1] := rfl
    simp only [gd, Yn, hfr]
    have hf1 : List.filter (fun i : Fin 2 ↦ decide (i ≤ 1)) [0, 1] = [0, 1] := by decide
    have hf0 : List.filter (fun i : Fin 2 ↦ decide (i ≤ 0)) [0, 1] = [0] := by decide
    rw [hf1, hf0]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, h1, one_mul, mul_one, List.singleton_append]
    rw [dpair_vecDot_smul_transpose_mul, sub_self]
    simp
  have hz : ∫ ω, gd (Yn ω) ∂P₁ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hone] with ω hω
    exact hY ω hω
  rw [hz] at htend
  refine ⟨?_, ?_⟩
  · filter_upwards [iu, iw, id] with N hu hw hd y hy
    refine ⟨by simpa only [hgu] using hu y hy, by simpa only [hgw] using hw y hy,
      by simpa only [hgd] using hd y hy, ?_, ?_⟩
    · have := hc1.measurable.comp_aemeasurable (hmeas N y hy)
      simpa only [Function.comp_def, hXu] using this
    · have := hc0.measurable.comp_aemeasurable (hmeas N y hy)
      simpa only [Function.comp_def, hXw] using this
  · refine htend.congr' ?_
    filter_upwards [id] with N hN
    rw [dpair_integral_cellAvg (finite_cellIndex d (n N - N₀) (m N - 2))
      (fun y ω ↦ gd (Xn N y.1 ω)) fun y ↦ hN y.1 y.2]
    simp only [hgd]

end

end IntermittentField
