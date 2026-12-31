module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import IntermittentField.Frozen.Defs.energyTensor
public import ScalarMultifractal.WeightedRecursion.Defs
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Inviscid.MeasureProps.Mean.Symm
import QuenchedIntermittency.Lower.Bad.NestedGeometry
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Dimension.Local.Main
import ScalarMultifractal.WeightedRecursion.Averages
import ScalarMultifractal.WeightedRecursion.Recursion
import ScalarMultifractal.WeightedRecursion.Shifts

/-! # The weighted recursion (Lemma 5.4)

Source: `sections/05-dimension.tex:177-209`. On a good cell `I'` the local comparison (Lemma 5.3)
and the conditions (ii)-(iv) give the contraction `⨍_{Q ⊆ I'} y_Q^q ≤ ρ' y_{V_{I'}}^q` with
`ρ' = 6 C_cmp C_loc e^{-ϖ}`; the recursion over the blocks and the sum over the shifts are
`average_goodLeaf_le`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local

namespace ScalarMultifractal.WeightedRecursion

variable {d : ℕ}

/-- `ρ < 1` and (e.dm.rate): under (P2), `2 ρ^{1-δ_b} ≤ e^{-(1-ε/5)ϖ}` with `δ_b = ε/10`. -/
theorem recursionRate_bounds (hd : 1 ≤ d) {Ccmp Λ q ε : ℝ} (hC : 1 ≤ Ccmp)
    (hΛ : 0 ≤ Λ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hP2 : Real.log (2 * (6 * 3 ^ d * Ccmp * (2 * d))) ≤ ε / 10 * decayExponent d Λ q) :
    recursionRate d Ccmp Λ q < 1 ∧
      2 * recursionRate d Ccmp Λ q ^ (1 - ε / 10) ≤
        Real.exp (-((1 - ε / 5) * decayExponent d Λ q)) := by
  have hϖ := decayExponent_nonneg d hΛ hq
  rw [recursionRate]
  generalize decayExponent d Λ q = ϖ at *
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have h3 : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have hC1 : 1 ≤ 6 * 3 ^ d * Ccmp * (2 * d) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) h3) hC) (by linarith only [hd'])
  generalize 6 * 3 ^ d * Ccmp * (2 * d) = A at *
  have hA : 0 < A := zero_lt_one.trans_le hC1
  have h2A := (Real.log_le_iff_le_exp (by positivity)).1 hP2
  obtain ⟨hε0, hε1⟩ := hε
  constructor
  · have h := mul_le_mul_of_nonneg_right h2A (Real.exp_pos (-ϖ)).le
    rw [← Real.exp_add] at h
    have h1 : Real.exp (ε / 10 * ϖ + -ϖ) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith only [hϖ, hε1])
    linarith only [h, h1]
  · rw [Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul]
    have h := mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hC1
      (by linarith only [hε0] : 1 - ε / 10 ≤ 1)) zero_le_two
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (h.trans h2A) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    ring_nf

/-- The energy density: `tr 𝕐^{(0,ν)}_Q = ⨍_Q f` for all `Q ⊆ D`, with `f = (ν/σ̄_0)|J|²`. -/
theorem exists_energyDensity (M : ABKModel d) (ω : ℤ → ShellField d) :
    ∃ f : Vec d → ℝ, (∀ y, 0 ≤ f y) ∧ IntegrableOn f (cube 0 0) ∧
      ∀ Q ⊆ cube (0 : Vec d) 0, Matrix.trace (energyTensor M 0 Q ω) = volumeAverage Q f := by
  have := neZero_of_model M
  have hσ : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  have hint (a : Fin d) := ivpropA_integrable_entry ⟨M.nu, M.nu_pos⟩ ω a a
  refine ⟨fun y ↦ M.nu / sigmaBar M 0 *
    ∑ a, ((gradMatrix M.nu_pos 0 ω y).transpose * gradMatrix M.nu_pos 0 ω y) a a,
    fun y ↦ mul_nonneg (div_nonneg M.nu_pos.le hσ.le) (Finset.sum_nonneg fun a _ ↦ ?_),
    (integrable_finsetSum _ fun a _ ↦ hint a).const_mul _, fun Q hQ ↦ ?_⟩
  · simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  · have hQi (a : Fin d) := (hint a).mono_measure (Measure.restrict_mono hQ le_rfl)
    simp only [volumeAverage]
    rw [integral_const_mul, integral_finsetSum _ fun a _ ↦ hQi a]
    simp only [energyTensor, Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul,
      volumeAverageMat, volumeAverage, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- The average over the family `cubeCells` is the average over the cell indices. -/
theorem average_cubeCells_eq_cellAvg (z : Fin d → ℤ) {l n : ℤ} (hn : n ≤ l)
    (F : Set (Vec d) → ℝ) :
    ((cubeCells z l n hn).card : ℝ)⁻¹ * ∑ Q ∈ cubeCells z l n hn, F Q =
      cellAvg (cellIndex d n l) fun y ↦ F (cube (latticePt l z + latticePt n y) n) := by
  rw [quenched_cellAvg_eq (finite_cellIndex d n l) fun y ↦ F (cube (latticePt l z + latticePt n y) n),
    Cells.sum_cubeCells, Cells.card_cubeCells, TwoLevel.ncard_cellIndex_eq_pow hn, inv_mul_eq_div]

/-- The bracket of (e.dm.cmp) under the conditions of a good cell. -/
private theorem contraction_arith {C T s e D g Z E q c : ℝ} (hC : 0 ≤ C) (hq : 0 < q) (hg : 0 < g)
    (hZ : 0 ≤ Z) (hD : 0 ≤ D) (hE : 0 ≤ E) (hc : 1 ≤ c) (hT : T ≤ 3 * c * E) (hs : s ≤ E)
    (he : e ≤ E) (hZg : Z ≤ g ^ (-(3 / 8) : ℝ)) (hDg : D * g ^ (q / 4) ≤ E) :
    C * (T + s + e + D * g ^ q * Z ^ (2 * q)) ≤ 6 * C * c * E := by
  have h1 : Z ^ (2 * q) ≤ g ^ (-(3 / 4 * q)) := by
    refine (Real.rpow_le_rpow hZ hZg (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul hg.le]
    ring_nf
  have h2 : D * g ^ q * Z ^ (2 * q) ≤ E := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq_of_le ?_ hDg)
    rw [mul_assoc, ← Real.rpow_add hg]
    ring_nf
  have h3 : E ≤ c * E := le_mul_of_one_le_left hE hc
  refine (mul_le_mul_of_nonneg_left (by linarith only [h2, h3, hT, hs, he] :
    T + s + e + D * g ^ q * Z ^ (2 * q) ≤ 6 * c * E) hC).trans_eq (by ring)

open Classical in
/-- **Lemma 5.4 (weighted recursion).** The constants `k_*`, `ε_*`, `C'`, `C_ch` (`C_exc = 2C'C_ch`)
and `C_cmp`, `γ₀` are those of the local comparison (Lemma 5.3). Let `q`, `ε`, `Λ`, `b`, `ε₂`
satisfy (P1)-(P4), and let `γ` and the block depth `M` satisfy `γ ≤ γ₀`,
`3^{d(b+2)q} γ^{q/4} ≤ e^{-ϖ}` and `M ≥ b + 2`, which (P7) grants for `γ ≤ γ₁`. Then, for every
sample `ω`, `ρ < 1`, and the average over the leaves `P` of `I₀` of `1_{E_good}(P) y_P^q` is at most
`M (2ρ^{1-δ_b})^{K-2} y_{I₀}^q`, and at most `2 (2ρ^{1-δ_b})^{K-2} y_{I₀}^q`. -/
theorem weighted_recursion (d : ℕ) (hd : 2 ≤ d) :
    ∃ (k : ℕ) (εs C' Cch : ℝ), 4 ≤ k ∧ εs ∈ Set.Ioc 0 1 ∧ 1 ≤ C' ∧ 1 ≤ Cch ∧
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ Ccmp γ₀ : ℝ, 1 ≤ Ccmp ∧ γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
    ∀ q ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 4),
    ∀ Λ : ℝ, 1 ≤ Λ →
      Real.log (2 * (6 * 3 ^ d * Ccmp * (2 * d))) ≤ ε / 10 * decayExponent d Λ q →
    ∀ b : ℕ, k + 4 ≤ b →
      (3 : ℝ) ^ (-((b : ℝ) * q / 2)) ≤ Real.exp (-decayExponent d Λ q) →
    ∀ ε₂ ∈ Set.Ioc 0 εs, 2 * C' * Cch * b * ε₂ ≤ 1 →
      ε₂ ^ (2 * q) ≤ Real.exp (-decayExponent d Λ q) →
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      (3 : ℝ) ^ (d * ((b : ℝ) + 2) * q) * γ ^ (q / 4) ≤ Real.exp (-decayExponent d Λ q) →
    ∀ Mdep : ℕ, b + 2 ≤ Mdep →
    ∀ (n0 : ℤ) (z : Fin d → ℤ), closure (cube (latticePt (-n0) z) (-n0)) ⊆ cube 0 0 →
    ∀ K : ℕ, 4 ≤ K → ∀ ω : ℤ → ShellField d,
    let N : ℤ := n0 + K * (Mdep + b + 2 : ℕ)
    let S : ℝ := cellAvg (cellIndex d (-N) (-n0)) fun y ↦
      if IsGoodLeaf M γ q Λ ε₂ (ε / 10) b Mdep n0 z K
          (latticePt (-n0) z + latticePt (-N) y) ω then
        Matrix.trace (energyTensor M 0 (cube (latticePt (-n0) z + latticePt (-N) y) (-N)) ω) ^ q
      else 0
    let R : ℝ := (2 * recursionRate d Ccmp Λ q ^ (1 - ε / 10)) ^ (K - 2) *
      Matrix.trace (energyTensor M 0 (cube (latticePt (-n0) z) (-n0)) ω) ^ q
    recursionRate d Ccmp Λ q < 1 ∧ S ≤ Mdep * R ∧ S ≤ 2 * R := by
  have : NeZero d := ⟨by lia⟩
  obtain ⟨k, εs, C', Cch, hk, hεs, hC', hCch, H⟩ := localComparison d hd
  refine ⟨k, εs, C', Cch, hk, hεs, hC', hCch, fun cstar hc ↦ ?_⟩
  obtain ⟨Ccmp, γ₀, hC, hγ₀, H⟩ := H cstar hc
  refine ⟨Ccmp, γ₀, hC, hγ₀, ?_⟩
  intro q hq ε hε Λ hΛ hP2 b hb hP3 ε₂ hε₂ hexc hP4 γ M hM hγ hγ1 Mdep hMdep n0 z hI0 K hK ω N S R
  have hroot : cube (latticePt (-n0) z) (-n0) ⊆ cube 0 0 := subset_closure.trans hI0
  have hn0 := neg_nonpos.1 (FirstOrder.foGood_scale_le hroot)
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hd1 : (1 : ℝ) ≤ 2 * d := by
    have : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.2 hd
    linarith only [this]
  obtain ⟨hρ1, -⟩ := recursionRate_bounds (by lia : 1 ≤ d) hC (by linarith only [hΛ]) hq hε hP2
  obtain ⟨f, hf, hfint, hY⟩ := exists_energyDensity M ω
  have hρ' : 0 < 6 * Ccmp * (2 * d) * Real.exp (-decayExponent d Λ q) := by positivity
  have hρ : 3 ^ d * (6 * Ccmp * (2 * d) * Real.exp (-decayExponent d Λ q)) =
      recursionRate d Ccmp Λ q := by
    rw [recursionRate]
    ring
  -- the contraction on the good cells
  have hG (ι j : ℕ) (v : Fin d → ℤ)
      (hv : latticePt (innerScale n0 b (Mdep + b + 2) ι j) v ∈ cube (latticePt (-n0) z) (-n0))
      (hgood : IsGood M γ q Λ ε₂ b Mdep n0 z ι j v ω) :
      (cellAvg (cellIndex d (outerScale n0 (Mdep + b + 2) ι (j + 1))
          (innerScale n0 b (Mdep + b + 2) ι j)) fun y ↦
        volumeAverage (cube (latticePt (innerScale n0 b (Mdep + b + 2) ι j) v +
          latticePt (outerScale n0 (Mdep + b + 2) ι (j + 1)) y)
          (outerScale n0 (Mdep + b + 2) ι (j + 1))) f ^ q) ≤
      6 * Ccmp * (2 * d) * Real.exp (-decayExponent d Λ q) *
        volumeAverage (cube (latticePt (innerScale n0 b (Mdep + b + 2) ι j) v)
        (outerScale n0 (Mdep + b + 2) ι j)) f ^ q := by
    obtain ⟨hint, herr, hsh, hbot⟩ := hgood
    have htop := outerScale_le n0 (Mdep + b + 2) ι j
    have hl : innerScale n0 b (Mdep + b + 2) ι j ≤ -2 - b := by rw [innerScale]; lia
    have hV := ((cube_subset_cube_succ (QuenchedIntermittency.qilowB_lattice_mem_ancestor (by rw [innerScale]; lia) v)).trans
      (hint.subset_root hv)).trans hroot
    rw [← innerScale_sub, ← innerScale_add n0 b (Mdep + b + 2) ι j] at *
    generalize innerScale n0 b (Mdep + b + 2) ι j = l at *
    have hln : l - Mdep ≤ l := sub_le_self l (Int.natCast_nonneg Mdep)
    have h := (H γ M hM hγ b l (l - Mdep) hb hl hln v hV ε₂ q hε₂ hexc hq ω
      (fun r hr ↦ herr r hr 0 (by have := (Finset.mem_Icc.1 hr).2; lia))
      (herr (l + 2) (Finset.mem_Icc.2 ⟨le_rfl, by lia⟩) (l + 2) le_rfl)).1
    rw [average_cubeCells_eq_cellAvg v hln fun Q ↦ Matrix.trace (energyTensor M 0 Q ω) ^ q,
      hY _ hV] at h
    have hcells (y : cellIndex d (l - Mdep) l) : Matrix.trace (energyTensor M 0
        (cube (latticePt l v + latticePt (l - Mdep) y) (l - Mdep)) ω) =
        volumeAverage (cube (latticePt l v + latticePt (l - Mdep) y) (l - Mdep)) f :=
      hY _ (((cube_cellPartition hln (latticePt l v)).2.1 y.1 y.2).trans
        ((TwoLevel.chainA_cube_subset _ (by lia)).trans hV))
    simp only [hcells] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (compare_average_nonneg hf) q))
    exact contraction_arith (by linarith only [hC]) hq.1 hγ0 (upperShellSize_nonneg _ _ _ _)
      (by positivity) (Real.exp_pos _).le hd1 hbot hP3 hP4 hsh hγ1
  have hmain : S ≤ 2 * R := by
    have h := average_goodLeaf_le (δ := ε / 10) (n := -N) hf (hfint.mono_set hroot) hq hρ'
      (hρ.trans_le hρ1.le) (by lia : 2 ≤ K) (fun ι j _ v hv hg ↦ ⟨hg.1, hG ι j v hv hg⟩) le_rfl
    rw [hρ, ← hY _ hroot, mul_assoc] at h
    refine le_of_eq_of_le (congrArg (cellAvg _) (funext fun y ↦ ?_)) h
    have hP : cube (latticePt (-n0) z + latticePt (-N) y) (-N) ⊆ cube (latticePt (-n0) z) (-n0) :=
      (cube_cellPartition (by simp only [N]; lia) (latticePt (-n0) z)).2.1 y.1 y.2
    rw [hY _ (hP.trans hroot)]
  have hR : 0 ≤ R := by
    simp only [R]
    rw [hY _ hroot]
    have h0 : 0 ≤ recursionRate d Ccmp Λ q := hρ ▸ by positivity
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (compare_average_nonneg hf) q)
  refine ⟨hρ1, hmain.trans (mul_le_mul_of_nonneg_right ?_ hR), hmain⟩
  exact Nat.ofNat_le_cast.2 (by lia)

end ScalarMultifractal.WeightedRecursion
