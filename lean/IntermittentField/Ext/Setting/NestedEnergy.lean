module

public import IntermittentField.Frozen.Defs.energyTensor
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.SecondOrder.Crude.Chain
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.frobNorm
import IntermittentField.Ext.Setting.Height
import IntermittentField.Corollaries.LLN.Facts
import IntermittentField.Ceiling.Basic.Molecular
import IntermittentField.Frozen.tendsto_cells_nested
import IntermittentField.Frozen.exists_iIndepFun_brownianSL
import IntermittentField.Corollaries.DissPair.Nest
import IntermittentField.Genealogy.Config.Glue
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Frozen.exists_isSlBrownian
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Nested energy tensors at equal limiting heights

The fine cell and its tile are evaluated in the same model with the same outer cube.
Their joint limit is diagonal by Corollary 3.7(b) of *The intermittent field*, as used in *The
multifractal structure* (09-thin.tex:78).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace IntermittentField.Setting

private theorem nestedEnergy_poly_sq {d : ℕ} :
    ∃ C q : ℝ, ∀ x : Fin 2 → Mat d × Mat d,
      |MatrixChaos.frobNorm ((x 1).2 - (x 0).2) ^ 2| ≤ C * (1 + ‖x‖ ^ q) := by
  refine ⟨4 * (d : ℝ)^2, 2, fun x ↦ ?_⟩
  rw [abs_of_nonneg (sq_nonneg _), MatrixChaos.frobNorm_sq_eq_sum_entries,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  let A := (x 1).2 - (x 0).2
  have hA : ‖A‖ ≤ 2 * ‖x‖ := calc
    ‖A‖ ≤ ‖(x 1).2‖ + ‖(x 0).2‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + ‖x‖ := add_le_add
      ((norm_snd_le _).trans (norm_le_pi_norm x 1))
      ((norm_snd_le _).trans (norm_le_pi_norm x 0))
    _ = _ := by ring
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (2 * ‖x‖) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
      calc
        _ = |A i j| ^ 2 := by rw [sq_abs]
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _)
          ((norm_le_pi_norm (A i) j).trans ((norm_le_pi_norm A i).trans hA)) _
    _ = 4 * (d : ℝ)^2 * ‖x‖ ^ 2 := by simp; ring
    _ ≤ _ := by gcongr; linarith

/-- The expected average squared Frobenius difference between fine-cell and tile energy
tensors tends to zero when both heights have the same limit. -/
theorem tendsto_integral_cellAvg_nested_energy_sub_sq {d : ℕ} (hd : 2 ≤ d) {cstar lam : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hlam : 0 ≤ lam)
    {γ : ℕ → ℝ} (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    {M : ℕ → ABKModel d} (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) {m n k : ℕ → ℤ}
    (hnk : ∀ N, n N ≤ k N) (hkm : ∀ N, k N ≤ m N - 2)
    (hρ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ 1)
    (hnlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (hklim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (k N)) atTop (𝓝 lam)) :
    haveI : NeZero d := ⟨by omega⟩
    let F := fun N (y : Fin d → ℤ) ω ↦
      MatrixChaos.frobNorm
        (energyTensor (M N) (m N) (cube (latticePt (n N) y) (n N)) ω -
          energyTensor (M N) (m N)
            (cube (latticePt (n N) (SecondOrder.soCentre (n N) (k N + 2) y)) (k N)) ω) ^ 2
    (∀ᶠ N in atTop, Integrable (fun ω ↦ cellAvg (cellIndex d (n N) (m N - 2))
      (fun y ↦ F N y ω)) (M N).P.toMeasure) ∧
    Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ F N y ω)
      ∂(M N).P.toMeasure) atTop (𝓝 0) := by
  have : NeZero d := ⟨by omega⟩
  dsimp only
  obtain ⟨Ω₀, _, P₀, G₀, _, hG₀⟩ := MatrixChaos.exists_isSlBrownian hd
    (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Ω₁, _, P₁, X, _, hX, hdist⟩ := exists_iIndepFun_brownianSL hG₀
    (![lam.toNNReal, 0] : Fin 2 → ℝ≥0)
  let s : ℕ → Fin 2 → ℤ := fun N ↦ ![k N, n N]
  have hs (N : ℕ) : Antitone (s N) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [s]
  have hs0 (N : ℕ) : s N 0 ≤ m N - 2 := hkm N
  have hs1 (N : ℕ) : molecularRatio (M N).nu (γ N) cstar (s N 1 + 2) ≤ 1 := hρ N
  have hslim (j : Fin 2) :
      Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (s N j)) atTop (𝓝 lam) := by
    fin_cases j
    · exact hklim
    · exact hnlim
  have hlaw (j : Fin 2) : IdentDistrib (X j) (MatrixChaos.brownianSL hG₀
      (lam - if (j : ℕ) = 0 then 0 else lam).toNNReal) P₁ P₀ := by
    fin_cases j
    · simpa using hdist 0
    · simpa using hdist 1
  let g : (Fin 2 → Mat d × Mat d) → ℝ := fun x ↦ MatrixChaos.frobNorm ((x 1).2 - (x 0).2) ^ 2
  have hg : Continuous g := by
    simp only [g, MatrixChaos.frobNorm_sq_eq_sum_entries]
    fun_prop
  obtain ⟨_, _, hpoly, _⟩ := tendsto_cells_nested d hd cstar hcstar 2 (by omega) 1 γ hγ hγ0
    M hM hRot m s hs hs0 hs1 (fun _ ↦ lam) (fun _ ↦ hlam) hslim Ω₀ P₀ G₀ hG₀
    Ω₁ P₁ X hX hlaw
  obtain ⟨hi, _, ht⟩ := hpoly g hg nestedEnergy_poly_sq
  have hzero : ∀ᵐ ω ∂P₁, X 1 ω = 1 :=
    (hdist 1).symm.ae_snd (measurableSet_singleton (1 : Mat d)) (gnsplit_brownianSL_zero hG₀)
  have heq : ∀ ω, X 1 ω = 1 →
      g (fun j ↦
        let B := (((List.finRange 2).filter fun i ↦ i ≤ j).reverse.map fun i ↦ X i ω).prod
        (B, Real.exp (-lam) • (B.transpose * B))) = 0 := by
    intro ω hω
    have hr : List.finRange 2 = [0, 1] := rfl
    have h0 : List.filter (fun i : Fin 2 ↦ decide (i ≤ 0)) [0, 1] = [0] := by decide
    have h1 : List.filter (fun i : Fin 2 ↦ decide (i ≤ 1)) [0, 1] = [0, 1] := by decide
    simp only [g, hr, h0, h1, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      hω, one_mul, mul_one, sub_self, MatrixChaos.frobNorm_sq_eq_sum_entries,
      Matrix.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
  have hlim0 : (∫ ω, g (fun j ↦
        let B := (((List.finRange 2).filter fun i ↦ i ≤ j).reverse.map fun i ↦ X i ω).prod
        (B, Real.exp (-lam) • (B.transpose * B))) ∂P₁) = 0 :=
    integral_eq_zero_of_ae (hzero.mono heq)
  rw [hlim0] at ht
  have ha (N : ℕ) : s N ⟨2 - 1, by decide⟩ = n N := rfl
  have hb (N : ℕ) : s N 0 = k N := rfl
  have hc (N : ℕ) : s N 1 = n N := rfl
  simp only [g, ha, hb, hc, dpair_soCentre_self] at hi ht
  refine ⟨?_, ht⟩
  filter_upwards [hi] with N hN
  exact dpair_integrable_cellAvg (finite_cellIndex d _ _) _ fun y ↦ hN y y.2


/-- For a fixed number of scales from fine cells to tiles, the mean square difference is
uniformly small as intensity, molecular ratio and the error in the prescribed depth vanish. -/
theorem exists_integral_cellAvg_tile_energy_sub_sq_lt {d : ℕ} (hd : 2 ≤ d) {cstar lam : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hlam : 0 ≤ lam) (j : ℕ) {ε : ℝ} (hε : 0 < ε) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (γ : ℝ) (M : ABKModel d) (m n : ℤ),
        0 < γ → γ ≤ δ → IsShellModel M γ cstar → IsRotationInvariant M →
        n + j ≤ m - 2 → molecularRatio M.nu γ cstar (n + 2) ≤ δ →
        |γ * ((m : ℝ) - n - 2) * Real.log 3 - lam| ≤ δ →
        let G := fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
          MatrixChaos.frobNorm (energyTensor M m (cube (latticePt n y) n) ω -
            energyTensor M m (cube (latticePt n (SecondOrder.soCentre n (n + j + 2) y)) (n + j)) ω) ^ 2
        Integrable G M.P.toMeasure ∧ (∫ ω, G ω ∂M.P.toMeasure) < ε := by
  dsimp only
  by_contra! hbad
  let b := fun N : ℕ ↦ 1 / ((N : ℝ) + 1)
  have hb (N : ℕ) : 0 < b N ∧ b N ≤ 1 :=
    ⟨by dsimp [b]; positivity, (div_le_one (by positivity)).2 (by simp)⟩
  have hb₀ : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose γ M m n hγ hγb hM hRot hn hρ ht hfail using fun N ↦ hbad (b N) (hb N).1 (hb N).2
  have hγ₀ : Tendsto γ atTop (𝓝 0) := squeeze_zero (fun N ↦ (hγ N).le) hγb hb₀
  have hρ₀ := squeeze_zero (fun N ↦ molecularRatio_nonneg (M N).nu (hγ N) hcstar.1 (n N + 2)) hρ hb₀
  have ht₀ : Tendsto (fun N ↦ γ N * ((m N : ℝ) - n N - 2) * Real.log 3) atTop (𝓝 lam) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) ?_ hb₀)
    simpa only [Real.dist_eq] using ht
  have hn' (N : ℕ) : n N ≤ m N - 2 := by have := hn N; omega
  have hk (N : ℕ) : n N ≤ n N + (j : ℤ) := by omega
  have ht₁ : Tendsto (fun N ↦ γ N * ((m N : ℝ) - ((n N + (j : ℤ) : ℤ) : ℝ) - 2) * Real.log 3)
      atTop (𝓝 lam) := by
    have hh := ht₀.sub ((hγ₀.mul_const (j : ℝ)).mul_const (Real.log 3))
    rw [zero_mul, zero_mul, sub_zero] at hh
    refine hh.congr fun N ↦ ?_
    push_cast
    ring
  have hρ₁ : Tendsto (fun N ↦ molecularRatio (M N).nu (γ N) cstar (n N + j + 2)) atTop (𝓝 0) :=
    squeeze_zero (fun N ↦ molecularRatio_nonneg (M N).nu (hγ N) hcstar.1 _)
      (fun N ↦ (Corollaries.LLN.molecularRatio_anti (hγ N) hcstar.1 (by have := hk N; omega)).trans (hρ N)) hb₀
  have hν (N : ℕ) : 0 ≤ (M N).nu := (M N).nu_pos.le
  have hnlim := tendsto_height_of_molecularRatio_add_two hcstar hν hγ hγ₀ hn' hρ₀ ht₀
  have hklim := tendsto_height_of_molecularRatio_add_two hcstar hν hγ hγ₀ hn hρ₁ ht₁
  obtain ⟨hi, hlim⟩ := tendsto_integral_cellAvg_nested_energy_sub_sq hd hcstar hlam hγ hγ₀ hM hRot
    hk hn (fun N ↦ (hρ N).trans (hb N).2) hnlim hklim
  obtain ⟨N, hN, hlt⟩ := (hi.and (hlim.eventually (gt_mem_nhds hε))).exists
  exact (not_lt_of_ge (hfail N hN)) hlt

end IntermittentField.Setting
