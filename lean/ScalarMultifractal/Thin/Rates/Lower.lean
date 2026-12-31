module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import ScalarMultifractal.Thin.Rates.Tree
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Inviscid.Limit.Solution
import ScalarMultifractal.OrderOne.Clock.Viscosity
import ScalarMultifractal.Thin.Rates.Enlarged
import ScalarMultifractal.Thin.Rates.Increments
import ScalarMultifractal.Thin.Trees.Limit
import ScalarMultifractal.Thin.Trees.Viscosity

/-! # The averages at zero viscosity are large with high probability (Theorem 3.14, Step 3)

Source: `sections/09-thin.tex`, proof of Theorem 3.14, Step 3. The good cells of `Tree` give lower bounds for the averages
over all cells at the viscosities `ν_i ↓ 0`; the lower bounds are closed conditions on finitely many quantities which
converge almost surely, so they hold for the averages at `ν = 0` on an event of probability at least `1 - u₀`. The slopes
`S₀ = (e_a)` give the vector case and `S₀ = ξ` the scalar case. -/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Thin.Block ScalarMultifractal.Increments
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Rates

variable {d : ℕ}

/-- Averages of functions which are large on a fixed part of the cells. -/
private theorem average_ge {α : Type*} {T C : Finset α} (hT : T ⊆ C) {m : ℝ} (hC : 0 < C.card)
    (hm : m * C.card ≤ T.card) {w : ℝ≥0∞} {f : α → ℝ≥0∞} (h : ∀ y ∈ T, w ≤ f y) :
    ENNReal.ofReal m * w ≤ (∑ y ∈ C, f y) / (C.card : ℝ≥0∞) := by
  have hC0 : (C.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hC.ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hC0) (Or.inl (ENNReal.natCast_ne_top _))]
  calc ENNReal.ofReal m * w * C.card = ENNReal.ofReal (m * C.card) * w := by
        rw [ENNReal.ofReal_mul' (Nat.cast_nonneg _), ENNReal.ofReal_natCast]; ring
    _ ≤ (T.card : ℝ≥0∞) * w := by
        gcongr
        exact ENNReal.ofReal_le_of_le_toReal (by simpa using hm)
    _ = ∑ y ∈ T, w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ y ∈ T, f y := Finset.sum_le_sum h
    _ ≤ _ := Finset.sum_le_sum_of_subset hT

/-- `σ̄_0/σ̄_{2-N} ≥ c e^H` at small viscosity. -/
private theorem exists_ratio_ge (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ c : ℝ, 0 < γ₀ ∧ 0 < c ∧ ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      γ ≤ γ₀ → ∀ N : ℕ, 4 ≤ N → molecularRatio M.nu γ cstar (4 - (N : ℤ)) ≤ 1 →
      c * Real.exp (((N : ℝ) - 2) * γ * Real.log 3) ≤ sigmaBar M 0 / sigmaBar M (2 - (N : ℤ)) := by
  obtain ⟨γ₀, C, hγ₀, H⟩ := OrderOne.Clock.exists_log_sigmaBar_div_sub_depth_le d hd cstar hc
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨min γ₀ 1, Real.exp (-(2 * |C| + 4 * Real.log 3 + 1)), by positivity, Real.exp_pos _,
    fun γ M hM hR hγ N hN hρ ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hγ1 : γ ≤ 1 := hγ.trans (min_le_right _ _)
  have hr : 0 < sigmaBar M 0 / sigmaBar M (2 - (N : ℤ)) :=
    div_pos (Annealed.sigmaBar M 0).2 (Annealed.sigmaBar M _).2
  have h := (abs_le.1 (H γ hγ0 (hγ.trans (min_le_left _ _)) M hM hR (2 - (N : ℤ)) 0 (by omega))).1
  rw [show 2 - (N : ℤ) + 2 = 4 - (N : ℤ) by ring] at h
  have hρ0 : 0 ≤ molecularRatio M.nu γ cstar (4 - (N : ℤ)) := by
    unfold molecularRatio
    have := hc.1
    positivity
  have h1 : Real.log (1 + molecularRatio M.nu γ cstar (4 - (N : ℤ))) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by linarith only [hρ0])).trans (by linarith only [hρ])
  have h2 : Real.sqrt γ * |Real.log γ| ≤ 2 := by
    have := Real.abs_log_mul_self_rpow_lt γ (1 / 2) hγ0 hγ1 (by norm_num)
    rw [← Real.sqrt_eq_rpow, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at this
    linarith only [this]
  have h3 : C * Real.sqrt γ * |Real.log γ| ≤ 2 * |C| := by
    have h4 : 0 ≤ Real.sqrt γ * |Real.log γ| := by positivity
    calc C * Real.sqrt γ * |Real.log γ| = C * (Real.sqrt γ * |Real.log γ|) := by ring
      _ ≤ |C| * (Real.sqrt γ * |Real.log γ|) := mul_le_mul_of_nonneg_right (le_abs_self C) h4
      _ ≤ |C| * 2 := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      _ = _ := mul_comm _ _
  have h4 := mul_le_mul_of_nonneg_right hγ1 hl3.le
  rw [← Real.exp_add, ← Real.le_log_iff_exp_le hr]
  push_cast at h
  linarith only [h, h1, h3, h4]

/-- The sequence `ν_i` tends to zero. -/
private theorem tendsto_nu {γ cstar : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) {ν : ℕ → {v : ℝ // 0 < v}}
    (h : ∀ i : ℕ, ∀ m : ℤ, -(i : ℤ) ≤ m → molecularRatio (ν i).1 γ cstar m ≤ 1 / ((i : ℝ) + 1)) :
    Tendsto ν atTop (comap Subtype.val (𝓝[>] 0)) := by
  refine tendsto_comap_iff.2 (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun i ↦ (ν i).2⟩)
  have h1 (i : ℕ) : ((ν i).1) ^ 2 ≤ cstar / γ * (1 / ((i : ℝ) + 1)) := by
    have h2 := h i 0 (by omega)
    rw [molecularRatio, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one, div_le_iff₀ hc] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hγ]
    linarith only [h2]
  have h2 : Tendsto (fun i ↦ ((ν i).1) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun i ↦ sq_nonneg _) h1 ?_
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (cstar / γ)
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  rw [Real.sqrt_zero] at h3
  exact h3.congr fun i ↦ Real.sqrt_sq (ν i).2.le

/-- The average of the powers `q` of the energies of the cells, for the slopes `S₀`. -/
@[expose] noncomputable def energyAvg {ι : Type} [Fintype ι] (S₀ : ι → Vec d) (q : ℝ) (N : ℕ)
    (A : VectorMeasure (Vec d) (Mat d)) : ℝ≥0∞ :=
  (∑ y ∈ cellFin d (-(N : ℤ)) (-2), ENNReal.ofReal (quadForm S₀
    ((volume (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))).toReal⁻¹ •
      A (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ)))) ^ q)) / ((cellFin d (-(N : ℤ)) (-2)).card : ℝ≥0∞)

/-- The average of `(∑_a |𝔹_Q S₀_a|²)^q` over the cells, at `ν = 0`. -/
@[expose] noncomputable def gradAvg [NeZero d] {ι : Type} [Fintype ι] (S₀ : ι → Vec d) (q : ℝ) (N : ℕ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  (∑ y ∈ cellFin d (-(N : ℤ)) (-2), ENNReal.ofReal ((slopeSq fun a ↦ matVecMul
    (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω) (S₀ a)) ^ q)) /
      ((cellFin d (-(N : ℤ)) (-2)).card : ℝ≥0∞)

/-- The average over the cells of the largest normalized increment of the components, at `ν = 0`. -/
@[expose] noncomputable def incrAvg [NeZero d] {ι : Type} [Fintype ι] (S₀ : ι → Vec d) (q : ℝ) (N : ℕ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  (∑ y ∈ cellFin d (-(N : ℤ)) (-2), ENNReal.ofReal ((((3 : ℝ) ^ (2 - (N : ℤ))) ^ (2 * q))⁻¹) *
    Finset.univ.sup fun a ↦ pairMean (inviscidSolution 0 (S₀ a) ω) (2 * q)
      (cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ)))) / ((cellFin d (-(N : ℤ)) (-2)).card : ℝ≥0∞)

/-- The exponents of the three averages. -/
private theorem exp_mul_rpow {c a x H q : ℝ} (hc : 0 ≤ c) :
    Real.exp a * (c * Real.exp (x * H)) ^ q = c ^ q * Real.exp (a + q * x * H) := by
  rw [Real.mul_rpow hc (Real.exp_pos _).le, ← Real.exp_mul, Real.exp_add]
  ring_nf

/-- **The lower bounds at `ν = 0`.** -/
theorem exists_lower_averages (ι : Type) [Fintype ι] (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) {q : ℝ} (hq : 0 < q) (hq1 : 2 * q ≤ 1) {x₀ θ J₀ v : ℝ} (hJ₀ : 0 ≤ J₀)
    (hv : 0 < v) (hθ : 0 < θ) (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
    (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (hband : ∀ C₀ : ℝ, ∀ᶠ L : ℝ in atTop, 0 < L ∧ C₀ ≤ θ * L ∧ ∃ B : ℝ, 0 < B ∧
      let Y := fun ω ↦ Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ L.toNNReal ω)
      ∀ S : ι → Vec d, slopeSq S = 1 → ∀ σ, σ = x₀ - 4 * θ ∨ σ = x₀ + 4 * θ →
        ENNReal.ofReal (100 * 3 ^ d * Real.exp (-((J₀ + v / 2) * L))) ≤
          P₀ {ω | Real.exp ((σ - θ / 2) * L) ≤ quadForm S (Y ω) ∧
            quadForm S (Y ω) ≤ Real.exp ((σ + θ / 2) * L) ∧ MatrixChaos.frobNorm (Y ω) ≤ B}) :
    ∃ c : ℝ, 0 < c ∧ ∀ u₀ : ℝ, 0 < u₀ → ∃ γ₀ H₀ : ℝ, 0 < γ₀ ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
    ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
    ∀ N : ℕ, 2 ≤ N → H₀ ≤ ((N : ℝ) - 2) * γ * Real.log 3 → ∀ S₀ : ι → Vec d, 1 ≤ slopeSq S₀ →
    let D := Real.exp ((q * x₀ - (J₀ + v)) * (((N : ℝ) - 2) * γ * Real.log 3))
    let D' := Real.exp ((q * x₀ + q - (J₀ + v)) * (((N : ℝ) - 2) * γ * Real.log 3))
    M.P.toMeasure {ω | ¬ (ENNReal.ofReal (c * D) ≤ energyAvg S₀ q N (μ ω) ∧
      ENNReal.ofReal (c * D') ≤ gradAvg S₀ q N ω ∧ ENNReal.ofReal (c * D') ≤ incrAvg S₀ q N ω)} ≤
        ENNReal.ofReal u₀ := by
  obtain ⟨c₀, hc₀, HT⟩ := exists_good_cells ι d hd cstar hc hq hq1 hJ₀ hv hθ Ω₀ P₀ G₀ hG₀ hband
  obtain ⟨γ₁, c₁, hγ₁, hc₁, HR⟩ := exists_ratio_ge d hd cstar hc
  obtain ⟨γ₂, hγ₂, HV⟩ := Trees.exists_viscosity_sequence d hd cstar hc
  obtain ⟨γ₃, hγ₃, HS⟩ := ivlim_ae_inviscidSolution d hd cstar hc.1
  obtain ⟨γ₄, hγ₄, HB⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hc
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set c : ℝ := min (c₀ ^ q) (min ((c₀ * c₁) ^ q) (c₀ * c₁ ^ q)) with hcdef
  refine ⟨c, by positivity, fun u₀ hu₀ ↦ ?_⟩
  obtain ⟨γ₀, H₀, η₀, hγ₀, hη₀, HT⟩ := HT u₀ hu₀
  refine ⟨min (min γ₀ γ₁) (min (min γ₂ γ₃) (min γ₄ 1)), max H₀ (2 * Real.log 3), by positivity, ?_⟩
  intro γ M hM hR hγ μ hμ N hN hH S₀ hS₀ D D'
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have g0 : γ ≤ γ₀ := hγ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g1 : γ ≤ γ₁ := hγ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g2 : γ ≤ γ₂ := hγ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have g3 : γ ≤ γ₃ := hγ.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have g4 : γ ≤ γ₄ := hγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have g5 : γ ≤ 1 := hγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hn0 : (0 : ℝ) ≤ (N : ℝ) - 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [this]
  have hN4 : 4 ≤ N := by
    have h1 := (le_max_right _ _).trans hH
    have h2 : ((N : ℝ) - 2) * γ * Real.log 3 ≤ ((N : ℝ) - 2) * Real.log 3 := by
      have := mul_le_mul_of_nonneg_left g5 (mul_nonneg hn0 hl3.le)
      linarith only [this]
    have h3 : (2 : ℝ) ≤ (N : ℝ) - 2 := le_of_mul_le_mul_right (h1.trans h2) hl3
    exact_mod_cast (by linarith only [h3] : (4 : ℝ) ≤ N)
  set H : ℝ := ((N : ℝ) - 2) * γ * Real.log 3 with hHdef
  set 𝒞 := cellFin d (-(N : ℤ)) (-2) with h𝒞
  have hcard : 𝒞.card = 3 ^ (d * (N - 2)) := by
    rw [h𝒞, card_cellFin d (by omega), show (-2 - -(N : ℤ)).toNat = N - 2 by omega]
  have hcard0 : 0 < 𝒞.card := by rw [hcard]; positivity
  obtain ⟨ν, hν₁, hν₂⟩ := HV γ hγ0 g2 M hM hR μ hμ
  have hν := tendsto_nu hγ0 hc.1 hν₁
  let Mi (i : ℕ) : ABKModel d := Trees.withNu M (ν i)
  have hMi (i : ℕ) : IsShellModel (Mi i) γ cstar := hM
  have hRi (i : ℕ) : IsRotationInvariant (Mi i) := hR
  -- the events at positive viscosity
  let Good (i : ℕ) (A : Set (ℤ → ShellField d)) : Prop := M.P.toMeasure Aᶜ ≤ ENNReal.ofReal u₀ ∧
    ∀ ω ∈ A, ∃ T ⊆ 𝒞, Real.exp (-((J₀ + v) * H)) * 3 ^ (d * (N - 2)) ≤ (T.card : ℝ) ∧
      ∀ y ∈ T, c₀ * Real.exp (x₀ * H) ≤
          cellEnergy (Mi i) S₀ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω ∧
        c₀ * (c₁ * Real.exp H * Real.exp (x₀ * H)) ≤
          gradSq (Mi i) S₀ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω ∧
        ∃ a, ENNReal.ofReal (c₀ * (((3 : ℝ) ^ (2 - (N : ℤ))) ^ (2 * q) *
            (c₁ * Real.exp H * Real.exp (x₀ * H)) ^ q)) ≤
          pairMean (viscousSol (Mi i) (S₀ a) ω) (2 * q) (cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ)))
  have hgood : ∀ᶠ i in atTop, ∃ A, Good i A := by
    have h1 : ∀ᶠ i : ℕ in atTop, 1 / ((i : ℝ) + 1) ≤ min η₀ 1 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const (by positivity)
    filter_upwards [h1, eventually_ge_atTop N] with i hi hiN
    obtain ⟨A, hA, hA'⟩ := HT γ (Mi i) (hMi i) (hRi i) g0 N hN ((le_max_left _ _).trans hH)
      ((hν₁ i _ (by omega)).trans (hi.trans (min_le_left _ _)))
    have hr := HR γ (Mi i) (hMi i) (hRi i) g1 N hN4 ((hν₁ i _ (by omega)).trans (hi.trans (min_le_right _ _)))
    refine ⟨A, hA, fun ω hω ↦ ?_⟩
    obtain ⟨T, hT, hTc, h2⟩ := hA' ω hω S₀ hS₀
    refine ⟨T, hT, hTc, fun y hy ↦ ?_⟩
    obtain ⟨h3, h4, a, h5⟩ := h2 y hy
    refine ⟨h3, le_trans (by gcongr) h4, a, le_trans (ENNReal.ofReal_le_ofReal ?_) h5⟩
    gcongr
  choose! A hA using fun i (h : ∃ A, Good i A) ↦ h
  refine Trees.measure_le_of_eventually_mem (G := fun i ↦ (A i)ᶜ) (hgood.mono fun i hi ↦ (hA i hi).1) ?_
  have hBae : ∀ᵐ ω ∂M.P.toMeasure, ∀ y ∈ 𝒞, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
      cubeMatrix ν.2 0 0 (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω) (comap Subtype.val (𝓝[>] 0))
        (𝓝 (inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω)) := by
    refine (Finset.eventually_all _).2 fun y hy ↦ (HB γ hγ0 g4 M hM hR 0 (-(N : ℤ)) y ?_).1
    exact (TwoLevel.chainA_cube_subset _ (by omega)).trans ((nine_cell_subset (by omega) (mem_cellFin.1 hy)).trans
      (TwoLevel.chainA_cube_subset _ (by norm_num)))
  obtain ⟨α, -, HS⟩ := HS γ hγ0 g3
  filter_upwards [hν₂, hBae, (HS M hM hR).1] with ω hω₁ hω₂ hω₃ hbad
  by_contra hfreq
  rw [not_eventually] at hfreq
  refine hbad ?_
  have hfreq' : ∃ᶠ i in atTop, ∃ T ⊆ 𝒞, Real.exp (-((J₀ + v) * H)) * 𝒞.card ≤ (T.card : ℝ) ∧
      ∀ y ∈ T, c₀ * Real.exp (x₀ * H) ≤
          cellEnergy (Mi i) S₀ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω ∧
        c₀ * (c₁ * Real.exp H * Real.exp (x₀ * H)) ≤
          gradSq (Mi i) S₀ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω ∧
        ∃ a, ENNReal.ofReal (c₀ * (((3 : ℝ) ^ (2 - (N : ℤ))) ^ (2 * q) *
            (c₁ * Real.exp H * Real.exp (x₀ * H)) ^ q)) ≤
          pairMean (viscousSol (Mi i) (S₀ a) ω) (2 * q) (cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ))) := by
    refine (hfreq.and_eventually hgood).mono fun i hi ↦ ?_
    obtain ⟨T, hT, hTc, h⟩ := (hA i hi.2).2 ω (not_not.1 hi.1)
    exact ⟨T, hT, by rw [hcard]; push_cast; exact hTc, h⟩
  have hexp : c₁ * Real.exp H * Real.exp (x₀ * H) = c₁ * Real.exp ((1 + x₀) * H) := by
    rw [mul_assoc, ← Real.exp_add]
    ring_nf
  have hD : Real.exp (-((J₀ + v) * H)) * (c₀ * Real.exp (x₀ * H)) ^ q = c₀ ^ q * D := by
    rw [exp_mul_rpow hc₀.le]
    congr 2
    ring
  have hD' : Real.exp (-((J₀ + v) * H)) * (c₁ * Real.exp H * Real.exp (x₀ * H)) ^ q = c₁ ^ q * D' := by
    rw [hexp, exp_mul_rpow hc₁.le]
    congr 2
    ring
  have hD0 : 0 < D := Real.exp_pos _
  have hD0' : 0 < D' := Real.exp_pos _
  refine ⟨?_, ?_, ?_⟩
  · -- the energies
    have hlim : Tendsto (fun i ↦ (∑ y ∈ 𝒞, ENNReal.ofReal
        (cellEnergy (Mi i) S₀ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω ^ q)) / (𝒞.card : ℝ≥0∞)) atTop
          (𝓝 (energyAvg S₀ q N (μ ω))) := by
      refine ENNReal.Tendsto.div_const (tendsto_finsetSum _ fun y hy ↦ ENNReal.tendsto_ofReal ?_)
        (Or.inr (Nat.cast_ne_zero.2 hcard0.ne'))
      refine (hω₁ ι S₀ (-(N : ℤ)) y ?_).rpow_const (Or.inr hq.le)
      exact (TwoLevel.chainA_cube_subset _ (by omega)).trans ((nine_cell_subset (by omega) (mem_cellFin.1 hy)).trans
        (TwoLevel.chainA_cube_subset _ (by norm_num)))
    refine ge_of_tendsto_of_frequently hlim (hfreq'.mono fun i ⟨T, hT, hTc, h⟩ ↦ ?_)
    refine le_trans ?_ (average_ge hT hcard0 hTc fun y hy ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (by positivity) (h y hy).1 hq.le))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, hD]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_left _ _) hD0.le)
  · -- the gradients
    have hcont : Continuous fun B : Mat d ↦ slopeSq fun a ↦ matVecMul B (S₀ a) := by
      unfold slopeSq vecNormSq vecDot matVecMul
      fun_prop
    have hlim : Tendsto (fun i ↦ (∑ y ∈ 𝒞, ENNReal.ofReal
        (gradSq (Mi i) S₀ (cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ω ^ q)) / (𝒞.card : ℝ≥0∞)) atTop
          (𝓝 (gradAvg S₀ q N ω)) := by
      refine ENNReal.Tendsto.div_const (tendsto_finsetSum _ fun y hy ↦ ENNReal.tendsto_ofReal ?_)
        (Or.inr (Nat.cast_ne_zero.2 hcard0.ne'))
      exact (((hcont.tendsto _).comp (hω₂ y hy)).comp hν).rpow_const (Or.inr hq.le)
    refine ge_of_tendsto_of_frequently hlim (hfreq'.mono fun i ⟨T, hT, hTc, h⟩ ↦ ?_)
    refine le_trans ?_ (average_ge hT hcard0 hTc fun y hy ↦ ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (by positivity) (h y hy).2.1 hq.le))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, Real.mul_rpow hc₀.le (by positivity), mul_left_comm, hD',
      ← mul_assoc, ← Real.mul_rpow hc₀.le hc₁.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hD0'.le)
  · -- the increments
    set ℓ : ℝ := ((3 : ℝ) ^ (2 - (N : ℤ))) ^ (2 * q) with hℓ
    have hℓ0 : 0 < ℓ := by positivity
    let δ (i : ℕ) (a : ι) : ℝ≥0∞ := eLpNorm (fun x ↦ viscousSol (Mi i) (S₀ a) ω x -
      inviscidSolution 0 (S₀ a) ω x) ⊤ (volume.restrict (cube 0 0))
    have hδ (a : ι) : Tendsto (fun i ↦ δ i a) atTop (𝓝 0) := ((hω₃ 0 (S₀ a)).1.2.2).comp hν
    have hlim : Tendsto (fun i ↦ incrAvg S₀ q N ω +
        ENNReal.ofReal ℓ⁻¹ * (2 * ∑ a, δ i a ^ (2 * q))) atTop (𝓝 (incrAvg S₀ q N ω)) := by
      have h1 : Tendsto (fun i ↦ ∑ a, δ i a ^ (2 * q)) atTop (𝓝 0) := by
        have := tendsto_finsetSum Finset.univ fun a _ ↦ (hδ a).ennrpow_const (2 * q)
        simpa only [ENNReal.zero_rpow_of_pos (show 0 < 2 * q by positivity), Finset.sum_const_zero] using this
      have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ℓ⁻¹)
        (ENNReal.Tendsto.const_mul (a := 2) h1 (Or.inr ENNReal.ofNat_ne_top)) (Or.inr ENNReal.ofReal_ne_top)
      rw [mul_zero, mul_zero] at h2
      simpa only [add_zero] using h2.const_add (incrAvg S₀ q N ω)
    refine ge_of_tendsto_of_frequently hlim (hfreq'.mono fun i ⟨T, hT, hTc, h⟩ ↦ ?_)
    have h1 := average_ge hT hcard0 hTc (w := ENNReal.ofReal (c₀ * (c₁ * Real.exp H * Real.exp (x₀ * H)) ^ q))
      (f := fun y ↦ ENNReal.ofReal ℓ⁻¹ * (Finset.univ.sup fun a ↦ pairMean (inviscidSolution 0 (S₀ a) ω) (2 * q)
        (cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ)))) + ENNReal.ofReal ℓ⁻¹ * (2 * ∑ a, δ i a ^ (2 * q)))
      fun y hy ↦ by
        obtain ⟨a, ha⟩ := (h y hy).2.2
        have hsub : cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ)) ⊆ cube 0 0 :=
          (nine_cell_subset (by omega) (mem_cellFin.1 (hT hy))).trans (TwoLevel.chainA_cube_subset _ (by norm_num))
        have hmeas : AEMeasurable (fun x ↦ inviscidSolution 0 (S₀ a) ω x - viscousSol (Mi i) (S₀ a) ω x)
            (volume.restrict (cube 0 0)) := by
          have hℓc : Continuous fun x : Vec d ↦ vecDot (S₀ a) x := by unfold vecDot; fun_prop
          exact (hω₃ 0 (S₀ a)).1.1.measurable.aemeasurable.sub
            (hℓc.measurable.aemeasurable.add (Lp.aestronglyMeasurable _).aemeasurable)
        have h2 := ha.trans (pairMean_le_add_sup hsub hmeas (by positivity) hq1)
        have h3 : eLpNorm (fun x ↦ inviscidSolution 0 (S₀ a) ω x - viscousSol (Mi i) (S₀ a) ω x) ⊤
            (volume.restrict (cube 0 0)) = δ i a := eLpNorm_sub_comm _ _ _ _
        rw [h3] at h2
        rw [← mul_add]
        have h4 : ENNReal.ofReal (c₀ * (c₁ * Real.exp H * Real.exp (x₀ * H)) ^ q) =
            ENNReal.ofReal ℓ⁻¹ * ENNReal.ofReal (c₀ * (ℓ * (c₁ * Real.exp H * Real.exp (x₀ * H)) ^ q)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
        rw [h4]
        refine mul_le_mul' le_rfl (h2.trans (add_le_add ?_ (mul_le_mul' le_rfl ?_)))
        · exact Finset.le_sup (f := fun a ↦ pairMean (inviscidSolution 0 (S₀ a) ω) (2 * q)
            (cube (latticePt (-(N : ℤ)) y) (2 - (N : ℤ)))) (Finset.mem_univ a)
        · exact Finset.single_le_sum (f := fun a ↦ δ i a ^ (2 * q)) (fun _ _ ↦ zero_le) (Finset.mem_univ a)
    refine le_trans ?_ (h1.trans_eq ?_)
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm, hD', ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hD0'.le)
    · rw [Finset.sum_add_distrib, ENNReal.add_div, Finset.sum_const, nsmul_eq_mul, mul_comm (𝒞.card : ℝ≥0∞),
        ENNReal.mul_div_cancel_right (Nat.cast_ne_zero.2 hcard0.ne') (ENNReal.natCast_ne_top _)]
      rfl

end ScalarMultifractal.Thin.Rates
