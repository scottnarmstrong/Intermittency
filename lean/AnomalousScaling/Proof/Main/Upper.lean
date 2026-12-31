module

public import AnomalousScaling.Model.Block.Means
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.EReal.Inv
import AnomalousScaling.Prelim.Measurability.Structure
import AnomalousScaling.Proof.Main.AlmostSure
import AnomalousScaling.Proof.Main.Growth
import AnomalousScaling.Proof.Main.Normalization
import AnomalousScaling.Proof.Main.Observations
import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.Tactic.Linarith

/-! # Corollary 1.4 from the inputs to Theorem 1.3 -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Proof

/-- The annealed growth bound and the simultaneous almost-sure bounds of Corollary 1.4. -/
theorem as_upper_of_inputs
    (h_first_scales : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1),
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ g : ℕ, (g : ℤ) ≤ J₀ * blockLength κ γ →
      0 < structureFunction M n e e' p (n + 2 + g) ∧ structureFunction M n e e' p (n + 2 + g) < ⊤ ∧
      |Real.log ((structureFunction M n e e' p (n + 2 + g)).toReal /
          (structureFunction M n e e' p (n + 2)).toReal) -
        growthExponent d p * tau M.nu γ cstar (n + 2) g| ≤ C * p * Real.sqrt γ)
    (h_coarse_slope_mean : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1),
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ 1 / 256 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      (∀ i, Integrable (coarseSlope M hs i) M.P.toMeasure) ∧
      (Nat.card (pairIndex d n L' L m) : ℝ)⁻¹ •
          ∑ᶠ i : pairIndex d n L' L m, ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure =
        meanSlope M hs • (1 : Mat d) ∧
      |meanSlope M hs| ≤ ⨆ i : pairIndex d n L' L m,
        Book.Ch02.matrixOperatorNorm (∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure) ∧
      (⨆ i : pairIndex d n L' L m,
        Book.Ch02.matrixOperatorNorm (∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure)) ≤
        C * γ * blockLength κ γ ^ 4 ∧
      |(1 + betaAt M L') * meanSlope M hs - betaAt M m + betaAt M L| ≤ C * γ)
    (h_recurrence : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (_hκ : 2 / 3 < κ ∧ κ < 1),
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      structureFunction M n e e' p m < ⊤ ∧
      |(structureFunction M n e e' p m).toReal -
          Real.exp (growthExponent d p * tau M.nu γ cstar L (blockLength κ γ).toNat) *
            (structureFunction M n e e' p L).toReal -
          p * meanSlope M hs * (structureFunction M n e e' p L').toReal| ≤
        C * p ^ 2 * γ * (structureFunction M n e e' p L).toReal)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    (∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → e' ≠ 0 →
      ∀ m : ℤ, n + 2 ≤ m →
        0 < structureFunction M n e e' p m ∧ structureFunction M n e e' p m < ⊤ ∧
        |Real.log ((structureFunction M n e e' p m).toReal /
            (structureFunction M n e e' p (n + 2)).toReal) -
          Real.log 3 * growthExponent d p * γ * (m - (n + 2))| ≤
          C * p * Real.sqrt γ + C / blockLength κ γ * growthExponent d p * γ * (m - (n + 2))) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → e' ≠ 0 →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
          limsup (fun m : ℤ ↦ ENNReal.log (sampleStructure M n e e' p m ω) /
              (Real.log 3 * (m - n) : ℝ)) atTop ≤
            ((γ * growthExponent d p * (1 + C / (blockLength κ γ * Real.log 3)) : ℝ) : EReal)) ∧
      ∀ R₀ : Matrix.orthogonalGroup (Fin d) ℝ,
        ∀ᵐ ω ∂M.P.toMeasure, ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
          ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
            limsup (fun m : ℤ ↦ ENNReal.log (ENNReal.ofReal (rotStructure M n e e' p m R₀ ω)) /
                (Real.log 3 * (m - n) : ℝ)) atTop ≤
              ((γ * growthExponent d p * (1 + C / (blockLength κ γ * Real.log 3)) : ℝ) :
                EReal) := by
  obtain ⟨c, hc, hc₁, hC⟩ :=
    fixed_p_growth_of_inputs h_first_scales h_coarse_slope_mean h_recurrence d hd cstar hcstar κ hκ
  refine ⟨c, hc, hc₁, fun Cmol hCmol ↦ ?_⟩
  obtain ⟨C, γ₀, hC₁, hγ₀, hγ₀max, hgrowth⟩ := hC Cmol hCmol
  refine ⟨C, γ₀, hC₁, hγ₀, hγ₀max, hgrowth, ?_⟩
  intro γ hγ hγle M hM hR e e' he he'
  let h : ℝ := blockLength κ γ
  let L := Real.log 3
  let P := c * (γ * h) ^ (-(1 / 2 : ℝ))
  let a (p : ℝ) := γ * growthExponent d p * (1 + C / (h * L))
  let admissible (n : ℤ) := molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hγmax := hγle.trans hγ₀max
  have hh : 0 < h := by
    have hκ₀ : 0 < κ := by linarith only [hκ.1]
    have hn : Real.logb 3 γ < 0 :=
      Real.logb_neg (by norm_num) hγ (hγmax.trans_lt (by norm_num))
    have hZ : (0 : ℤ) < blockLength κ γ := Int.ceil_pos.mpr (mul_pos hκ₀ (abs_pos.mpr hn.ne))
    exact Int.cast_pos.mpr hZ
  have ha : Continuous a := by
    dsimp [a, growthExponent]
    fun_prop
  have ha₀ (p : ℝ) (hp : 2 ≤ p) : 0 ≤ a p := by
    have hp₀ : 0 ≤ p := by linarith only [hp]
    have hC₀ : 0 ≤ C := zero_le_one.trans hC₁
    dsimp [a, growthExponent]
    positivity
  let v := (Book.Ch02.vecNorm e')⁻¹ • e'
  have hv : Book.Ch02.vecNorm v = 1 := by
    rw [Algsuperdiff.Section5.Support.vecNorm_smul, abs_of_pos (inv_pos.mpr (main_vecNorm_pos he')),
      inv_mul_cancel₀ (main_vecNorm_pos he').ne']
  have hv₀ : v ≠ 0 := by
    intro hz
    rw [hz] at hv
    simp [Book.Ch02.vecNorm] at hv
  have hur (n : ℤ) (p : ℝ) (hn : admissible n) (hp : 2 ≤ p) (hpP : p ≤ P) :=
    hgrowth γ hγ hγle p hp hpP M hM hR n hn e v he hv₀
  have hB (n : ℤ) (p : ℝ) (hn : admissible n) (hp : 2 ≤ p) (hpP : p ≤ P) :
      0 < normalization v p :=
    main_normalization_pos_of_structureFunction_pos M n (n + 2) e v p (hur n p hn hp hpP _ le_rfl).1
  have hExp (n : ℤ) (p : ℝ) (hn : admissible n) (hp : 2 ≤ p) (hpP : p ≤ P) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℤ, n + 2 ≤ m → structureFunction M n e v p m ≤
        ENNReal.ofReal (K * Real.exp (L * a p * ((m : ℝ) - ((n : ℝ) + 2)))) := by
    let S (l : ℤ) := structureFunction M n e v p l
    obtain ⟨hpos₀, hfin₀, _⟩ := hur n p hn hp hpP (n + 2) le_rfl
    have hs₀ : 0 < (S (n + 2)).toReal := ENNReal.toReal_pos_iff.mpr ⟨hpos₀, hfin₀⟩
    refine ⟨(S (n + 2)).toReal * Real.exp (C * p * Real.sqrt γ), by positivity, ?_⟩
    intro m hm
    obtain ⟨hpos, hfin, herr⟩ := hur n p hn hp hpP m hm
    have hs : 0 < (S m).toReal := ENNReal.toReal_pos_iff.mpr ⟨hpos, hfin⟩
    rw [← ENNReal.ofReal_toReal hfin.ne]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc, ← Real.exp_add, ← div_le_iff₀' hs₀,
      ← Real.log_le_iff_le_exp (div_pos hs hs₀)]
    have hrate : L * a p = L * growthExponent d p * γ + C / h * growthExponent d p * γ := by
      dsimp only [a]
      field_simp [hL.ne', hh.ne']
    rw [hrate]
    have H := (abs_le.mp herr).2
    linarith only [H]
  have hrotMeas (n : ℤ) (p : ℝ) (m : ℤ) (hm : n + 2 ≤ m) (hp : 2 ≤ p)
      (R : Matrix.orthogonalGroup (Fin d) ℝ) :
      Measurable (fun ω ↦ ENNReal.ofReal (rotStructure M n e v p m R ω)) :=
    ((measurable_rotStructure M n m e v (by omega) hp).comp
      (measurable_id.prodMk measurable_const)).ennreal_ofReal
  have hsample :=
    main_ae_limsup_moments (μ := M.P.toMeasure) (fun n p m ↦ sampleStructure M n e v p m)
      admissible P L hL a ha ha₀
      (fun n p m _ hp _ hm ↦ measurable_sampleStructure M n m e v (by omega) hp)
      (fun n p hn hp hpP ↦ by
        obtain ⟨K, hK, H⟩ := hExp n p hn hp hpP
        exact ⟨K, hK, fun m hm ↦ (main_lintegral_sampleStructure M n m e v p).le.trans (H m hm)⟩)
      (fun n p q hn hp hpq hqP ω ↦ by
        obtain ⟨K, hK, H⟩ := main_sampleStructure_order_bound M n e v hp hpq
          (hB n q hn (hp.trans hpq) hqP)
        exact ⟨K, hK, fun m hm ↦ H m hm ω⟩)
  have hfixed (R : Matrix.orthogonalGroup (Fin d) ℝ) :=
    main_ae_limsup_moments (μ := M.P.toMeasure)
      (fun n p m ω ↦ ENNReal.ofReal (rotStructure M n e v p m R ω))
      admissible P L hL a ha ha₀
      (fun n p m _ hp _ hm ↦ hrotMeas n p m hm hp R)
      (fun n p hn hp hpP ↦ by
        obtain ⟨K, hK, H⟩ := hExp n p hn hp hpP
        have hN := inv_nonneg.mpr (hB n p hn hp hpP).le
        refine ⟨(normalization v p)⁻¹ * K, mul_nonneg hN hK, fun m hm ↦ ?_⟩
        rw [mul_assoc, ENNReal.ofReal_mul hN]
        exact (main_lintegral_rotStructure_le M hd hcstar ⟨hγ, hγmax⟩ hM hR hm e v he hv hp R).trans
          (by gcongr; exact H m hm))
      (fun n p q hn hp hpq hqP ω ↦ by
        obtain ⟨K, hK, H⟩ := main_rotStructure_order_bound M n e v hp hpq
          (hB n q hn (hp.trans hpq) hqP)
        exact ⟨K, hK, fun m hm ↦ H m hm R ω⟩)
  have hscale (n m : ℤ) (hm : n + 2 ≤ m) (p : ℝ) :
      ∀ (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d),
        rotStructure M n e v p m R ω = rotStructure M n e e' p m R ω :=
    main_rotStructure_smul M hm e e' p (inv_ne_zero (main_vecNorm_pos he').ne')
  constructor
  · filter_upwards [hsample] with ω hω p hp hpP n hn
    have heq : ∀ᶠ m : ℤ in atTop, sampleStructure M n e e' p m ω = sampleStructure M n e v p m ω := by
      filter_upwards [eventually_ge_atTop (n + 2)] with m hm
      exact lintegral_congr (fun R ↦ congrArg ENNReal.ofReal (hscale n m hm p R ω).symm)
    rw [Filter.limsup_congr (heq.mono fun m H ↦ by rw [H])]
    exact hω p hp hpP n hn
  · intro R
    filter_upwards [hfixed R] with ω hω p hp hpP n hn
    have heq : ∀ᶠ m : ℤ in atTop, rotStructure M n e e' p m R ω = rotStructure M n e v p m R ω := by
      filter_upwards [eventually_ge_atTop (n + 2)] with m hm
      exact (hscale n m hm p R ω).symm
    rw [Filter.limsup_congr (heq.mono fun m H ↦ by rw [H])]
    exact hω p hp hpP n hn

end AnomalousScaling.Proof
