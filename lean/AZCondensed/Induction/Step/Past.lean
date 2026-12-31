module

public import AZCondensed.Induction.Step.Startup
public import AZCondensed.Frozen.Defs.harmonicCubeGrad
public import AZCondensed.Frozen.Defs.maximalHistory
import AZCondensed.Growth.Basic.HalfDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Logarithmic bounds on the already completed rungs -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Induction

noncomputable section

variable (d : ℕ) (J : ℕ) (cstar : ℝ)

variable (startup : ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g : ℕ, (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
      molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
      let S := observationMoment M n e' obs p (n + 2 + g) 0
      0 < S ∧ S < ⊤ ∧
        |Real.log S.toReal - Real.log 3 * growthExponent d p * γ * (g : ℝ)| ≤
          C * p * Real.sqrt γ)

variable (mean_scalar : ∀ (d : ℕ) (_hd : 2 ≤ d) (J : ℕ) (_hJ : 64 ≤ J)
    (cstar : ℝ) (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∃ b : ℤ → ℝ, ∀ j : ℤ,
      |b j| ≤ C * Real.sqrt γ ∧
      ∀ ξ : Vec d,
        Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ)) M.P.toMeasure ∧
        (∫ ω, volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) =
          (1 + b j) • ξ)

include startup mean_scalar in
/-- Equation (9.4). The consecutive startup logarithms have a signed scalar-corrected error of order
p√γ. -/
theorem startup_ladder_step_of_inputs (hd : 2 ≤ d) (hJ : 64 ≤ J)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∃ b : ℤ → ℝ, (∀ j : ℤ, |b j| ≤ C * Real.sqrt γ ∧
      ∀ ξ : Vec d,
        Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ)) M.P.toMeasure ∧
        (∫ ω, volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) = (1 + b j) • ξ) ∧
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ j : ℕ, 1 ≤ j → j < 3 * J →
      let g := ladderScale g₀ (blockLength γ)
      let x := fun i ↦ observationMoment M n e' obs p (g i) 0
      |Real.log ((x j).toReal / (x (j - 1)).toReal) -
        Real.log 3 * growthExponent d p * γ * blockLength γ -
        p * (b (g j) - b (g (j - 1)))| ≤ C * p * Real.sqrt γ := by
  obtain ⟨B₀, hB₀, hs⟩ := startup_ladder_of_inputs d J cstar startup
  obtain ⟨B₁, _hB₁, Cb, δb, hCb, hδb, _hδbB, hb⟩ :=
    mean_scalar d hd J hJ cstar hcstar
  let B := max B₀ B₁
  have hB₀pos : 0 < B₀ := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hB₀)
  have hBpos : 0 < B := hB₀pos.trans_le (le_max_left _ _)
  have hB0 : B⁻¹ ≤ B₀⁻¹ := inv_anti₀ hB₀pos (le_max_left _ _)
  refine ⟨B, hB₀.trans (le_max_left _ _), fun lam hlam ↦ ?_⟩
  obtain ⟨Cs, δs, hCs, hδs, _hδsB, hs⟩ := hs lam hlam
  let C := 2 * Cs + 2 * Cb
  have hC : 1 ≤ C := by dsimp [C]; linarith
  let δ := min (min δs δb) B⁻¹
  refine ⟨C, δ, hC, lt_min (lt_min hδs hδb) (inv_pos.mpr hBpos),
    min_le_right _ _, ?_⟩
  intro γ hγ hγδ M hM hR
  have hγs : γ ≤ δs := hγδ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hγb : γ ≤ δb := hγδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨b, hb⟩ := hb γ hγ hγb M hM hR
  have hCbC : Cb ≤ C := by dsimp [C]; linarith
  refine ⟨b, fun j ↦ ⟨(hb j).1.trans (mul_le_mul_of_nonneg_right hCbC (Real.sqrt_nonneg _)),
    (hb j).2⟩, ?_⟩
  intro p hp hr n hρ e' he' obs g₀ hg₀ hg₁ j hj hjmax g x
  have hs' := hs γ hγ hγs p hp (hr.trans hB0) M hM hR n hρ e' he' obs g₀ hg₀ hg₁
  obtain ⟨hxj, hxjf, hjb⟩ := hs' j hjmax
  obtain ⟨hxi, hxif, hib⟩ := hs' (j - 1) (by omega)
  have hxjp := ENNReal.toReal_pos_iff.mpr ⟨hxj, hxjf⟩
  have hxip := ENNReal.toReal_pos_iff.mpr ⟨hxi, hxif⟩
  change 0 < (x j).toReal at hxjp
  change 0 < (x (j - 1)).toReal at hxip
  rw [Real.log_div hxjp.ne' hxip.ne']
  have hgj : (j : ℤ) - (↑(j - 1) : ℤ) = 1 := by omega
  have hgZ : g j - g (j - 1) = blockLength γ := by
    dsimp only [g, ladderScale]
    rw [add_sub_add_left_eq_sub, ← sub_mul, hgj, one_mul]
  have hg : (g j : ℝ) - (g (j - 1) : ℝ) = blockLength γ := by exact_mod_cast hgZ
  change |Real.log (x j).toReal -
    Real.log 3 * growthExponent d p * γ * ((g j : ℝ) - n - 2)| ≤ _ at hjb
  change |Real.log (x (j - 1)).toReal -
    Real.log 3 * growthExponent d p * γ * ((g (j - 1) : ℝ) - n - 2)| ≤ _ at hib
  have hbd := (abs_sub (b (g j)) (b (g (j - 1)))).trans
    (add_le_add (hb _).1 (hb _).1)
  have hbd' := mul_le_mul_of_nonneg_left hbd (show 0 ≤ p by linarith)
  rw [← abs_of_nonneg (show 0 ≤ p by linarith), ← abs_mul, abs_of_nonneg (show 0 ≤ p by linarith)] at hbd'
  have heq : Real.log 3 * growthExponent d p * γ * (g j - (n : ℝ) - 2) -
      Real.log 3 * growthExponent d p * γ * (g (j - 1) - (n : ℝ) - 2) =
      Real.log 3 * growthExponent d p * γ * blockLength γ := by
    rw [← mul_sub]
    congr 1
    linarith only [hg]
  apply abs_le.mpr
  dsimp only [C]
  have h1 := abs_le.mp hjb
  have h2 := abs_le.mp hib
  have h3 := abs_le.mp hbd'
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, heq]

/-- Every prescribed block length is attained uniformly for sufficiently small positive γ. -/
theorem induction_blockLength_large (H : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ δ → H ≤ blockLength γ := by
  let δ := Real.exp (-(4 / 3) * H * Real.log 3)
  refine ⟨δ, Real.exp_pos _, ?_⟩
  intro γ hγ hγδ
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog := (Real.log_le_iff_le_exp hγ).mpr hγδ
  have hle : H ≤ (3 / 4 : ℝ) * (-Real.logb 3 γ) := by
    rw [Real.logb, ← neg_div, ← mul_div_assoc, le_div_iff₀ hlog3]
    linarith only [hlog]
  exact hle.trans ((mul_le_mul_of_nonneg_left (neg_le_abs _) (by norm_num)).trans
    (Int.le_ceil _))

private theorem past_drift (v : ℕ → ℝ) (D E : ℝ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (r k : ℕ)
    (hs : ∀ j, 1 ≤ j → j < r → j < k → |v j - v (j - 1) - D| ≤ E)
    (ht : ∀ j, r ≤ j → j < k → D / 2 ≤ v j - v (j - 1) ∧
      v j - v (j - 1) ≤ 3 * D / 2) :
    ∀ i ℓ : ℕ, i ≤ ℓ → ℓ < k →
      ((ℓ : ℝ) - i) * D / 2 - r * E ≤ v ℓ - v i ∧
      v ℓ - v i ≤ 3 * ((ℓ : ℝ) - i) * D / 2 + r * E := by
  have aux : ∀ ℓ : ℕ, ℓ < k → ∀ i : ℕ, i ≤ ℓ →
      ((ℓ : ℝ) - i) * D / 2 - (min ℓ r : ℕ) * E ≤ v ℓ - v i ∧
      v ℓ - v i ≤ 3 * ((ℓ : ℝ) - i) * D / 2 + (min ℓ r : ℕ) * E := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro hℓ i hi
      have : i = 0 := by omega
      subst i
      simp
    | succ ℓ ih =>
      intro hℓ i hi
      by_cases he : i = ℓ + 1
      · subst i
        simp only [Nat.cast_succ, sub_self, zero_mul, zero_div, zero_sub]
        constructor <;> linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) (min (ℓ + 1) r)) hE]
      · have hi' : i ≤ ℓ := by omega
        obtain ⟨hlo, hhi⟩ := ih (by omega) i hi'
        by_cases hj : ℓ + 1 < r
        · have hs' := abs_le.mp (hs (ℓ + 1) (by omega) hj hℓ)
          simp only [Nat.add_sub_cancel] at hs'
          rw [min_eq_left (by omega : ℓ ≤ r)] at hlo hhi
          rw [min_eq_left (by omega : ℓ + 1 ≤ r)]
          push_cast
          constructor <;> linarith only [hlo, hhi, hs'.1, hs'.2, hD]
        · obtain ⟨htlo, hthi⟩ := ht (ℓ + 1) (by omega) hℓ
          simp only [Nat.add_sub_cancel] at htlo hthi
          have hm : ((min ℓ r : ℕ) : ℝ) ≤ ((min (ℓ + 1) r : ℕ) : ℝ) := by
            exact_mod_cast (min_le_min (Nat.le_succ ℓ) le_rfl)
          have hmul := mul_le_mul_of_nonneg_right hm hE
          simp only [Nat.cast_succ]
          constructor <;> linarith only [hlo, hhi, htlo, hthi, hmul]
  intro i ℓ hi hℓ
  obtain ⟨hlo, hhi⟩ := aux ℓ hℓ i hi
  have hm := mul_le_mul_of_nonneg_right (show ((min ℓ r : ℕ) : ℝ) ≤ r by exact_mod_cast min_le_right ℓ r) hE
  constructor <;> linarith only [hlo, hhi, hm]

include startup mean_scalar in
/-- Equation (9.5). The past rung growth obeys two-sided drift bounds, with an error coefficient
independent of the coefficient K in the signed induction hypothesis. -/
theorem growth_past_of_inputs (hd : 2 ≤ d) (hJ : 64 ≤ J)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ K : ℝ, 0 ≤ K →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∃ b : ℤ → ℝ, (∀ j : ℤ, |b j| ≤ C * Real.sqrt γ ∧
      ∀ ξ : Vec d,
        Integrable (fun ω ↦ volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ)) M.P.toMeasure ∧
        (∫ ω, volumeAverageVec (cube 0 (j - 2))
          (harmonicCubeGrad M 0 j ω ξ) ∂M.P.toMeasure) = (1 + b j) • ξ) ∧
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ obs : Observation d n,
    ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
      let g := ladderScale g₀ (blockLength γ)
      let x := fun i ↦ observationMoment M n e' obs p (g i) 0
      let D := Real.log 3 * growthExponent d p * γ * blockLength γ
      (∀ i < k, 0 < x i ∧ x i < ⊤) →
      (∀ j, 3 * J ≤ j → j < k →
        |Real.log ((x j).toReal / (x (j - 1)).toReal) - D -
          p * (b (g j) - b (g (j - 1)))| ≤ K * p ^ 2 * γ) →
      ∀ i ℓ : ℕ, i ≤ ℓ → ℓ < k →
        ((ℓ : ℝ) - i) * D / 2 - C * p * Real.sqrt γ ≤
          Real.log ((x ℓ).toReal / (x i).toReal) ∧
        Real.log ((x ℓ).toReal / (x i).toReal) ≤
          3 * ((ℓ : ℝ) - i) * D / 2 + C * p * Real.sqrt γ := by
  obtain ⟨B, hB, hs⟩ := startup_ladder_step_of_inputs d J cstar startup mean_scalar hd hJ hcstar
  refine ⟨B, hB, fun lam hlam ↦ ?_⟩
  obtain ⟨C, δ, hC, hδ, hδB, hs⟩ := hs lam hlam
  let Cp := (3 * (J : ℝ) + 2) * C
  have hCCp : C ≤ Cp := by dsimp [Cp]; nlinarith only [hC, mul_nonneg (Nat.cast_nonneg (α := ℝ) J) (show 0 ≤ C by linarith)]
  refine ⟨Cp, hC.trans hCCp, fun K hK ↦ ?_⟩
  obtain ⟨H, hhalf⟩ := Growth.half_drift_of_growth_cmp d K hK
  obtain ⟨ε, hε, hlarge⟩ := induction_blockLength_large H
  refine ⟨min δ ε, lt_min hδ hε, (min_le_left _ _).trans hδB, ?_⟩
  intro γ hγ hγδ M hM hR
  obtain ⟨b, hb, hs⟩ := hs γ hγ (hγδ.trans (min_le_left _ _)) M hM hR
  refine ⟨b, fun j ↦ ⟨(hb j).1.trans (mul_le_mul_of_nonneg_right hCCp (Real.sqrt_nonneg _)),
    (hb j).2⟩, ?_⟩
  intro p hp hr n hρ e' he' obs g₀ hg₀ hg₁ k hk g x D hx hc
  have hH : H ≤ blockLength γ := by exact_mod_cast hlarge γ hγ (hγδ.trans (min_le_right _ _))
  have hhalf' := (hhalf γ p hγ hp hH g₀ x b J k hk hx
    (fun j hj hjk ↦ hc j hj (by omega))).2
  let v : ℕ → ℝ := fun i ↦ Real.log (x i).toReal - p * b (g i)
  have hlog (i j : ℕ) (hi : i < k) (hj : j < k) :
      Real.log ((x j).toReal / (x i).toReal) =
      Real.log (x j).toReal - Real.log (x i).toReal :=
    Real.log_div (ENNReal.toReal_pos_iff.mpr (hx j hj)).ne'
      (ENNReal.toReal_pos_iff.mpr (hx i hi)).ne'
  have hD : 0 ≤ D := by
    have hh : 0 ≤ (blockLength γ : ℝ) := Int.cast_nonneg (Int.ceil_nonneg (by positivity))
    have hlog3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
    have hp' : 0 ≤ p := by linarith
    dsimp only [D]
    unfold growthExponent
    positivity
  have hup : 0 ≤ C * p * Real.sqrt γ := by positivity
  have hs' (j : ℕ) (hj : 1 ≤ j) (hjr : j < 3 * J) (hjk : j < k) :
      |v j - v (j - 1) - D| ≤ C * p * Real.sqrt γ := by
    have h := hs p hp hr n hρ e' he' obs g₀ hg₀ hg₁ j hj hjr
    change |Real.log ((x j).toReal / (x (j - 1)).toReal) - D -
      p * (b (g j) - b (g (j - 1)))| ≤ _ at h
    rw [hlog (j - 1) j (by omega) hjk] at h
    convert h using 1
    dsimp only [v]
    ring
  have ht' (j : ℕ) (hj : 3 * J ≤ j) (hjk : j < k) :
      D / 2 ≤ v j - v (j - 1) ∧ v j - v (j - 1) ≤ 3 * D / 2 := by
    obtain ⟨hlo, hhi⟩ := hhalf' j hj (by omega)
    change D / 2 ≤ Real.log ((x j).toReal / (x (j - 1)).toReal) -
      p * (b (g j) - b (g (j - 1))) at hlo
    change Real.log ((x j).toReal / (x (j - 1)).toReal) -
      p * (b (g j) - b (g (j - 1))) ≤ 3 * D / 2 at hhi
    rw [hlog (j - 1) j (by omega) hjk] at hlo hhi
    dsimp only [v]
    constructor <;> linarith only [hlo, hhi]
  intro i ℓ hi hℓ
  obtain ⟨hlo, hhi⟩ := past_drift v D (C * p * Real.sqrt γ) hD hup
    (3 * J) k hs' ht' i ℓ hi hℓ
  have hbd := (abs_sub (b (g ℓ)) (b (g i))).trans
    (add_le_add (hb _).1 (hb _).1)
  have hbd' := mul_le_mul_of_nonneg_left hbd (show 0 ≤ p by linarith)
  rw [← abs_of_nonneg (show 0 ≤ p by linarith), ← abs_mul, abs_of_nonneg (show 0 ≤ p by linarith)] at hbd'
  rw [hlog i ℓ (by omega) hℓ]
  dsimp only [v] at hlo hhi
  push_cast at hlo hhi
  dsimp only [Cp]
  constructor <;> linarith only [hlo, hhi, (abs_le.mp hbd').1, (abs_le.mp hbd').2]

end

end AZCondensed.Induction
