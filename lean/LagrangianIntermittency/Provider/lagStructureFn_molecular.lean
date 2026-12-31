module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagStructureFnAvg
import IntermittentField.Frozen.abs_log_sigmaBar_div_sub_height_le
import LagrangianIntermittency.Frozen.lagStructureFn_moments
import LagrangianIntermittency.PathMoments.Molecular.Exponent
import LagrangianIntermittency.PathMoments.Molecular.Height
import LagrangianIntermittency.PathMoments.Molecular.Moment
import LagrangianIntermittency.PathMoments.Molecular.Quotient
import LagrangianIntermittency.PathMoments.Molecular.Time
import LagrangianIntermittency.PathMoments.Molecular.Transfer
import LagrangianIntermittency.PathMoments.Parameters.Consequences
import LagrangianIntermittency.PathMoments.Parameters.Threshold

/-! Proof of `LagrangianIntermittency.lagStructureFn_molecular`: Corollary 3.2 (`01:126–134`,
`09:153–161`). `R := C_mol`, the constants of Theorem 3.1(b), the molecular height bounds
`ljmol_height_bounds` and the exponents `ljmol_exp_lower`, `ljmol_exp_upper` (`e.A.mol`), then the
logarithms of the moment and of the times (`ljmol_log_moment`, `ljmol_log_time`) and the quotient
(`ljmol_quotient_limit`, `e.A.time`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

noncomputable section

theorem lagStructureFn_molecular (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (Cmol : ℝ)
    (hCmol : 0 ≤ Cmol) :
    ∃ csharp c C γ₁ : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 0 < γ₁ ∧
      γ₁ ≤ 1 / 32 ∧
    (∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let G : ℝ → ℝ := fun σ ↦
          (3 : ℝ) ^ (γ * growthExponent d p * (m - n) * (1 + σ * C / blockLength κ γ))
        let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
        ENNReal.ofReal (c ^ p * G (-1)) ≤ s * lagStructureFnAvg M hd hγ p m n ∧
          lagStructureFnAvg M hd hγ p m n ≤ lagMaxStructureFnAvg M hd hγ p m n ∧
          s * lagMaxStructureFnAvg M hd hγ p m n ≤ ENNReal.ofReal ((C * Real.sqrt p) ^ p * G 1) ∧
          ENNReal.ofReal (c ^ p * G (-1)) ≤ s * lagDissipationFnAvg M hd hγ p m n ∧
          s * lagDissipationFnAvg M hd hγ p m n ≤ ENNReal.ofReal ((C * p) ^ p * G 1)) ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) γ cstar) → (∀ N, IsRotationInvariant (M N)) →
    (∀ N, (M N).P = (M 0).P) → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
    (∀ N, molecularRatio (M N).nu γ cstar (n N + 2) ≤ Cmol / blockLength κ γ) →
    Tendsto (fun N ↦ m N - n N) atTop atTop →
      let ϑ : ℝ := (p - γ * growthExponent d p) / (2 - γ)
      ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        |Real.log ((3 : ℝ) ^ (-(m N : ℝ) * p) * (lagStructureFnAvg (M N) hd hγ p (m N) (n N)).toReal) /
            Real.log (diffusiveTime (M N) (n N) / diffusiveTime (M N) (m N)) - ϑ| ≤
          C * γ * growthExponent d p / blockLength κ γ + ε := by
  obtain ⟨cs₀, c₀, C₀, hcs₀, hcs₁, hc₀, hc₁, hC₀, H⟩ :=
    lagStructureFn_moments d hd cstar hcstar κ hκ
  obtain ⟨γR, hγR, hγR1, HR⟩ := H Cmol
  obtain ⟨γ₀, C₁, hγ₀, Hσ⟩ := abs_log_sigmaBar_div_sub_height_le d hd cstar hcstar
  obtain ⟨γ₁, hγ₁, hγ₁1, Hth⟩ := PathMoments.ljmpar_exists_threshold (κ := κ) (csharp := 1 / 2)
    (γthr := min γR γ₀) (Creg := 1) (cloc := 1) hκ.1 (by norm_num) (lt_min hγR hγ₀) one_pos
    one_pos C₁ 0 0 0 0 0 0 Cmol
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max C₀ (Cmol + C₀ * (1 + Cmol)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = c₀ * Real.exp (-1 / 2) := ⟨_, rfl⟩
  obtain ⟨csh, hcsh⟩ : ∃ csh : ℝ, csh = min cs₀ (1 / 2) := ⟨_, rfl⟩
  have hCC₀ : C₀ ≤ C := hCdef ▸ le_max_left _ _
  have hC' : Cmol + C₀ * (1 + Cmol) ≤ C := hCdef ▸ le_max_right _ _
  have hcsh0 : 0 < csh := hcsh ▸ lt_min hcs₀ (by norm_num)
  have hcsh1 : csh ≤ 1 / 2 := hcsh ▸ min_le_right _ _
  have hcpos : 0 < c := hc ▸ mul_pos hc₀ (Real.exp_pos _)
  have hcle : c ≤ 1 := by
    rw [hc]
    have he : Real.exp (-1 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    simpa only [one_mul] using mul_le_mul hc₁ he (Real.exp_pos _).le zero_le_one
  have part1 : ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ p : ℝ, 2 ≤ p → p ≤ csh * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        let G : ℝ → ℝ := fun σ ↦
          (3 : ℝ) ^ (γ * growthExponent d p * (m - n) * (1 + σ * C / blockLength κ γ))
        let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
        ENNReal.ofReal (c ^ p * G (-1)) ≤ s * lagStructureFnAvg M hd hγ p m n ∧
          lagStructureFnAvg M hd hγ p m n ≤ lagMaxStructureFnAvg M hd hγ p m n ∧
          s * lagMaxStructureFnAvg M hd hγ p m n ≤ ENNReal.ofReal ((C * Real.sqrt p) ^ p * G 1) ∧
          ENNReal.ofReal (c ^ p * G (-1)) ≤ s * lagDissipationFnAvg M hd hγ p m n ∧
          s * lagDissipationFnAvg M hd hγ p m n ≤ ENNReal.ofReal ((C * p) ^ p * G 1) := by
    intro γ hγ hγγ M hM hRot n m hnm hρ p hp2 hp G s
    obtain ⟨hγt, hχ, h4, -⟩ := Hth γ hγ.1 hγγ
    have hγR' : γ ≤ γR := hγt.trans (min_le_left _ _)
    have hh1 : (1 : ℝ) ≤ blockLength κ γ := by linarith
    have hp' : p ≤ cs₀ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
      hp.trans (mul_le_mul_of_nonneg_right (hcsh ▸ min_le_left _ _)
        (Real.rpow_nonneg (mul_nonneg hγ.1.le (by linarith)) _))
    have hρ' : molecularRatio M.nu γ cstar (n + 2) ≤ Cmol := hρ.trans (div_le_self hCmol hh1)
    obtain ⟨T1, T2, T3, T4, T5⟩ := HR γ hγ hγR' M hM hRot n m hnm hρ' p hp2 hp'
    obtain ⟨-, -, -, hHt, hHl, -⟩ := PathMoments.ljmol_height_bounds hcstar
      ⟨hγ.1, by linarith [hγ.2]⟩ M.nu_pos.le hnm hh1 hCmol hρ
    have hA0 : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
    have hAs : 2 * γ * growthExponent d p * Real.log 3 ≤ 1 := by
      obtain ⟨hq, hq2, -⟩ := PathMoments.ljmpar_order_consequences hcsh0.le hcsh1 hγ.1 hh1
        (by linarith) hp
      have hA := PathMoments.ljmpar_growthExponent_le d hp2
      have hl3 : Real.log 3 ≤ 2 :=
        (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)).trans (by norm_num)
      have hl30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hγp : γ * p ^ 2 ≤ 1 / 4 :=
        (le_mul_of_one_le_right (mul_nonneg hγ.1.le (sq_nonneg p)) hh1).trans (hq.trans hq2)
      have hγA : γ * growthExponent d p ≤ 1 / 4 :=
        (mul_le_mul_of_nonneg_left (hA.trans (div_le_self (sq_nonneg p) (by norm_num))) hγ.1.le).trans hγp
      calc
        2 * γ * growthExponent d p * Real.log 3 = (γ * growthExponent d p) * (2 * Real.log 3) := by ring
        _ ≤ (1 / 4) * 4 := mul_le_mul hγA (by linarith only [hl3]) (mul_nonneg (by norm_num) hl30) (by norm_num)
        _ = 1 := by norm_num
    have lower := PathMoments.ljmol_exp_lower hA0 hγ.1.le (by linarith) hCmol (by linarith) hC'
      hnm hc₀.le hp2 hAs hHt hHl
    have upper := PathMoments.ljmol_exp_upper (h := (blockLength κ γ : ℝ)) hA0 hγ.1.le (by linarith) hCmol (by linarith) hC'
      hnm hHt
    refine ⟨(ENNReal.ofReal_le_ofReal ?_).trans T1, T2, T3.trans (ENNReal.ofReal_le_ofReal ?_),
      (ENNReal.ofReal_le_ofReal ?_).trans T4, T5.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    · rw [hc]; exact lower
    · exact mul_le_mul (Real.rpow_le_rpow (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right hCC₀ (Real.sqrt_nonneg _)) (by linarith))
        upper (Real.exp_pos _).le (Real.rpow_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) _)
    · rw [hc]; exact lower
    · exact mul_le_mul (Real.rpow_le_rpow (mul_nonneg (by linarith) (by linarith))
        (mul_le_mul_of_nonneg_right hCC₀ (by linarith)) (by linarith))
        upper (Real.exp_pos _).le (Real.rpow_nonneg (mul_nonneg (by linarith) (by linarith)) _)
  refine ⟨csh, c, C, γ₁, hcsh0, by linarith, hcpos, hcle, by linarith, hγ₁, hγ₁1, part1, ?_⟩
  intro γ hγ hγγ p hp2 hp M hM hRot _ m n hmn hρ hlim ϑ ε hε
  obtain ⟨hγt, hχ, h4, -⟩ := Hth γ hγ.1 hγγ
  have hh1 : (1 : ℝ) ≤ blockLength κ γ := by linarith
  have hA0 : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  have hC0 : 0 < C := by linarith
  have hlogm : 0 ≤ Real.log (1 + Cmol) := Real.log_nonneg (by linarith)
  have hl30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hL : ∀ N, |Real.log ((3 : ℝ) ^ (-(m N : ℝ) * p) *
        (lagStructureFnAvg (M N) hd hγ p (m N) (n N)).toReal) +
        (p - γ * growthExponent d p) * (((m N : ℝ) - n N) * Real.log 3)| ≤
      C * γ * growthExponent d p / blockLength κ γ * (((m N : ℝ) - n N) * Real.log 3) +
        p * (|Real.log c| + |Real.log (C * Real.sqrt p)|) := by
    intro N
    obtain ⟨a1, a2, a3, -, -⟩ := part1 γ hγ hγγ (M N) (hM N) (hRot N) (n N) (m N) (hmn N) (hρ N)
      p hp2 hp
    obtain ⟨b1, b2⟩ := PathMoments.ljmol_toReal_bounds
      (lo := c ^ p * (3 : ℝ) ^ (γ * growthExponent d p * ((m N : ℝ) - n N) *
        (1 + -1 * C / blockLength κ γ)))
      (hi := (C * Real.sqrt p) ^ p * (3 : ℝ) ^ (γ * growthExponent d p * ((m N : ℝ) - n N) *
        (1 + 1 * C / blockLength κ γ)))
      (Real.rpow_nonneg (by norm_num) _)
      (mul_nonneg (Real.rpow_nonneg (mul_nonneg hC0.le (Real.sqrt_nonneg _)) _)
        (Real.rpow_nonneg (by norm_num) _)) a2 a1 a3
    exact PathMoments.ljmol_log_moment hcpos hC0 (by linarith) b1 b2
  have hD : ∀ N, |Real.log (diffusiveTime (M N) (n N) / diffusiveTime (M N) (m N)) +
        (2 - γ) * (((m N : ℝ) - n N) * Real.log 3)| ≤
      1 + 2 * γ * Real.log 3 + 1 / 2 * Real.log (1 + Cmol) := by
    intro N
    obtain ⟨-, -, -, hHt, -, hHl⟩ := PathMoments.ljmol_height_bounds hcstar
      ⟨hγ.1, by linarith [hγ.2]⟩ (M N).nu_pos.le (hmn N) hh1 hCmol (hρ N)
    have := PathMoments.ljmol_log_time (M N) (Cm := Cmol)
      ((Hσ γ hγ.1 (hγt.trans (min_le_right _ _)) (M N) (hM N) (hRot N) (n N) (m N) (hmn N)).trans
        hχ) hHt hHl hγ.1.le
    rwa [mul_assoc] at this
  have hΔ : Tendsto (fun N ↦ ((m N : ℝ) - n N)) atTop atTop := by
    refine ((tendsto_intCast_atTop_atTop (R := ℝ)).comp hlim).congr fun N ↦ ?_
    simp
  exact PathMoments.ljmol_quotient_limit (L := fun N ↦ Real.log ((3 : ℝ) ^ (-(m N : ℝ) * p) *
      (lagStructureFnAvg (M N) hd hγ p (m N) (n N)).toReal))
    (D := fun N ↦ Real.log (diffusiveTime (M N) (n N) / diffusiveTime (M N) (m N)))
    (Δ := fun N ↦ ((m N : ℝ) - n N)) (a := p - γ * growthExponent d p)
    (Real.log_pos (by norm_num)) (by linarith [hγ.2])
    (div_nonneg (mul_nonneg (mul_nonneg hC0.le hγ.1.le) hA0) (by linarith))
    (mul_nonneg (by linarith) (by positivity))
    (by have := mul_nonneg hγ.1.le hl30; linarith) hΔ hL hD hε

end

end LagrangianIntermittency.Provider
