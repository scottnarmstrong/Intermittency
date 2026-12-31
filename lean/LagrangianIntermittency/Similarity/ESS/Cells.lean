module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.structureFn
public import LagrangianIntermittency.Frozen.Defs.heightError
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Proof.Recurrence.Parameters
import IntermittentField.Frozen.log_structureFn_sub_height_le
import IntermittentField.Frozen.structureFn_eq_structureFunction
import LagrangianIntermittency.Similarity.ESS.Combine

/-! # Extended self-similarity of the cell gradients (`sections/04:5-9`, `01-statements.tex:184-192`)

The proof of Corollary 3.7 from *The intermittent field*'s recall `(e.E.recall)`
(`log_structureFn_sub_height_le`) and AZ's Proposition 3.8(c) (`inner_smallest_scale`) with
`C = 8 C₀ + C₁`, `H♭ = max {H_*, 2 C₀}`. `log_structureFn_ess` is this statement; the threshold `γ̂`
of the corollary is taken below that of AZ's Proposition 3.8, instead of enlarging `H♭`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.ESS

theorem growthExponent_two (d : ℕ) : growthExponent d 2 = 1 := by
  unfold growthExponent; field_simp; ring

theorem half_le_growthExponent {d : ℕ} {p : ℝ} (hp : 2 ≤ p) : p / 2 ≤ growthExponent d p := by
  unfold growthExponent
  rw [le_div_iff₀ (by positivity)]
  nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]

theorem heightError_nonneg {R H : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H) : 0 ≤ heightError R H :=
  le_min (by positivity) (by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + R); linarith)

theorem le_rpow_of_le_mul_rpow {p c γ h : ℝ} (hc : c ≤ 1) (hγ : 0 < γ) (hh : 1 ≤ h)
    (hp : p ≤ c * (γ * h) ^ (-(1 / 2 : ℝ))) : p ≤ γ ^ (-(1 / 2 : ℝ)) := by
  have h1 : (γ * h) ^ (-(1 / 2 : ℝ)) ≤ γ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow hγ.le (by linarith)]
    exact mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos hh (by norm_num))
  have h2 : 0 ≤ (γ * h) ^ (-(1 / 2 : ℝ)) := by positivity
  nlinarith

/-- Corollary 3.7 (`01-statements.tex:184–192`), `e.E.ess`, `e.E.gess`, `e.E.profile`. -/
theorem ess_cells (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c γhat C Hflat : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < γhat ∧ γhat ≤ 1 / 256 ∧ 1 ≤ C ∧ 1 ≤ Hflat ∧
    ∀ R : ℝ, 0 ≤ R → ∀ γ : ℝ, 0 < γ → γ ≤ γhat → Hflat * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
    ∀ (m : ℤ) (hm : n + 2 ≤ m),
      let H := height M.nu γ cstar m n
      let X : ℝ → ℝ := fun q ↦ Real.log ((structureFn M e' q m n hm).toReal /
        (structureFn M e' q (n + 2) n le_rfl).toReal)
      0 < structureFn M e' p m n hm ∧ structureFn M e' p m n hm < ⊤ ∧
      |X p - growthExponent d p * X 2| ≤
          C * growthExponent d p * Real.sqrt γ +
            C * (1 + R) / blockLength κ γ * growthExponent d p * |X 2| ∧
      |X p - p / 2 * X 2 - (growthExponent d p - p / 2) * H| ≤
          C * p * Real.sqrt γ + C * (1 + R) / blockLength κ γ * growthExponent d p * H ∧
      |Real.log (structureFn M e' p m n hm).toReal - growthExponent d p * H| ≤
          C * p * Real.sqrt γ + C * growthExponent d p / blockLength κ γ * heightError R H := by
  obtain ⟨c, γ1, C0, Hs, hc0, hc1, hγ1, hγ1', hC0, hHs, key⟩ :=
    log_structureFn_sub_height_le d hd cstar hcstar κ hκ
  obtain ⟨-, γ₀, C1, hγ₀, hγ₀', hC1, hin⟩ := inner_smallest_scale d hd cstar hcstar
  refine ⟨c, min γ1 γ₀, 8 * C0 + C1, max Hs (2 * C0), hc0, hc1, lt_min hγ1 hγ₀,
    (min_le_right _ _).trans hγ₀', by linarith, hHs.trans (le_max_left _ _), ?_⟩
  intro R hR γ hγ hγle hh M hM hRot n hϱ p hp hpc e' he' m hm H X
  have hγ1le : γ ≤ γ1 := hγle.trans (min_le_left _ _)
  have hγ₀le : γ ≤ γ₀ := hγle.trans (min_le_right _ _)
  have hR1 : (0 : ℝ) ≤ 1 + R := by linarith
  have hh1 : Hs * (1 + R) ≤ blockLength κ γ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hR1).trans hh
  have hh2 : 2 * C0 * (1 + R) ≤ blockLength κ γ :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hR1).trans hh
  have hh0 : (1 : ℝ) ≤ blockLength κ γ := by nlinarith
  have hpγ : p ≤ γ ^ (-(1 / 2 : ℝ)) := le_rpow_of_le_mul_rpow hc1 hγ hh0 hpc
  have hp2 : (2 : ℝ) ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := hp.trans hpc
  obtain ⟨hpos, hfin, hXp, -⟩ := key R hR γ hγ hγ1le hh1 M hM hRot n hϱ p hp hpc e' he' m hm
  obtain ⟨-, -, hX2, -⟩ := key R hR γ hγ hγ1le hh1 M hM hRot n hϱ 2 le_rfl hp2 e' he' m hm
  obtain ⟨hpos', hfin', -, -⟩ := key R hR γ hγ hγ1le hh1 M hM hRot n hϱ p hp hpc e' he' (n + 2) le_rfl
  have hH : 0 ≤ H := AnomalousScaling.Proof.recurrence_tau_nonneg _ _ _ hγ hcstar.1 _ _
  have hB : heightError R H ≤ (1 + R) * H := min_le_left _ _
  have hB0 : 0 ≤ heightError R H := heightError_nonneg hR hH
  rw [growthExponent_two, one_mul] at hX2
  have hcomb := ess_combine (C1 := C1) hC0 (by linarith) (Real.sqrt_nonneg γ) hR hH hh2 hp
    (half_le_growthExponent hp) hB hX2 hXp
  refine ⟨hpos, hfin, hcomb.1, hcomb.2, ?_⟩
  have hL : |Real.log (structureFn M e' p (n + 2) n le_rfl).toReal| ≤ C1 * p * Real.sqrt γ := by
    rw [structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hγ₀le.trans hγ₀'⟩ M hM hRot n e' e'
      he' he' p hp (n + 2) le_rfl]
    exact ((hin γ hγ hγ₀le M hM hRot).2 n e' e' he' he').2 p hp hpγ |>.2.2
  have hlog : Real.log (structureFn M e' p m n hm).toReal =
      X p + Real.log (structureFn M e' p (n + 2) n le_rfl).toReal := by
    show _ = Real.log (_ / _) + _
    rw [Real.log_div (ENNReal.toReal_pos hpos.ne' hfin.ne).ne' (ENNReal.toReal_pos hpos'.ne' hfin'.ne).ne']
    ring
  have hA0 : 0 ≤ growthExponent d p := (by positivity : (0 : ℝ) ≤ p / 2).trans (half_le_growthExponent hp)
  have hh00 : 0 < (blockLength κ γ : ℝ) := by linarith
  have hs := Real.sqrt_nonneg γ
  rw [hlog]
  have hk : 0 ≤ growthExponent d p / blockLength κ γ * heightError R H := by positivity
  have hXp' : |X p - growthExponent d p * H| ≤ C0 * p * Real.sqrt γ +
      C0 * growthExponent d p / blockLength κ γ * heightError R H := hXp
  calc _ = |(X p - growthExponent d p * H) + Real.log (structureFn M e' p (n + 2) n le_rfl).toReal| := by
        ring_nf
    _ ≤ |X p - growthExponent d p * H| + |Real.log (structureFn M e' p (n + 2) n le_rfl).toReal| :=
        abs_add_le _ _
    _ ≤ _ := by
      have e1 : C0 * growthExponent d p / blockLength κ γ * heightError R H =
          C0 * (growthExponent d p / blockLength κ γ * heightError R H) := by ring
      have e2 : (8 * C0 + C1) * growthExponent d p / blockLength κ γ * heightError R H =
          (8 * C0 + C1) * (growthExponent d p / blockLength κ γ * heightError R H) := by ring
      have hps : 0 ≤ p * Real.sqrt γ := mul_nonneg (by linarith) hs
      have f1 : C0 * p * Real.sqrt γ = C0 * (p * Real.sqrt γ) := by ring
      have f2 : (8 * C0 + C1) * p * Real.sqrt γ = (8 * C0 + C1) * (p * Real.sqrt γ) := by ring
      have f3 : C1 * p * Real.sqrt γ = C1 * (p * Real.sqrt γ) := by ring
      rw [e1, f1] at hXp'
      rw [f3] at hL
      rw [e2, f2]
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C0) hk, mul_nonneg (by linarith : (0 : ℝ) ≤ C0) hps,
        mul_nonneg (by linarith : (0 : ℝ) ≤ C1) hk]

end LagrangianIntermittency.ESS
