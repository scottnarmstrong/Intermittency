module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.tau
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Exports.ResidueInputs
import AnomalousScaling.Frozen.induction_residue
import AnomalousScaling.Frozen.tau_properties
import AnomalousScaling.Proof.Induction.Numerical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth of the structure function in the clock `τ`

AZ (e.pf.tau), `sections/04-proof.tex:196-203`. By Remark 4.3 (`sections/04-proof.tex:211-213`)
it holds under the hypothesis `h ≥ C'(1 + ϱ_{L₀})` of Lemma 4.2 in place of the molecular condition;
then all constants, and the threshold on `γ`, depend only on the data. The form under the molecular
condition of Theorem 1.3 is deduced from this one.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Exports

/-- **AZ (4.9)**, `e.pf.tau`, under the hypothesis of Remark 4.3: `h ≥ C'(1 + ϱ_{n+2})` replaces the
molecular condition. The constants `c`, `C`, `C'` and the threshold `γ₀` depend only on the data. -/
theorem log_structureFunction_sub_tau_le_of_le_blockLength (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c C C' γ₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 1 ≤ C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, C' * (1 + molecularRatio M.nu γ cstar (n + 2)) ≤ blockLength κ γ →
    ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ m : ℤ, n + 2 ≤ m →
      0 < structureFunction M n e e' p m ∧ structureFunction M n e e' p m < ⊤ ∧
      |Real.log ((structureFunction M n e e' p m).toReal /
          (structureFunction M n e e' p (n + 2)).toReal) -
        growthExponent d p * tau M.nu γ cstar (n + 2) (m - (n + 2)).toNat| ≤
        (C + C') * p * Real.sqrt γ +
          C' / blockLength κ γ * p ^ 2 * γ * (m - (n + 2)) := by
  obtain ⟨j, J₀, hj, hJ₀, K, hK, hinputs⟩ :=
    residueInputs_of_le_blockLength d hd cstar hcstar κ hκ
  obtain ⟨K', hind⟩ := induction_residue d hd cstar hcstar κ hκ j J₀ hj hJ₀ K hK
  let D := max 1 K'
  have hD₁ : 1 ≤ D := le_max_left _ _
  have hD : 0 < D := zero_lt_one.trans_le hD₁
  have hK'D : K' ≤ D := le_max_right _ _
  obtain ⟨c, δ, hc, hc1, hδ, hδmax, hinputs⟩ := hinputs D hD₁
  refine ⟨c, K, D, δ, hc, hc1, hK, hD₁, hδ, hδmax, ?_⟩
  intro γ hγ hγδ p hp hpmax M hM hR n hbigD e e' he he' m hm
  obtain ⟨⟨hblock, hnine, hsmallD, -⟩, hinputs⟩ := hinputs γ hγ hγδ p hp hpmax
  obtain ⟨hstartK, hresidue⟩ := hinputs M hM hR n e e' he he'
  have hγmax := hγδ.trans hδmax
  let h := (blockLength κ γ).toNat
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg hblock.le
  have hhR : ((blockLength κ γ : ℤ) : ℝ) = h := by exact_mod_cast hh.symm
  have hhpos : 0 < h := by omega
  have hsmall : K' * p ^ 2 * γ * blockLength κ γ ≤ 1 :=
    (show K' * p ^ 2 * γ * blockLength κ γ ≤ D * p ^ 2 * γ * blockLength κ γ by
      gcongr).trans hsmallD
  have hρ : 0 ≤ molecularRatio M.nu γ cstar (n + 2) := by
    have := hcstar.1
    unfold molecularRatio
    positivity
  have hbig' : K' * (1 + molecularRatio M.nu γ cstar (n + 2)) ≤ blockLength κ γ :=
    (mul_le_mul_of_nonneg_right hK'D (by positivity)).trans hbigD
  -- the residue of `m`
  let g := (m - (n + 2)).toNat
  have hg : (g : ℤ) = m - (n + 2) := Int.toNat_of_nonneg (by omega)
  let r : Fin (blockLength κ M.gamma).toNat :=
    ⟨g % h, by rw [hM.1]; exact Nat.mod_lt _ hhpos⟩
  let b := g / h
  have hgb : (r : ℕ) + b * h = g := by
    dsimp only [r, b]
    rw [mul_comm]
    exact Nat.mod_add_div g h
  have hhM : blockLength κ M.gamma = (h : ℤ) := by rw [hM.1]; exact hh.symm
  have hscale (a : ℕ) :
      residueScale n (blockLength κ M.gamma) r a = n + 2 + ((r : ℕ) + a * h : ℕ) := by
    simp only [residueScale, hhM, Nat.cast_add, Nat.cast_mul]
    ring
  have hm' : residueScale n (blockLength κ M.gamma) r b = m := by rw [hscale, hgb, hg]; ring
  obtain ⟨μ, hβ, hμ, hmeanK, hrecK⟩ := hresidue r
  let β (a : ℕ) := betaAt M (residueScale n (blockLength κ M.gamma) r a)
  obtain ⟨hmono, hsum⟩ := hind γ hγ hγmax M hM hR n e e' he he' p hp r
    hnine hsmall hbig' hstartK β μ hβ hμ hmeanK hrecK
  have hpos (a : ℕ) : 0 < structureFunction M n e e' p
      (residueScale n (blockLength κ M.gamma) r a) ∧
      structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r a) < ⊤ :=
    have H := hmono a a a le_rfl le_rfl
    ⟨H.1, H.2.1⟩
  have hposm := hpos b
  rw [hm'] at hposm
  refine ⟨hposm.1, hposm.2, ?_⟩
  -- the first scales, then the summation of Lemma 4.2
  have hr : (r : ℕ) < h := Nat.mod_lt _ hhpos
  have hinit (a : ℕ) (ha : a < J₀) := by
    have hag : (r : ℕ) + a * h ≤ J₀ * h := calc
      _ ≤ (a + 1) * h := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right h ha
    exact hstartK ((r : ℕ) + a * h) (by rw [← hh]; exact_mod_cast hag)
  have hgR : (m : ℝ) - (n + 2) = g := by exact_mod_cast hg.symm
  rw [hgR, hhR]
  change |Real.log ((structureFunction M n e e' p m).toReal /
      (structureFunction M n e e' p (n + 2)).toReal) -
    growthExponent d p * tau M.nu γ cstar (n + 2) g| ≤ _
  by_cases hb : b < J₀
  · have H := (hinit b hb).2.2
    rw [hgb, hg, show n + 2 + (m - (n + 2)) = m by ring] at H
    refine H.trans (le_add_of_le_of_nonneg ?_ (by positivity))
    gcongr
    exact le_add_of_nonneg_right hD.le
  let k := J₀ - 1
  have hk : k < J₀ := by omega
  have hk1 : k + 1 = J₀ := by omega
  obtain ⟨-, -, hlerr⟩ := hinit k hk
  obtain ⟨hbasepos, hbasefin, -⟩ := hstartK 0 (by rw [← hh]; positivity)
  simp only [Nat.cast_zero, add_zero] at hbasepos hbasefin
  have H := hsum b (by omega)
  rw [hm', show (J₀ : ℤ) - 1 = (k : ℤ) by omega, hscale k] at H
  let T : ℕ → ℝ := fun a ↦ tau M.nu γ cstar (n + 2) ((r : ℕ) + a * h)
  have htel : ∑ a ∈ Finset.Icc J₀ b, tau M.nu γ cstar
      (residueScale n (blockLength κ M.gamma) r (a - 1)) h = T b - T k := by
    rw [← Proof.residue_sum_increments T (a := k) (b := b) (by omega), hk1]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha₁ : 1 ≤ a := by have := (Finset.mem_Icc.mp ha).1; omega
    have hadd := (tau_properties cstar hcstar γ ⟨hγ, hγmax⟩ M.nu M.nu_pos).1 (n + 2)
      ((r : ℕ) + (a - 1) * h) h
    have he : (r : ℕ) + (a - 1) * h + h = (r : ℕ) + a * h := by
      rw [add_assoc, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ha₁]
    rw [he] at hadd
    rw [show (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega, hscale]
    exact eq_sub_of_add_eq' hadd.symm
  change |Real.log ((structureFunction M n e e' p m).toReal /
      (structureFunction M n e e' p (n + 2 + ((r : ℕ) + k * h : ℕ))).toReal) -
    growthExponent d p * ∑ a ∈ Finset.Icc J₀ b, tau M.nu γ cstar
      (residueScale n (blockLength κ M.gamma) r (a - 1)) h| ≤ _ at H
  have hTb : T b = tau M.nu γ cstar (n + 2) g := by dsimp only [T]; rw [hgb]
  rw [htel, hTb] at H
  have hlpos := hpos k
  rw [hscale] at hlpos
  have hS₀ := (ENNReal.toReal_pos hbasepos.ne' hbasefin.ne).ne'
  have hSl := (ENNReal.toReal_pos hlpos.1.ne' hlpos.2.ne).ne'
  have hSm := (ENNReal.toReal_pos hposm.1.ne' hposm.2.ne).ne'
  have hcount : ((b : ℝ) - J₀ + 1) ≤ (g : ℝ) / h := by
    have hNat : (b - k) * h ≤ g := (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (by omega)
    have hCast : ((b - k : ℕ) : ℝ) * h ≤ (g : ℝ) := by exact_mod_cast hNat
    have hJCast : (k : ℝ) + 1 = (J₀ : ℝ) := by exact_mod_cast hk1
    rw [Nat.cast_sub (show k ≤ b by omega)] at hCast
    rw [le_div_iff₀ (by positivity), ← hJCast]
    exact le_of_eq_of_le (by ring) hCast
  have H' := H.trans (show _ ≤ D * p * Real.sqrt γ + D * ((g : ℝ) / h) * p ^ 2 * γ by
    refine add_le_add (by gcongr) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg p)) hγ.le)
    have hJb : (J₀ : ℝ) ≤ b := by exact_mod_cast (show J₀ ≤ b by omega)
    exact mul_le_mul hK'D hcount (by linarith only [hJb]) hD.le)
  have hsplit : Real.log ((structureFunction M n e e' p m).toReal /
        (structureFunction M n e e' p (n + 2)).toReal) -
      growthExponent d p * tau M.nu γ cstar (n + 2) g =
      (Real.log ((structureFunction M n e e' p (n + 2 + ((r : ℕ) + k * h : ℕ))).toReal /
          (structureFunction M n e e' p (n + 2)).toReal) - growthExponent d p * T k) +
        (Real.log ((structureFunction M n e e' p m).toReal /
            (structureFunction M n e e' p (n + 2 + ((r : ℕ) + k * h : ℕ))).toReal) -
          growthExponent d p * (tau M.nu γ cstar (n + 2) g - T k)) := by
    rw [Real.log_div hSm hS₀, Real.log_div hSl hS₀, Real.log_div hSm hSl]
    ring
  rw [hsplit]
  exact ((abs_add_le _ _).trans (add_le_add hlerr H')).trans_eq (by ring)

/-- **AZ (4.9)**, `e.pf.tau`, under the molecular condition of Theorem 1.3. The constants `c`, `C`,
`C'` depend only on the data; the threshold `γ₀` depends also on `C_mol`. -/
theorem log_structureFunction_sub_tau_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c C C' : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 1 ≤ C' ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ m : ℤ, n + 2 ≤ m →
      0 < structureFunction M n e e' p m ∧ structureFunction M n e e' p m < ⊤ ∧
      |Real.log ((structureFunction M n e e' p m).toReal /
          (structureFunction M n e e' p (n + 2)).toReal) -
        growthExponent d p * tau M.nu γ cstar (n + 2) (m - (n + 2)).toNat| ≤
        (C + C') * p * Real.sqrt γ +
          C' / blockLength κ γ * p ^ 2 * γ * (m - (n + 2)) := by
  obtain ⟨c, C, C', γ₁, hc, hc1, hC, hC', hγ₁, hγ₁max, H⟩ :=
    log_structureFunction_sub_tau_le_of_le_blockLength d hd cstar hcstar κ hκ
  refine ⟨c, C, C', hc, hc1, hC, hC', fun Cmol hCmol ↦ ?_⟩
  obtain ⟨δh, hδh, -, hthreshold⟩ :=
    Range.exists_block_length_threshold hκ.1 (max 1 (C' * (1 + Cmol))) zero_lt_one 0 zero_lt_one
  refine ⟨min γ₁ δh, lt_min hγ₁ hδh, (min_le_left _ _).trans hγ₁max, ?_⟩
  intro γ hγ hγδ p hp hpmax M hM hR n hmol
  refine H γ hγ (hγδ.trans (min_le_left _ _)) p hp hpmax M hM hR n ?_
  have hh0 : 0 ≤ blockLength κ γ := Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have hbig := (hthreshold γ hγ (hγδ.trans (min_le_right _ _)) (blockLength κ γ).toNat
    (Int.toNat_of_nonneg hh0)).1
  rw [show (((blockLength κ γ).toNat : ℕ) : ℝ) = (blockLength κ γ : ℝ) by
    exact_mod_cast Int.toNat_of_nonneg hh0] at hbig
  have hρ := hmol.trans (div_le_self hCmol ((le_max_left _ _).trans hbig))
  exact (mul_le_mul_of_nonneg_left (by linarith only [hρ]) (zero_le_one.trans hC')).trans
    ((le_max_right _ _).trans hbig)

end AnomalousScaling.Exports
