module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
import AnomalousScaling.Exports.FirstScales
import AnomalousScaling.Exports.Normalized
import AnomalousScaling.Exports.ResidueInputs
import AnomalousScaling.Proof.Induction.Step
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Almost monotonicity of the structure function along a residue -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Exports

/-- AZ Lemma 4.2's proof with (4.6), (4.8) and Proposition 3.8(a), under `h ≥ C'(1 + ϱ_{n+2})` (AZ Remark 4.3);
*The intermittent field* 03:54. -/
theorem structureFunction_almostMonotone_of_le_blockLength (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c C C' γ₀ : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 1 ≤ C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, C' * (1 + molecularRatio M.nu γ cstar (n + 2)) ≤ blockLength κ γ →
    ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
      (∀ s : ℤ, n + 2 ≤ s →
        0 < structureFunction M n e e' p s ∧ structureFunction M n e e' p s < ⊤) ∧
      ∀ s s' : ℤ, n + 2 ≤ s' → s' ≤ s → (blockLength κ γ ∣ s - s' ∨ s' = n + 2) →
        structureFunction M n e e' p s' ≤
          ENNReal.ofReal (Real.exp (C * p * Real.sqrt γ)) * structureFunction M n e e' p s := by
  obtain ⟨j, J₀, hj, hJ₀, K, hK, hinputs⟩ :=
    residueInputs_of_le_blockLength d hd cstar hcstar κ hκ
  obtain ⟨D₀, hnormalized⟩ := normalized_ratio_and_monotone d hd cstar hcstar κ hκ j J₀ hj hJ₀ K hK
  let D := max 1 D₀
  have hD : 1 ≤ D := le_max_left _ _
  have hD₀ : D₀ ≤ D := le_max_right _ _
  obtain ⟨c, γ₀, hc, hc₁, hγ₀, hγ₀max, hinputs⟩ := hinputs D hD
  refine ⟨c, 5 * K, D, γ₀, hc, hc₁, by linarith only [hK], hD, hγ₀, hγ₀max, ?_⟩
  intro γ hγ hγle p hp hpmax M hM hR n hlarge e e' he he'
  obtain ⟨⟨hh, hnine, hsmallD, hKγ⟩, hinputs⟩ := hinputs γ hγ hγle p hp hpmax
  obtain ⟨hstart, hresidue⟩ := hinputs M hM hR n e e' he he'
  have hsmall : D₀ * p ^ 2 * γ * blockLength κ γ ≤ 1 :=
    (show D₀ * p ^ 2 * γ * blockLength κ γ ≤ D * p ^ 2 * γ * blockLength κ γ by
      gcongr).trans hsmallD
  have hρ : 0 ≤ molecularRatio M.nu γ cstar (n + 2) := by
    have := hcstar.1
    unfold molecularRatio
    positivity
  have hlarge' : D₀ * (1 + molecularRatio M.nu γ cstar (n + 2)) ≤ blockLength κ γ :=
    (mul_le_mul_of_nonneg_right hD₀ (by positivity)).trans hlarge
  let x (r : Fin (blockLength κ M.gamma).toNat) (a : ℕ) :=
    structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r a)
  let base := structureFunction M n e e' p (n + 2)
  have hbase : 0 < base.toReal := by
    obtain ⟨hpos, hfin, -⟩ := hstart 0 (by positivity)
    rw [Nat.cast_zero, add_zero] at hpos hfin
    exact ENNReal.toReal_pos hpos.ne' hfin.ne
  let F := ENNReal.ofReal (Real.exp (5 * K * p * Real.sqrt γ))
  have hlift {u v : ℝ≥0∞} (hu : 0 < u.toReal) (hv : 0 < v.toReal)
      (H : Real.log u.toReal - Real.log v.toReal ≤ 5 * K * p * Real.sqrt γ) : u ≤ F * v := by
    have H' := Real.exp_le_exp.mpr (sub_le_iff_le_add.mp H)
    rw [Real.exp_add, Real.exp_log hu, Real.exp_log hv] at H'
    simpa only [F, ENNReal.ofReal_mul (Real.exp_nonneg _),
      ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp hu).2.ne,
      ENNReal.ofReal_toReal (ENNReal.toReal_pos_iff.mp hv).2.ne] using ENNReal.ofReal_le_ofReal H'
  -- Compare the logarithms on each residue, splitting at the last starting scale.
  have hrow (r : Fin (blockLength κ M.gamma).toNat) :
      (∀ a, 0 < (x r a).toReal) ∧ (∀ a a', a ≤ a' → x r a ≤ F * x r a') ∧
        ∀ a, base ≤ F * x r a := by
    obtain ⟨μ, hβ, hμ, hmean, hrec⟩ := hresidue r
    let β (a : ℕ) := betaAt M (residueScale n (blockLength κ M.gamma) r a)
    obtain ⟨hstep, hmono⟩ := hnormalized γ hγ (hγle.trans hγ₀max) M hM hR n e e' he he' p hp r
      hnine hsmall hlarge' hstart β μ hβ hμ hmean hrec
    let k := J₀ - 1
    have hk : k < J₀ := by omega
    let y (a : ℕ) := (x r a).toReal / (1 + β a) ^ p
    have hy (a : ℕ) (ha : k ≤ a) : 0 < y a := by
      simpa only [Nat.add_sub_cancel] using (hstep (a + 1) (by omega)).1
    have hβpos (a : ℕ) : 0 < 1 + β a := by
      linarith only [(abs_le.mp (hβ a)).1, hKγ]
    have hfirst (a a' : ℕ) (haa' : a ≤ a') (ha' : a' < J₀) :=
      firstScales_log_comparison hd hcstar ⟨hγ, hγle.trans hγ₀max⟩ M hM n e e' hp r hstart haa' ha'
    have hx (a : ℕ) : 0 < (x r a).toReal := by
      by_cases ha : a < J₀
      · have H := hfirst a a le_rfl ha
        exact ENNReal.toReal_pos H.1.ne' H.2.1.ne
      · exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos (hβpos a) p)).mp (hy a (by omega))
    let L (a : ℕ) := Real.log (x r a).toReal
    have hlogY (a : ℕ) : Real.log (y a) = L a - p * Real.log (1 + β a) := by
      dsimp only [y, L]
      rw [Real.log_div (hx a).ne' (Real.rpow_pos_of_pos (hβpos a) p).ne',
        Real.log_rpow (hβpos a)]
    let t := K * Real.sqrt γ
    have ht : 0 ≤ t := by positivity
    have hquad : 2 * t ^ 2 ≤ t / 4 := by
      nlinarith only [mul_nonneg ht (show 0 ≤ 1 / 8 - t by exact sub_nonneg.mpr hKγ)]
    have hmeanDiff (a : ℕ) : |Real.log (1 + β a)| ≤ 3 / 2 * t := by
      have h := (Proof.residue_log_mean hKγ (hβ a)).1
      change |Real.log (1 + β a) - β a| ≤ 2 * t ^ 2 at h
      have habs : |β a| ≤ t := hβ a
      rw [show Real.log (1 + β a) = (Real.log (1 + β a) - β a) + β a by ring]
      exact (abs_add_le ..).trans (by linarith only [h, habs, hquad, ht])
    have hlate (a a' : ℕ) (ha : k ≤ a) (haa' : a ≤ a') :
        L a - L a' ≤ 3 * K * p * Real.sqrt γ := by
      have H : y a ≤ y a' := hmono ha (ha.trans haa') haa'
      have Hlog := Real.log_le_log (hy a ha) H
      rw [hlogY, hlogY] at Hlog
      have Hβ := (abs_sub _ _).trans (add_le_add (hmeanDiff a) (hmeanDiff a'))
      have Hmul := mul_le_mul_of_nonneg_left ((le_abs_self _).trans Hβ)
        (show 0 ≤ p by linarith only [hp])
      change p * (Real.log (1 + β a) - Real.log (1 + β a')) ≤ p * (3 / 2 * t + 3 / 2 * t) at Hmul
      dsimp only [t] at Hmul
      linarith only [Hlog, Hmul]
    have hearly (a a' : ℕ) (haa' : a ≤ a') (ha' : a' < J₀) :
        L a - L a' ≤ 2 * K * p * Real.sqrt γ := by
      have H := (hfirst a a' haa' ha').2.2.2.2.1
      change -(2 * K * p * Real.sqrt γ) ≤ Real.log ((x r a').toReal / (x r a).toReal) at H
      rw [Real.log_div (hx a').ne' (hx a).ne'] at H
      dsimp only [L]
      linarith only [H]
    have hbaseEarly (a : ℕ) (ha : a < J₀) :
        Real.log base.toReal - L a ≤ K * p * Real.sqrt γ := by
      have H := (hfirst a a le_rfl ha).2.2.2.2.2.2
      change -(K * p * Real.sqrt γ) ≤ Real.log ((x r a).toReal / base.toReal) at H
      rw [Real.log_div (hx a).ne' hbase.ne'] at H
      dsimp only [L]
      linarith only [H]
    have hKpγ : 0 ≤ K * p * Real.sqrt γ := by positivity
    refine ⟨hx, ?_, ?_⟩
    · intro a a' haa'
      apply hlift (hx a) (hx a')
      change L a - L a' ≤ _
      by_cases ha' : a' < J₀
      · linarith only [hearly a a' haa' ha', hKpγ]
      by_cases ha : k ≤ a
      · linarith only [hlate a a' ha haa', hKpγ]
      linarith only [hearly a k (by omega) hk, hlate k a' le_rfl (by omega)]
    · intro a
      apply hlift hbase (hx a)
      change Real.log base.toReal - L a ≤ _
      by_cases ha : a < J₀
      · linarith only [hbaseEarly a ha, hKpγ]
      linarith only [hbaseEarly k hk, hlate k a le_rfl (by omega), hKpγ]
  -- Use Euclidean division to identify the residue and its index.
  let h := blockLength κ γ
  let r (s : ℤ) : Fin (blockLength κ M.gamma).toNat :=
    ⟨((s - (n + 2)) % h).toNat, by
      rw [hM.1]
      exact (Int.toNat_lt_toNat hh).mpr (Int.emod_lt_of_pos _ hh)⟩
  let a (s : ℤ) : ℕ := ((s - (n + 2)) / h).toNat
  have hscale (s : ℤ) (hs : n + 2 ≤ s) : x (r s) (a s) = structureFunction M n e e' p s := by
    dsimp only [x, residueScale, r, a]
    rw [hM.1, Int.toNat_of_nonneg (Int.emod_nonneg _ hh.ne'),
      Int.toNat_of_nonneg (Int.ediv_nonneg (sub_nonneg.mpr hs) hh.le)]
    congr 1
    rw [mul_comm]
    have H := Int.mul_ediv_add_emod (s - (n + 2)) h
    change n + 2 + (s - (n + 2)) % h + h * ((s - (n + 2)) / h) = s
    omega
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [← hscale s hs]
    exact ENNReal.toReal_pos_iff.mp ((hrow (r s)).1 (a s))
  · intro s s' hs' hss' hcompare
    rw [← hscale s (hs'.trans hss')]
    rcases hcompare with hdvd | rfl
    · rw [← hscale s' hs']
      have hmod : (s' - (n + 2)) ≡ (s - (n + 2)) [ZMOD h] :=
        Int.modEq_iff_dvd.mpr (by rwa [show s - (n + 2) - (s' - (n + 2)) = s - s' by ring])
      have hr : r s' = r s := Fin.ext (congrArg Int.toNat hmod.eq)
      have ha : a s' ≤ a s := Int.toNat_le_toNat (Int.ediv_le_ediv hh (by omega))
      rw [hr]
      exact (hrow (r s)).2.1 _ _ ha
    · exact (hrow (r s)).2.2 (a s)

end AnomalousScaling.Exports
