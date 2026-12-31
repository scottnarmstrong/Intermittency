module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.tau
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Exports.Normalized
import AnomalousScaling.Exports.ResidueInputs
import AnomalousScaling.Frozen.Defs.betaAt
import AnomalousScaling.Frozen.Defs.residueScale
import AnomalousScaling.Frozen.tau_properties
import AnomalousScaling.Proof.Induction.Numerical
import AnomalousScaling.Proof.Induction.Step
import IntermittentField.Frozen.structureFn_eq_structureFunction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 5.5(a): comparison of structure functions along a residue

`sections/03-moments.tex:116-124` (e.mom.residue): for the scales `m_a = n + 2 + r + a h` of one
residue and `b₁ ≤ b`,
`|log (𝒮_p(m_b; n) / 𝒮_p(m_{b₁}; n)) - A_d(p) τ_{m_{b₁}}(m_b - m_{b₁})| ≤ C p √γ + C (b - b₁) p² γ`.

The proof is the paper's: the first `J₀` scales of the residue by AZ Proposition 3.9
(`residueInputs_of_le_blockLength`), the later ones by summing the normalized recurrence (4.8)
(`normalized_ratio_and_monotone`) over the steps `b* < a ≤ b`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.Moments

noncomputable section

/-- The logarithm is `1`-Lipschitz on `[1, ∞)`. -/
theorem qiscaleA_abs_log_sub_log_le {u E : ℝ} (hu : 1 ≤ u) (hE : 1 ≤ E) :
    |Real.log u - Real.log E| ≤ |u - E| := by
  have key : ∀ {a b : ℝ}, 1 ≤ a → 1 ≤ b → b ≤ a → Real.log a - Real.log b ≤ a - b := by
    intro a b ha hb hba
    have hb0 : 0 < b := by linarith
    rw [← Real.log_div (by linarith) hb0.ne']
    have := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < a) hb0)
    have h2 : a / b - 1 ≤ a - b := by
      rw [div_sub_one hb0.ne', div_le_iff₀ hb0]
      nlinarith
    linarith
  rcases le_total E u with h | h
  · rw [abs_of_nonneg (by linarith [Real.log_le_log (by linarith) h]), abs_of_nonneg (by linarith)]
    exact key hu hE h
  · rw [abs_of_nonpos (by linarith [Real.log_le_log (by linarith) h]), abs_of_nonpos (by linarith)]
    linarith [key hE hu h]

/-- **Lemma 5.5(a)** (`e.mom.residue`): comparison of the structure functions along a residue. The
constants `c`, `C` depend only on the data; the threshold `γflat` also on `C_mol`. -/
theorem qiscaleA_residue (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γflat : ℝ,
    0 < γflat ∧ γflat ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γflat → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
    ∀ r : ℕ, (r : ℤ) < blockLength κ γ → ∀ b₁ b : ℕ, b₁ ≤ b →
    ∀ m₁ m : ℤ, ∀ (hm₁ : n + 2 ≤ m₁) (hm : n + 2 ≤ m),
      m₁ = n + 2 + r + b₁ * blockLength κ γ → m = n + 2 + r + b * blockLength κ γ →
      0 < structureFn M e' p m₁ n hm₁ ∧ structureFn M e' p m₁ n hm₁ < ⊤ ∧
      0 < structureFn M e' p m n hm ∧ structureFn M e' p m n hm < ⊤ ∧
      |Real.log ((structureFn M e' p m n hm).toReal / (structureFn M e' p m₁ n hm₁).toReal) -
          growthExponent d p * tau M.nu γ cstar m₁ (m - m₁).toNat| ≤
        C * p * Real.sqrt γ + C * ((b : ℝ) - b₁) * p ^ 2 * γ := by
  obtain ⟨j, J₀, hj, hJ₀, K, hK, hinputs⟩ :=
    Exports.residueInputs_of_le_blockLength d hd cstar hcstar κ hκ
  obtain ⟨K', hnorm⟩ := Exports.normalized_ratio_and_monotone d hd cstar hcstar κ hκ j J₀ hj hJ₀ K hK
  let D := max 1 K'
  have hD₁ : 1 ≤ D := le_max_left _ _
  have hK'D : K' ≤ D := le_max_right _ _
  obtain ⟨c, δ, hc, hc1, hδ, hδmax, hinputs⟩ := hinputs D hD₁
  have hK0 : 0 ≤ K := by linarith
  refine ⟨c, 6 * K + D, hc, hc1, by linarith, fun Cmol hCmol ↦ ?_⟩
  obtain ⟨δh, hδh, -, hthreshold⟩ :=
    Range.exists_block_length_threshold hκ.1 (max 1 (D * (1 + Cmol))) zero_lt_one 0 zero_lt_one
  refine ⟨min δ δh, lt_min hδ hδh, (min_le_left _ _).trans hδmax, ?_⟩
  intro γ hγ hγδ M hM hR p hp hpmax n hmol e' he' r hr b₁ b hb m₁ m hm₁ hm hm₁e hme
  have hγδ' := hγδ.trans (min_le_left _ _)
  have hγmax := hγδ'.trans hδmax
  obtain ⟨⟨hblock, hnine, hsmallD, hKsmall⟩, hinputs⟩ := hinputs γ hγ hγδ' p hp hpmax
  obtain ⟨hstartK, hresidue⟩ := hinputs M hM hR n e' e' he' he'
  rw [structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hγmax⟩ M hM hR n e' e' he' he' p hp
      m hm,
    structureFn_eq_structureFunction d hd cstar hcstar γ ⟨hγ, hγmax⟩ M hM hR n e' e' he' he' p hp
      m₁ hm₁]
  let h := (blockLength κ γ).toNat
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg hblock.le
  have hhR : ((blockLength κ γ : ℤ) : ℝ) = h := by exact_mod_cast hh.symm
  have hhpos : 0 < h := by omega
  have hhM : blockLength κ M.gamma = (h : ℤ) := by rw [hM.1]; exact hh.symm
  have hrh : r < h := by omega
  let r' : Fin (blockLength κ M.gamma).toNat := ⟨r, by rw [hM.1]; exact hrh⟩
  have hscale (a : ℕ) :
      residueScale n (blockLength κ M.gamma) r' a = n + 2 + ((r + a * h : ℕ) : ℤ) := by
    simp only [residueScale, hhM, r', Nat.cast_add, Nat.cast_mul]
    ring
  have hρ : 0 ≤ molecularRatio M.nu γ cstar (n + 2) := by
    have := hcstar.1
    unfold molecularRatio
    positivity
  -- the molecular condition gives `D (1 + ϱ) ≤ h`
  have hbig : D * (1 + molecularRatio M.nu γ cstar (n + 2)) ≤ blockLength κ γ := by
    have hbigh : max 1 (D * (1 + Cmol)) ≤ (h : ℝ) :=
      (hthreshold γ hγ (hγδ.trans (min_le_right _ _)) h hh).1
    have hρ' := hmol.trans (div_le_self hCmol (by rw [hhR]; exact (le_max_left _ _).trans hbigh))
    rw [hhR]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hρ']) (zero_le_one.trans hD₁)).trans
      ((le_max_right _ _).trans hbigh)
  have hsmall : K' * p ^ 2 * γ * blockLength κ γ ≤ 1 :=
    (show K' * p ^ 2 * γ * blockLength κ γ ≤ D * p ^ 2 * γ * blockLength κ γ by gcongr).trans
      hsmallD
  have hbig' : K' * (1 + molecularRatio M.nu γ cstar (n + 2)) ≤ blockLength κ γ :=
    (mul_le_mul_of_nonneg_right hK'D (by positivity)).trans hbig
  obtain ⟨μ, hβ, hμ, hmeanK, hrecK⟩ := hresidue r'
  let β (a : ℕ) := betaAt M (residueScale n (blockLength κ M.gamma) r' a)
  obtain ⟨hratio, hmono⟩ := hnorm γ hγ hγmax M hM hR n e' e' he' he' p hp r' hnine hsmall hbig'
    hstartK β μ hβ hμ hmeanK hrecK
  have hβ8 (a : ℕ) : 0 < 1 + β a := by
    have := (abs_le.mp ((hβ a).trans hKsmall)).1
    linarith only [this]
  let S (a : ℕ) := structureFunction M n e' e' p (residueScale n (blockLength κ M.gamma) r' a)
  let x (a : ℕ) := (S a).toReal
  let y (a : ℕ) := x a / (1 + β a) ^ p
  let A := growthExponent d p
  let T (a : ℕ) := tau M.nu γ cstar (n + 2) (r + a * h)
  have hA : 0 ≤ A := by
    have : (0 : ℝ) ≤ p := by linarith only [hp]
    dsimp only [A, growthExponent]
    positivity
  have hρ0 (l : ℤ) : 0 ≤ molecularRatio M.nu γ cstar l := by
    have := hcstar.1
    unfold molecularRatio
    positivity
  obtain ⟨hτadd, hτbd, -, -⟩ := tau_properties cstar hcstar γ ⟨hγ, hγmax⟩ M.nu M.nu_pos
  have hτ0 (l : ℤ) (g : ℕ) : 0 ≤ tau M.nu γ cstar l g :=
    (div_nonneg (by have := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num); positivity)
      (by linarith only [hρ0 l])).trans (hτbd l g).1
  have hSdef (a : ℕ) : S a = structureFunction M n e' e' p (n + 2 + ((r + a * h : ℕ) : ℤ)) := by
    simp only [S, hscale]
  have hinit (a : ℕ) (ha : a < J₀) :
      0 < S a ∧ S a < ⊤ ∧ |Real.log (x a / (structureFunction M n e' e' p (n + 2)).toReal) -
        A * T a| ≤ K * p * Real.sqrt γ := by
    have hag : r + a * h ≤ J₀ * h := calc
      _ ≤ (a + 1) * h := by rw [Nat.add_mul, one_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right h ha
    have H := hstartK (r + a * h) (by rw [← hh]; exact_mod_cast hag)
    rw [← hSdef] at H
    exact H
  have hS0 := hstartK 0 (by rw [← hh]; positivity)
  simp only [Nat.cast_zero, add_zero] at hS0
  have hS0r := ENNReal.toReal_pos hS0.1.ne' hS0.2.1.ne
  have hpos (a : ℕ) : 0 < S a ∧ S a < ⊤ := by
    by_cases ha : a < J₀
    · exact ⟨(hinit a ha).1, (hinit a ha).2.1⟩
    · have hy := (hratio (a + 1) (by omega)).1
      simp only [Nat.add_sub_cancel] at hy
      have := (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos (hβ8 a) p)).mp hy
      exact ⟨(ENNReal.toReal_pos_iff.mp this).1, (ENNReal.toReal_pos_iff.mp this).2⟩
  have hxpos (a : ℕ) : 0 < x a := ENNReal.toReal_pos (hpos a).1.ne' (hpos a).2.ne
  have hy0 (a : ℕ) : 0 < y a := div_pos (hxpos a) (Real.rpow_pos_of_pos (hβ8 a) p)
  have hlogx (a : ℕ) : Real.log (x a) = Real.log (y a) + p * Real.log (1 + β a) := by
    have : x a = y a * (1 + β a) ^ p := by
      dsimp only [y]
      field_simp [(Real.rpow_pos_of_pos (hβ8 a) p).ne']
    rw [this, Real.log_mul (hy0 a).ne' (Real.rpow_pos_of_pos (hβ8 a) p).ne',
      Real.log_rpow (hβ8 a)]
  have hlogβ (a : ℕ) : |Real.log (1 + β a)| ≤ 2 * (K * Real.sqrt γ) :=
    (Proof.residue_log_mean hKsmall (hβ a)).2
  -- the increments of `T`
  have hTadd (a a' : ℕ) (haa : a ≤ a') :
      T a' = T a + tau M.nu γ cstar (n + 2 + ((r + a * h : ℕ) : ℤ)) ((a' - a) * h) := by
    have := hτadd (n + 2) (r + a * h) ((a' - a) * h)
    rw [show r + a * h + (a' - a) * h = r + a' * h by
      rw [add_assoc, ← Nat.add_mul, Nat.add_sub_cancel' haa]] at this
    exact this
  -- one step
  have hstep (a : ℕ) (ha : J₀ ≤ a) :
      |(Real.log (y a) - A * T a) - (Real.log (y (a - 1)) - A * T (a - 1))| ≤
        K' * p ^ 2 * γ := by
    have hr := (hratio a ha).2
    have hτ : tau M.nu γ cstar (residueScale n (blockLength κ M.gamma) r' ((a : ℤ) - 1)) h =
        T a - T (a - 1) := by
      rw [show (a : ℤ) - 1 = ((a - 1 : ℕ) : ℤ) by omega, hscale, hTadd (a - 1) a (by omega)]
      simp only [Nat.sub_sub_self (show 1 ≤ a by omega), one_mul, T]
      ring
    have hu : 1 ≤ y a / y (a - 1) :=
      (one_le_div (hy0 _)).mpr (hmono (Set.mem_Ici.mpr (by omega)) (Set.mem_Ici.mpr (by omega))
        (Nat.sub_le a 1))
    have hE : 1 ≤ Real.exp (A * (T a - T (a - 1))) :=
      Real.one_le_exp (mul_nonneg hA (by rw [← hτ]; exact hτ0 _ _))
    change |y a / y (a - 1) - Real.exp (A * tau M.nu γ cstar
      (residueScale n (blockLength κ M.gamma) r' ((a : ℤ) - 1)) h)| ≤ _ at hr
    rw [hτ] at hr
    have := (qiscaleA_abs_log_sub_log_le hu hE).trans hr
    rw [Real.log_div (hy0 a).ne' (hy0 (a - 1)).ne', Real.log_exp] at this
    convert this using 2
    ring
  obtain ⟨bs, hbs1, hbs2, hbs3, hbs4⟩ : ∃ bs : ℕ, b₁ ≤ bs ∧ bs ≤ b ∧ (b₁ < bs → bs < J₀) ∧
      (bs < b → J₀ ≤ bs + 1) :=
    ⟨max b₁ (min b (J₀ - 1)), by omega, by omega, by omega, by omega⟩
  -- the first scales: `b₁ ≤ bs`
  have P1 : |Real.log (x bs / x b₁) - A * (T bs - T b₁)| ≤ 2 * (K * p * Real.sqrt γ) := by
    rcases hbs1.eq_or_lt with heq | hlt
    · subst heq
      rw [div_self (hxpos _).ne', Real.log_one]
      simp only [sub_self, mul_zero, abs_zero]
      have : 0 ≤ K * p * Real.sqrt γ := by
        have : (0 : ℝ) ≤ p := by linarith only [hp]
        positivity
      linarith only [this]
    · have H1 := (hinit bs (hbs3 hlt)).2.2
      have H2 := (hinit b₁ (by have := hbs3 hlt; omega)).2.2
      have hsplit : Real.log (x bs / x b₁) - A * (T bs - T b₁) =
          (Real.log (x bs / (structureFunction M n e' e' p (n + 2)).toReal) - A * T bs) -
          (Real.log (x b₁ / (structureFunction M n e' e' p (n + 2)).toReal) - A * T b₁) := by
        rw [show x bs / x b₁ = (x bs / (structureFunction M n e' e' p (n + 2)).toReal) /
          (x b₁ / (structureFunction M n e' e' p (n + 2)).toReal) by
            field_simp [(hxpos _).ne', hS0r.ne'],
          Real.log_div (div_pos (hxpos _) hS0r).ne' (div_pos (hxpos _) hS0r).ne']
        ring
      rw [hsplit]
      exact (abs_sub _ _).trans (by linarith only [H1, H2])
  -- the later scales: `bs ≤ b`
  have P2 : |Real.log (x b / x bs) - A * (T b - T bs)| ≤
      4 * (p * (K * Real.sqrt γ)) + ((b - bs : ℕ) : ℝ) * (K' * p ^ 2 * γ) := by
    rcases hbs2.eq_or_lt with heq | hlt
    · subst heq
      rw [div_self (hxpos _).ne', Real.log_one]
      simp only [sub_self, mul_zero, abs_zero, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      have : 0 ≤ K * Real.sqrt γ := by positivity
      have : (0 : ℝ) ≤ p := by linarith only [hp]
      positivity
    · have hbs := hbs4 hlt
      have hL := Proof.residue_abs_diff_le (fun a ↦ Real.log (y a) - A * T a) hbs2
        (D := K' * p ^ 2 * γ) fun i hi _ ↦ hstep i (by omega)
      have hsplit : Real.log (x b / x bs) - A * (T b - T bs) =
          ((Real.log (y b) - A * T b) - (Real.log (y bs) - A * T bs)) +
            p * (Real.log (1 + β b) - Real.log (1 + β bs)) := by
        rw [Real.log_div (hxpos _).ne' (hxpos _).ne', hlogx, hlogx]
        ring
      rw [hsplit]
      have h2 := (abs_sub (Real.log (1 + β b)) (Real.log (1 + β bs))).trans
        (add_le_add (hlogβ b) (hlogβ bs))
      have hp0 : (0 : ℝ) ≤ p := by linarith only [hp]
      calc _ ≤ _ := abs_add_le _ _
        _ ≤ ((b - bs : ℕ) : ℝ) * (K' * p ^ 2 * γ) + p * (2 * (K * Real.sqrt γ) +
              2 * (K * Real.sqrt γ)) := by
          refine add_le_add hL ?_
          rw [abs_mul, abs_of_nonneg hp0]
          exact mul_le_mul_of_nonneg_left h2 hp0
        _ = _ := by ring
  -- the clock
  have hmres (a : ℕ) :
      residueScale n (blockLength κ M.gamma) r' a = n + 2 + r + a * blockLength κ γ := by
    simp only [residueScale, hM.1, r']
  have hmb : m = n + 2 + ((r + b * h : ℕ) : ℤ) := by
    rw [hme, ← hh]; push_cast; ring
  have hm₁b : m₁ = n + 2 + ((r + b₁ * h : ℕ) : ℤ) := by
    rw [hm₁e, ← hh]; push_cast; ring
  have hmm : m - m₁ = (((b - b₁) * h : ℕ) : ℤ) := by
    rw [hmb, hm₁b, Nat.cast_mul, Nat.cast_sub hb]; push_cast; ring
  have hτ : tau M.nu γ cstar m₁ (m - m₁).toNat = T b - T b₁ := by
    rw [hmm, Int.toNat_natCast, hm₁b, hTadd b₁ b hb]
    ring
  have hSm : structureFunction M n e' e' p m = S b := by
    simp only [S, hmres, hme]
  have hSm₁ : structureFunction M n e' e' p m₁ = S b₁ := by
    simp only [S, hmres, hm₁e]
  rw [hSm, hSm₁, hτ]
  refine ⟨(hpos b₁).1, (hpos b₁).2, (hpos b).1, (hpos b).2, ?_⟩
  show |Real.log (x b / x b₁) - A * (T b - T b₁)| ≤ _
  have hsplit : Real.log (x b / x b₁) - A * (T b - T b₁) =
      (Real.log (x b / x bs) - A * (T b - T bs)) + (Real.log (x bs / x b₁) - A * (T bs - T b₁)) := by
    rw [Real.log_div (hxpos _).ne' (hxpos _).ne', Real.log_div (hxpos _).ne' (hxpos _).ne',
      Real.log_div (hxpos _).ne' (hxpos _).ne']
    ring
  rw [hsplit]
  have hcount : ((b - bs : ℕ) : ℝ) ≤ (b : ℝ) - b₁ := by
    rw [Nat.cast_sub hbs2]
    have : (b₁ : ℝ) ≤ bs := by exact_mod_cast hbs1
    linarith only [this]
  have hp0 : (0 : ℝ) ≤ p := by linarith only [hp]
  have hγ0 : 0 ≤ p ^ 2 * γ := by positivity
  have hcount' : ((b - bs : ℕ) : ℝ) * (K' * p ^ 2 * γ) ≤ D * ((b : ℝ) - b₁) * p ^ 2 * γ := by
    calc ((b - bs : ℕ) : ℝ) * (K' * p ^ 2 * γ) = (((b - bs : ℕ) : ℝ) * K') * (p ^ 2 * γ) := by ring
      _ ≤ (D * ((b : ℝ) - b₁)) * (p ^ 2 * γ) := by
        refine mul_le_mul_of_nonneg_right ?_ hγ0
        calc ((b - bs : ℕ) : ℝ) * K' ≤ ((b - bs : ℕ) : ℝ) * D :=
              mul_le_mul_of_nonneg_left hK'D (Nat.cast_nonneg _)
          _ ≤ ((b : ℝ) - b₁) * D := mul_le_mul_of_nonneg_right hcount (by linarith only [hD₁])
          _ = _ := by ring
      _ = _ := by ring
  have hsq : 0 ≤ K * p * Real.sqrt γ := by positivity
  have hb' : 0 ≤ ((b : ℝ) - b₁) * (p ^ 2 * γ) := by
    have : (b₁ : ℝ) ≤ b := by exact_mod_cast hb
    exact mul_nonneg (by linarith only [this]) hγ0
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (4 * (p * (K * Real.sqrt γ)) + ((b - bs : ℕ) : ℝ) * (K' * p ^ 2 * γ)) +
        2 * (K * p * Real.sqrt γ) := add_le_add P2 P1
    _ ≤ _ := by
      have h1 : 0 ≤ D * (p * Real.sqrt γ) := by positivity
      have h2 : 0 ≤ K * (((b : ℝ) - b₁) * (p ^ 2 * γ)) := mul_nonneg hK0 hb'
      nlinarith only [hcount', hsq, h1, h2]

end

end QuenchedIntermittency.Moments
