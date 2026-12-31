module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.condSlope
public import AnomalousScaling.Frozen.Defs.residueScale
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.FirstOrder.Defs.Input
import AnomalousScaling.FirstOrder.OneShellA.Moments
import AnomalousScaling.FirstOrder.OneShellA.Pathwise
import AnomalousScaling.FirstOrder.OneShellA.Sign
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Section3.Provider.Stream.OriginConcentration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# One-shell changes of the coarse slope: part (a)

AZ Proposition `p.oneshell`(a) (`sections/13-first-order.tex:324-327`, proof `13:434-479`):
`‖ |X_i| ‖_{L²} ≤ C γ h⁴`. The sign identity `(e.fo.sign)` splits `X_i` into `G_0` and the
conditional expectations of the second differences `δ²_a`; each is bounded on a good event
(Steps 1 and 2) and by the cap `(e.fo.cap)` on its complement, of probability `γ^h`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm matrixOperatorNorm_nonneg)
open AnomalousScaling.Root (completedLaw completedSigma pi_le_completedSigma)
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

section Norms

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem osa_eLpNorm_mul (r : ℝ≥0∞) {f g : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun ω ↦ f ω * g ω) r μ ≤ eLpNorm f (2 * r) μ * eLpNorm g (2 * r) μ := by
  have : ENNReal.HolderTriple (2 * r) (2 * r) r := ⟨by
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]⟩
  exact eLpNorm_smul_le_mul_eLpNorm (p := 2 * r) (q := 2 * r) (r := r) (φ := f) (f := g) hf hg

private theorem osa_eLpNorm_one_add [IsProbabilityMeasure μ] {f : Ω → ℝ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (h : eLpNorm f p μ ≤ 1) :
    eLpNorm (fun ω ↦ 1 + f ω) p μ ≤ 2 := by
  refine (eLpNorm_add_le (f := fun _ ↦ (1 : ℝ)) (g := f) hp).trans ?_
  rw [eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (NeZero.ne μ), measure_univ,
    ENNReal.one_rpow, mul_one, enorm_one, ← one_add_one_eq_two]
  exact add_le_add le_rfl h

/-- A bound off a bad set and a cap everywhere. -/
private theorem osa_eLpNorm_split {f Q Φ : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (hQ : AEStronglyMeasurable Q μ) (hΦ : AEStronglyMeasurable Φ μ) {B : Set Ω}
    (hB : MeasurableSet B) (h : ∀ᵐ ω ∂μ, (ω ∉ B → ‖f ω‖ ≤ Q ω) ∧ ‖f ω‖ ≤ Φ ω) :
    eLpNorm f 2 μ ≤ eLpNorm Q 2 μ + μ B ^ (1 / 4 : ℝ) * eLpNorm Φ 4 μ := by
  have h1 : AEStronglyMeasurable (B.indicator fun _ ↦ (1 : ℝ)) μ :=
    aestronglyMeasurable_const.indicator hB
  have hle : eLpNorm f 2 μ ≤ eLpNorm
      (fun ω ↦ ‖Q ω‖ + ‖B.indicator (fun _ ↦ (1 : ℝ)) ω * Φ ω‖) 2 μ := by
    refine eLpNorm_mono_ae_real hf (h.mono fun ω hω ↦ ?_)
    by_cases hωB : ω ∈ B
    · rw [Set.indicator_of_mem hωB, one_mul]
      exact hω.2.trans ((Real.le_norm_self _).trans (le_add_of_nonneg_left (norm_nonneg _)))
    · exact (hω.1 hωB).trans ((Real.le_norm_self _).trans
        (le_add_of_nonneg_right (norm_nonneg _)))
  refine hle.trans ((eLpNorm_add_le one_le_two).trans ?_)
  have h4 : eLpNorm (B.indicator fun _ ↦ (1 : ℝ)) (2 * 2) μ = μ B ^ (1 / 4 : ℝ) := by
    rw [show (2 : ℝ≥0∞) * 2 = 4 by norm_num,
      eLpNorm_indicator_const hB.nullMeasurableSet (by norm_num) ENNReal.ofNat_ne_top, enorm_one, one_mul,
      ENNReal.toReal_ofNat]
  refine add_le_add (eLpNorm_norm _ hQ).le ?_
  refine ((eLpNorm_norm (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) ω * Φ ω)
    (h1.mul hΦ)).le.trans (osa_eLpNorm_mul 2 h1 hΦ)).trans_eq ?_
  rw [h4, show (2 : ℝ≥0∞) * 2 = 4 by norm_num]

end Norms

/-- `3^{(1+d/2)(j+1)h}` times the fourth root of `γ^h` is at most `γ²`. -/
private theorem osa_bad_arith {γ R : ℝ} {h : ℕ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) 
    (hRγ : R ^ 8 * γ ≤ 1) (hh : 16 ≤ h) : (γ ^ h) ^ (1 / 4 : ℝ) * R ^ h ≤ γ ^ 2 := by
  have h4 : ((γ ^ h) ^ (1 / 4 : ℝ)) ^ 4 = γ ^ h := by
    rw [one_div]
    exact Real.rpow_inv_natCast_pow (pow_nonneg hγ.le h) (n := 4) (by norm_num)
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  rw [mul_pow, h4]
  refine le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity) ?_
  have e : (γ ^ h * (R ^ h) ^ 4) ^ 2 = γ ^ h * (R ^ 8 * γ) ^ h := by
    rw [mul_pow (R ^ 8), ← pow_mul R 8 h]
    ring
  rw [e, show ((γ ^ 2) ^ 4) ^ 2 = γ ^ 16 by ring]
  calc γ ^ h * (R ^ 8 * γ) ^ h ≤ γ ^ h * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hRγ) (pow_nonneg hγ.le _)
    _ ≤ γ ^ 16 := by
        rw [mul_one]
        exact pow_le_pow_of_le_one hγ.le hγ1 hh

/-- **`p.oneshell`(a)**: `Σ_i` is integrable and `‖ |X_i| ‖_{L²} ≤ C γ h⁴`. -/
theorem fo_oneShell_a (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ 1 / 256 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
        L = residueScale n (blockLength κ M.gamma) r (b - 1) →
        L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
      ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
        Integrable (coarseSlope M hs i) M.P.toMeasure.completion ∧
        eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (condSlope M hs i ω)) 2
          M.P.toMeasure.completion ≤ ENNReal.ofReal (C * γ * blockLength κ γ ^ 4) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨hκ0, hκ1⟩ := hκ
  have hκpos : 0 < κ := by linarith only [hκ0]
  obtain ⟨Chom, hChom, Herr⟩ := osa_error_moments d cstar hcstar.1
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨⌈Chom * Real.log 3 / κ⌉₊ + 1, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  have hj2 : 2 ≤ j := by omega
  have hjr : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  set s : ℝ := (128 * ((j : ℝ) + 1))⁻¹ with hsdef
  have hs0 : 0 < s := by positivity
  have hsN : s * (128 * ((j + 1 : ℕ) : ℝ)) ≤ 1 := by
    rw [hsdef, Nat.cast_add_one, inv_mul_cancel₀ (by positivity)]
  have hs4 : s ≤ 1 / 4 := by
    rw [hsdef, one_div]
    exact inv_anti₀ (by norm_num) (by linarith only [hjr])
  have hs2 : s ≤ 1 / 2 := hs4.trans (by norm_num)
  have h8 : 0 < s / 8 := by linarith only [hs0]
  obtain ⟨Ce, ce, γe, hCe, hce, hγe, He⟩ := Herr Chom le_rfl κ hκ0 hκ1 (j + 1) s hs0 hs4
  obtain ⟨Cc, hCc, Hc⟩ := osa_cap_sample d hd hs0 hs2
  obtain ⟨Cb, εb, hCb, hεb, Hb⟩ := osa_bottom_sample d hd hκ0 hκ1 j (j + 1) hj2 le_rfl hs0 hsN
  obtain ⟨Cs, εs, hCs, hεs, -, Hs⟩ :=
    osa_second_sample d hd hκ0 hκ1 j (j + 1) hj2 le_rfl hs0 hsN
  obtain ⟨Ci, γi, hCi, hγi, Hi⟩ := fo_input d hcstar.1 hκ0 hκ1 (j + 1)
  obtain ⟨Cz, hCz, Hz⟩ := osa_size_moment d (j + 1)
  obtain ⟨Ct, γt, hCt, hγt, Ht⟩ := osa_T_moment d hcstar.1 hκ0 hκ1
  set ε₁ : ℝ := min εb εs with hε₁
  have hε₁0 : 0 < ε₁ := lt_min hεb hεs
  set Kn : ℕ := 6 * 3 ^ ((d + 1) * (j + 3)) with hKn
  have hKn0 : (0 : ℝ) < Kn := by
    exact_mod_cast (show 0 < Kn by positivity)
  set R : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((j : ℝ) + 1)) with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos three_pos _
  have hsqrt8 : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  -- the thresholds
  obtain ⟨γ1, hγ1, -, T1⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ0 16 (a := 1)
    one_pos 1 (c' := ce / 16) (by positivity)
  obtain ⟨γ2, hγ2, -, T2⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ0 0 (a := 1 / 4)
    (by norm_num) (3 / 2) (c' := ε₁ / (2 * j * Ce * Real.sqrt 8)) (by positivity)
  obtain ⟨γ3, hγ3, -, T3⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ0 0 (a := 1 / 2 - 1 / 128)
    (by norm_num) (3 / 2) (c' := 1 / (((j : ℝ) + 2) * Kn * Ce * Real.sqrt 8)) (by positivity)
  obtain ⟨γ4, hγ4, -, T4⟩ := AnomalousScaling.Range.exists_block_length_threshold hκ0 0 (a := 1 / 2)
    (by norm_num) 1 (c' := 1 / Ct) (by positivity)
  set cj : ℝ := Real.sqrt ((j : ℝ) + 3) * (Real.sqrt ((j : ℝ) + 2) *
    (3 : ℝ) ^ (6 * (2 * Chom * Real.log 3)⁻¹) + 1) + 1 with hcj
  have hcj0 : 0 < cj := by positivity
  set Cf : ℝ := Ce * cj with hCf
  have hCf0 : 0 < Cf := mul_pos hCe hcj0
  set C₀ : ℝ := 2 * Cb * Cf + 12 * Cc with hC₀
  set C₁ : ℝ := 4 * Cs * Ci ^ 2 * Cz ^ 2 + 48 * Cc with hC₁
  refine ⟨(d : ℝ) ^ 2 * (C₀ + ((j : ℝ) + 1) * C₁),
    min (min (min γ1 γ2) (min γ3 γ4)) (min (min γe γi) (min γt (min (1 / (16 * Ce ^ 2))
      (min (R ^ 8)⁻¹ ((2 : ℝ) ^ (j + 2) * (Kn : ℝ) ^ 8)⁻¹)))), ?_, ?_⟩
  · simp only [lt_min_iff]
    exact ⟨⟨⟨hγ1, hγ2⟩, hγ3, hγ4⟩, ⟨hγe, hγi⟩, hγt, by positivity, by positivity,
      by positivity⟩
  intro γ hγ hγ₀ hγ256 M hM hrot n rr b hb m L L' hm hL hL' hs i
  simp only [le_min_iff] at hγ₀
  obtain ⟨⟨⟨g1, g2⟩, g3, g4⟩, ⟨ge, gi⟩, gt, gCe, gR, gK⟩ := hγ₀
  have hγ1' : γ ≤ 1 := hγ256.trans (by norm_num)
  have hMγ : M.gamma = γ := hM.1
  -- the block length
  have hH0 : 0 ≤ blockLength κ γ := Int.ceil_nonneg (mul_nonneg hκpos.le (abs_nonneg _))
  set h : ℕ := (blockLength κ γ).toNat with hhdef
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg hH0
  obtain ⟨t1a, t1b⟩ := T1 γ hγ g1 h hh
  have h16 : 16 ≤ h := by exact_mod_cast t1a
  have hhr : (16 : ℝ) ≤ h := by exact_mod_cast h16
  have hh0 : (0 : ℝ) < h := by linarith only [hhr]
  have t2 := (T2 γ hγ g2 h hh).2
  have t3 := (T3 γ hγ g3 h hh).2
  have t4 := (T4 γ hγ g4 h hh).2
  rw [Real.rpow_one, Real.rpow_one] at t1b
  have h32 : (h : ℝ) ^ (3 / 2 : ℝ) = h * Real.sqrt h := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hh0,
      Real.rpow_one]
  rw [h32] at t2 t3
  rw [Real.rpow_one, ← Real.sqrt_eq_rpow] at t4
  have hbl : blockLength κ M.gamma = (h : ℤ) := by rw [hMγ, hh]
  have hmL : m - L = h := by
    rw [hm, hL, ← hbl]
    unfold residueScale
    ring
  have hLL : L - L' = j * h := by
    rw [hL, hL', ← hbl]
    unfold residueScale
    ring
  have hmL' : m - L' = ((j : ℤ) + 1) * h := by
    have e : m - L' = (m - L) + (L - L') := by ring
    rw [e, hmL, hLL]
    ring
  have hjhz : ((j * h : ℕ) : ℤ) = L - L' := by
    rw [hLL]
    push_cast
    rfl
  have hjh : 6 ≤ j * h := le_trans (by omega) (Nat.le_mul_of_pos_left h (by omega))
  have h2h : 2 * h ≤ j * h := Nat.mul_le_mul_right h hj2
  set μ := M.P.toMeasure with hμ
  set σ := sigmaBar M L' with hσdef
  have hσ : 0 < σ := (Annealed.sigmaBar M L').2
  have hsγ : 0 < Real.sqrt γ := Real.sqrt_pos.2 hγ
  -- moments of the errors
  have hq16 : (16 : ℝ) ≤ ce / γ := by
    rw [le_div_iff₀ hγ]
    have := le_mul_of_one_le_right hγ.le (show (1 : ℝ) ≤ h by linarith only [hhr])
    linarith only [this, t1b]
  have hrange : ∀ k : ℤ, L' ≤ k → k ≤ m → |k - L'| ≤ ((j + 1 : ℕ) : ℤ) * h := by
    intro k h1 h2
    rw [abs_of_nonneg (by omega), Nat.cast_add_one, ← hmL']
    omega
  have herr16 : ∀ (L'' l : ℤ) (x : Vec d), L' ≤ L'' → L'' ≤ m → L' ≤ l → l ≤ m →
      eLpNorm (fun ω ↦ foError (s / 8) σ x l (coeffField M.nu L'' ω).toFun) 16 μ ≤ 1 := by
    intro L'' l x a1 a2 a3 a4
    have h := (He γ M hM hrot ge h hh 16 (by norm_num) hq16 L' L'' l x (hrange l a3 a4)
      (hrange L'' a1 a2)).1
    rw [ENNReal.ofReal_ofNat] at h
    refine h.trans (ENNReal.ofReal_le_one.2 ?_)
    have h16γ : Real.sqrt (16 * γ) ≤ Ce⁻¹ := by
      rw [Real.sqrt_le_left (inv_nonneg.2 hCe.le), inv_pow]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * Ce ^ 2)).1 gCe
      rw [← one_div, le_div_iff₀ (pow_pos hCe 2)]
      linear_combination this
    exact (mul_le_mul_of_nonneg_left h16γ hCe.le).trans_eq (mul_inv_cancel₀ hCe.ne')
  -- the cap
  set Φ : ℤ → (ℤ → ShellField d) → ℝ := fun k ω ↦
    (1 + foError (s / 8) σ (latticePt n 0) m (coeffField M.nu k ω).toFun) ^ 2 +
      (1 + foError (s / 8) σ (latticePt n i.1.1) L (coeffField M.nu (min L k) ω).toFun) ^ 2 *
        (1 + matrixOperatorNorm (osaT M i k ω)) with hΦ
  have hTm : ∀ k, AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (osaT M i k ω)) μ :=
    fun k ↦ (ShellField.continuous_matrixOperatorNorm.measurable.comp
      (Measurable.of_eval fun a ↦ Measurable.of_eval fun c ↦
        measurable_osaT M hs i k a c : Measurable (osaT M i k))).aestronglyMeasurable
  have hem : ∀ (L'' l : ℤ) (x : Vec d) (t : ℝ), 0 < t → AEStronglyMeasurable
      (fun ω ↦ foError t σ x l (coeffField M.nu L'' ω).toFun) μ := fun L'' l x t ht ↦
    (osa_measurable_foError M L'' x l ht hσ).aestronglyMeasurable
  have hΦ4 : ∀ k : ℤ, L' ≤ k → k ≤ m →
      AEStronglyMeasurable (Φ k) μ ∧ eLpNorm (Φ k) 4 μ ≤ 12 := by
    intro k hk1 hk2
    set e1 := fun ω ↦ foError (s / 8) σ (latticePt n (0 : Fin d → ℤ)) m (coeffField M.nu k ω).toFun with he1
    set e2 := fun ω ↦ foError (s / 8) σ (latticePt n i.1.1) L
      (coeffField M.nu (min L k) ω).toFun with he2
    set tt := fun ω ↦ matrixOperatorNorm (osaT M i k ω) with htt
    have m1 : AEStronglyMeasurable (fun ω ↦ 1 + e1 ω) μ :=
      aestronglyMeasurable_const.add (hem _ _ _ _ h8)
    have m2 : AEStronglyMeasurable (fun ω ↦ 1 + e2 ω) μ :=
      aestronglyMeasurable_const.add (hem _ _ _ _ h8)
    have m3 : AEStronglyMeasurable (fun ω ↦ 1 + tt ω) μ :=
      aestronglyMeasurable_const.add (hTm k)
    have n1 : eLpNorm (fun ω ↦ 1 + e1 ω) 8 μ ≤ 2 :=
      osa_eLpNorm_one_add (by norm_num)
        ((eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans
          (herr16 k m _ hk1 hk2 (by omega) le_rfl))
    have n2 : eLpNorm (fun ω ↦ 1 + e2 ω) 16 μ ≤ 2 :=
      osa_eLpNorm_one_add (by norm_num)
        (herr16 (min L k) L _ (le_min hs.2.1 hk1) ((min_le_left _ _).trans hs.2.2) hs.2.1
          hs.2.2)
    have n3 : eLpNorm (fun ω ↦ 1 + tt ω) 8 μ ≤ 2 := by
      refine osa_eLpNorm_one_add (by norm_num)
        ((Ht γ M hM gt h hh n L' L m hmL hs i k hk2).trans (ENNReal.ofReal_le_one.2 ?_))
      have := mul_le_mul_of_nonneg_left t4 hCt.le
      rw [mul_one_div_cancel hCt.ne'] at this
      linear_combination this
    have p1 : eLpNorm (fun ω ↦ (1 + e1 ω) * (1 + e1 ω)) 4 μ ≤ 4 := by
      refine (osa_eLpNorm_mul 4 m1 m1).trans ?_
      rw [show (2 : ℝ≥0∞) * 4 = 8 by norm_num]
      exact (mul_le_mul' n1 n1).trans_eq (by norm_num)
    have p2 : eLpNorm (fun ω ↦ (1 + e2 ω) * (1 + e2 ω)) 8 μ ≤ 4 := by
      refine (osa_eLpNorm_mul 8 m2 m2).trans ?_
      rw [show (2 : ℝ≥0∞) * 8 = 16 by norm_num]
      exact (mul_le_mul' n2 n2).trans_eq (by norm_num)
    have p3 : eLpNorm (fun ω ↦ (1 + e2 ω) * (1 + e2 ω) * (1 + tt ω)) 4 μ ≤ 8 := by
      refine (osa_eLpNorm_mul 4 (f := fun ω ↦ (1 + e2 ω) * (1 + e2 ω)) (m2.mul m2) m3).trans ?_
      rw [show (2 : ℝ≥0∞) * 4 = 8 by norm_num]
      exact (mul_le_mul' p2 n3).trans_eq (by norm_num)
    have e : Φ k = (fun ω ↦ (1 + e1 ω) * (1 + e1 ω)) +
        fun ω ↦ (1 + e2 ω) * (1 + e2 ω) * (1 + tt ω) := by
      funext ω
      simp only [hΦ, he1, he2, htt, Pi.add_apply, sq]
    rw [e]
    refine ⟨(m1.mul m1).add ((m2.mul m2).mul m3), (eLpNorm_add_le (by norm_num)).trans ?_⟩
    exact (add_le_add p1 p3).trans_eq (by norm_num)
  set P : ℝ := (3 : ℝ) ^ ((1 + (d : ℝ) / 2) * ((m : ℝ) - L')) with hP
  have hPR : P = R ^ h := by
    have e : (m : ℝ) - L' = ((j : ℝ) + 1) * h := by exact_mod_cast hmL'
    rw [hP, hR, e, ← mul_assoc, Real.rpow_mul_natCast (by norm_num)]
  have hP0 : 0 < P := Real.rpow_pos_of_pos three_pos _
  have hcap : ∀ (k : ℤ) (ω : ℤ → ShellField d) (a c : Fin d),
      ‖osaG M hs i k ω a c‖ ≤ Cc * P * Φ k ω := fun k ω a c ↦
    Hc M n L' L m hs i σ hσ k ω a c
  have hΦ0 : ∀ k ω, 0 ≤ Φ k ω := fun k ω ↦
    add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
      (add_nonneg zero_le_one (matrixOperatorNorm_nonneg _)))
  have hGm : ∀ k, AEStronglyMeasurable (osaG M hs i k) μ := fun k ↦
    AEMeasurable.aestronglyMeasurable (β := Fin d → Fin d → ℝ)
      (measurable_osaG M hs i k).aemeasurable
  have hGem : ∀ k (a c : Fin d), AEStronglyMeasurable (fun ω ↦ osaG M hs i k ω a c) μ :=
    fun k a c ↦ ((measurable_pi_apply c).comp ((measurable_pi_apply a).comp
      (show Measurable (β := Fin d → Fin d → ℝ) (osaG M hs i k) from
        measurable_osaG M hs i k))).aestronglyMeasurable
  have hGint : ∀ k : ℤ, L' ≤ k → k ≤ m → Integrable (osaG M hs i k) μ := by
    intro k hk1 hk2
    have hΦint : Integrable (Φ k) μ := memLp_one_iff_integrable.1
      (MemLp.mono_exponent (q := 4) ((hΦ4 k hk1 hk2).2.trans_lt ENNReal.ofNat_lt_top)
        (by norm_num))
    refine (hΦint.const_mul (Cc * P)).mono' (hGm k) (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (Matrix.norm_le_iff (mul_nonneg (mul_pos hCc hP0).le (hΦ0 k ω))).2 (hcap k ω)
  -- the family of the shell `k`
  set X : Fin 3 × Fin 2 → Vec d := fun p ↦ osaX i p.2 with hX
  set MV : Fin 3 × Fin 2 → ℤ := fun p ↦ ![m, L] p.2 with hMV
  set η : ℤ → (ℤ → ShellField d) → Fin 3 × Fin 2 → CoeffField d :=
    fun k ω p ↦ osaEta M L m k ω p.1 p.2 with hη
  set δ : ℝ := ε₁ / (2 * j * h) with hδ
  have hδ0 : 0 < δ := div_pos hε₁0 (by positivity)
  set Bm : ℝ := Ce * Real.sqrt (8 * h * γ) with hBm
  have hBm' : Bm = Ce * Real.sqrt 8 * Real.sqrt h * Real.sqrt γ := by
    rw [hBm, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num)]
    ring
  have hBm0 : 0 ≤ Bm := mul_nonneg hCe.le (Real.sqrt_nonneg _)
  have hBδ : Bm / δ ≤ γ ^ (1 / 4 : ℝ) := by
    have h14 : Real.sqrt γ = γ ^ (1 / 4 : ℝ) * γ ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hγ, Real.sqrt_eq_rpow]
      norm_num
    have t := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * j * Ce * Real.sqrt 8)).1 t2
    rw [div_le_iff₀ hδ0, hBm', h14, hδ, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left t (Real.rpow_nonneg hγ.le (1 / 4))
    linear_combination this
  have hfam : ∀ k : ℤ, L' < k → k ≤ m →
      AEStronglyMeasurable (fun ω ↦ 1 + γ ^ (-(1 / 128) : ℝ) *
          foSigma s σ L' m X MV (η k ω)) μ ∧
        eLpNorm (fun ω ↦ 1 + γ ^ (-(1 / 128) : ℝ) * foSigma s σ L' m X MV (η k ω)) 8 μ ≤ 2 ∧
        μ {ω | ¬IsFoGood s σ L' δ X MV (η k ω)} ≤ ENNReal.ofReal (γ ^ h) := by
    intro k hk1 hk2
    have hbounds : ∀ p, L' ≤ MV p ∧ MV p ≤ m := fun p ↦ by
      obtain ⟨a, c⟩ := p
      have := hs.2.1
      have := hs.2.2
      fin_cases c <;> simp [hMV] <;> omega
    have hlev : ∀ (a : Fin 3) (c : Fin 2), L' ≤ min (![m, L] c) (![k - 1, k, k] a) ∧
        min (![m, L] c) (![k - 1, k, k] a) ≤ m := fun a c ↦ by
      have h1 := hbounds (a, c)
      have h2 : L' ≤ ![k - 1, k, k] a := by
        fin_cases a <;> simp <;> omega
      exact ⟨le_min h1.1 h2, (min_le_left _ _).trans h1.2⟩
    have hlaw : ∀ (a : Fin 3) (c : Fin 2) (y : Vec d) (l : ℤ) (q : ℝ≥0∞),
        Measurable (fun ω ↦ foError (s / 8) σ y l (osaEta M L m k ω a c)) ∧
          eLpNorm (fun ω ↦ foError (s / 8) σ y l (osaEta M L m k ω a c)) q μ =
            eLpNorm (fun ω ↦ foError (s / 8) σ y l
              (coeffField M.nu (min (![m, L] c) (![k - 1, k, k] a)) ω).toFun) q μ := by
      intro a c y l q
      have hmeas := osa_measurable_foError M (min (![m, L] c) (![k - 1, k, k] a)) y l h8 hσ
      fin_cases a
      · exact ⟨hmeas, rfl⟩
      · exact ⟨hmeas, rfl⟩
      · exact ⟨hmeas.comp (measurable_osaNeg k),
          eLpNorm_comp_measurePreserving hmeas.aestronglyMeasurable
            (measurePreserving_osaNeg M k)⟩
    have h8h : (8 * h : ℝ) ≤ ce / γ := by
      rw [le_div_iff₀ hγ]
      linarith only [t1b, hce]
    obtain ⟨F1, F2, F3⟩ := osa_family (μ := μ) (ι := Fin 3 × Fin 2) (σ := σ) (B := Bm) hs0 hδ0
      (show 1 ≤ h by omega) (by exact_mod_cast hmL') X MV hbounds (η k)
      (fun p y l ↦ (hlaw p.1 p.2 y l 1).1) (fun p y l hy ↦ by
        rw [(hlaw p.1 p.2 y l _).2]
        exact (He γ M hM hrot ge h hh (8 * h) (by linarith only [hhr]) h8h L' _ l y
          (hrange l hy.1 (hy.2.1.trans (hbounds p).2))
          (hrange _ (hlev p.1 p.2).1 (hlev p.1 p.2).2)).1)
    have hcard : Fintype.card (Fin 3 × Fin 2) * 3 ^ ((d + 1) * (j + 3)) = Kn := by
      rw [hKn, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [hcard] at F2 F3
    have hN : (((j + 1) * h + 1 : ℕ) : ℝ) ≤ ((j : ℝ) + 2) * h := by
      push_cast
      linear_combination hhr
    have hςm : AEStronglyMeasurable (fun ω ↦ γ ^ (-(1 / 128) : ℝ) *
        foSigma s σ L' m X MV (η k ω)) μ := (F1.const_mul _).aestronglyMeasurable
    refine ⟨aestronglyMeasurable_const.add hςm, osa_eLpNorm_one_add (by norm_num) ?_, ?_⟩
    · have e : (fun ω ↦ γ ^ (-(1 / 128) : ℝ) * foSigma s σ L' m X MV (η k ω)) =
          γ ^ (-(1 / 128) : ℝ) • fun ω ↦ foSigma s σ L' m X MV (η k ω) := rfl
      have hg : 0 ≤ γ ^ (-(1 / 128) : ℝ) := Real.rpow_nonneg hγ.le _
      rw [e, eLpNorm_const_smul, Real.enorm_of_nonneg hg]
      refine (mul_le_mul' le_rfl F2).trans ?_
      rw [← ENNReal.ofReal_natCast ((j + 1) * h + 1), ← ENNReal.ofReal_natCast Kn,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul hg]
      refine ENNReal.ofReal_le_one.2 ?_
      have h12 : γ ^ (1 / 2 - 1 / 128 : ℝ) = γ ^ (-(1 / 128) : ℝ) * Real.sqrt γ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hγ]
        ring_nf
      have t := (le_div_iff₀ (by positivity :
        (0 : ℝ) < ((j : ℝ) + 2) * Kn * Ce * Real.sqrt 8)).1 t3
      rw [h12] at t
      refine le_trans ?_ t
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hN
        (mul_nonneg (Nat.cast_nonneg _) hBm0)) hg).trans_eq ?_
      rw [hBm']
      ring
    · refine F3.trans ?_
      rw [← ENNReal.ofReal_div_of_pos hδ0, ← ENNReal.ofReal_natCast ((j + 1) * h + 1),
        ← ENNReal.ofReal_natCast Kn, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ← ENNReal.ofReal_pow (div_nonneg hBm0 hδ0.le),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (Bm / δ) ^ (8 * h) ≤ γ ^ h * γ ^ h := by
        refine (pow_le_pow_left₀ (div_nonneg hBm0 hδ0.le) hBδ _).trans_eq ?_
        rw [← Real.rpow_mul_natCast hγ.le, ← pow_add, ← Real.rpow_natCast γ (h + h)]
        congr 1
        push_cast
        ring
      have h2 : (((j + 1) * h + 1 : ℕ) : ℝ) ≤ ((2 : ℝ) ^ (j + 2)) ^ h := by
        have h3 : (j + 1) * h + 1 ≤ 2 ^ ((j + 2) * h) := by
          refine le_trans ?_ (Nat.lt_two_pow_self).le
          rw [show (j + 2) * h = (j + 1) * h + h by ring]
          omega
        rw [← pow_mul]
        exact_mod_cast h3
      have h4 : ((2 : ℝ) ^ (j + 2)) ^ h * ((Kn : ℝ) ^ 8) ^ h * γ ^ h ≤ 1 := by
        rw [← mul_pow, ← mul_pow]
        refine pow_le_one₀ (by positivity) ?_
        have := mul_le_mul_of_nonneg_left gK
          (show (0 : ℝ) ≤ (2 : ℝ) ^ (j + 2) * (Kn : ℝ) ^ 8 by positivity)
        rwa [mul_inv_cancel₀ (by positivity)] at this
      rw [pow_mul (Kn : ℝ) 8 h]
      calc (((j + 1) * h + 1 : ℕ) : ℝ) * (((Kn : ℝ) ^ 8) ^ h * (Bm / δ) ^ (8 * h))
          ≤ ((2 : ℝ) ^ (j + 2)) ^ h * (((Kn : ℝ) ^ 8) ^ h * (γ ^ h * γ ^ h)) :=
            mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 (by positivity))
              (mul_nonneg (by positivity) (pow_nonneg (div_nonneg hBm0 hδ0.le) _))
              (by positivity)
        _ = (((2 : ℝ) ^ (j + 2)) ^ h * ((Kn : ℝ) ^ 8) ^ h * γ ^ h) * γ ^ h := by ring
        _ ≤ 1 * γ ^ h := mul_le_mul_of_nonneg_right h4 (pow_nonneg hγ.le _)
        _ = γ ^ h := one_mul _
  -- off the bad set, up to a null modification
  have hbad : ∀ (B : Set (ℤ → ShellField d)), μ B ≤ ENNReal.ofReal (γ ^ h) →
      ∀ (F : (ℤ → ShellField d) → ℝ) (A : ℝ), 0 ≤ A → eLpNorm F 4 μ ≤ ENNReal.ofReal A →
        μ (toMeasurable μ B) ^ (1 / 4 : ℝ) * eLpNorm (fun ω ↦ Cc * P * F ω) 4 μ ≤
          ENNReal.ofReal (Cc * A * γ ^ 2) := by
    intro B hB F A hA hF
    have e : (fun ω ↦ Cc * P * F ω) = (Cc * P) • F := rfl
    have hCP : 0 ≤ Cc * P := (mul_pos hCc hP0).le
    rw [measure_toMeasurable, e, eLpNorm_const_smul, Real.enorm_of_nonneg hCP]
    refine (mul_le_mul' (ENNReal.rpow_le_rpow hB (by norm_num))
      (mul_le_mul' le_rfl hF)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hγ.le _) (by norm_num),
      ← ENNReal.ofReal_mul hCP, ← ENNReal.ofReal_mul (Real.rpow_nonneg (pow_nonneg hγ.le _) _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hR8 : R ^ 8 * γ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left gR (pow_nonneg hR0.le 8)
      rwa [mul_inv_cancel₀ (pow_pos hR0 8).ne'] at this
    have h := osa_bad_arith hγ hγ1' hR8 h16
    rw [← hPR] at h
    refine le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left h
      (mul_nonneg hCc.le hA)).trans_eq (by ring))
  -- Step 1
  have hG0 : ∀ a c : Fin d, eLpNorm (fun ω ↦ osaG M hs i L' ω a c) 2 μ ≤
      ENNReal.ofReal (C₀ * γ * (h : ℝ) ^ 3) := by
    intro a c
    set η₀ := fun ω : ℤ → ShellField d ↦ (coeffField M.nu L' ω).toFun with hη₀
    have hflat : ∀ (x : Vec d) (l : ℤ), L' + (j * h : ℕ) - 6 ≤ l → l ≤ m →
        eLpNorm (fun ω ↦ foError (1 / 16) σ x l (η₀ ω)) 2 μ ≤
          ENNReal.ofReal (Cf * γ * (h : ℝ) ^ 2) := by
      intro x l hl1 hl2
      have hLl : L' < l := by omega
      have hq2 : (2 : ℝ) ≤ ce / γ := le_trans (by norm_num) hq16
      have h' := (He γ M hM hrot ge h hh 2 one_le_two hq2 L' L' l x (hrange l hLl.le hl2)
        (hrange L' le_rfl (hs.2.1.trans hs.2.2))).2 hLl
      rw [ENNReal.ofReal_ofNat] at h'
      refine h'.trans (ENNReal.ofReal_le_ofReal ?_)
      set u : ℝ := (l : ℝ) - L' with hu
      have hu0 : 0 ≤ u := by
        rw [hu, sub_nonneg]
        exact_mod_cast hLl.le
      have hu1 : u ≤ ((j : ℝ) + 1) * h := by
        have e : (l : ℤ) - L' ≤ ((j : ℤ) + 1) * h := by omega
        rw [hu]
        exact_mod_cast e
      have hu2 : (j : ℝ) * h - 6 ≤ u := by
        have e : (j : ℤ) * h - 6 ≤ l - L' := by
          have : ((j * h : ℕ) : ℤ) = (j : ℤ) * h := Nat.cast_mul j h
          omega
        rw [hu]
        exact_mod_cast e
      set cH : ℝ := (2 * Chom * Real.log 3)⁻¹ with hcH
      have hcH0 : 0 < cH := by
        have : 0 < Chom := by linarith only [hChom]
        positivity
      have hcHj : 1 / 2 ≤ κ * (cH * j) := by
        have h1 : Chom * Real.log 3 / κ ≤ j := by
          refine (Nat.le_ceil _).trans ?_
          exact_mod_cast (show ⌈Chom * Real.log 3 / κ⌉₊ ≤ j by omega)
        rw [div_le_iff₀ hκpos] at h1
        have hC : 0 < Chom := by linarith only [hChom]
        have e : κ * (cH * j) = j * κ / (2 * Chom * Real.log 3) := by
          rw [hcH]
          ring
        rw [e, le_div_iff₀ (by positivity)]
        linear_combination h1
      have hdecay : (3 : ℝ) ^ (-cH * u) ≤ (3 : ℝ) ^ (6 * cH) * Real.sqrt γ := by
        have h1 : (3 : ℝ) ^ (-cH * u) ≤ (3 : ℝ) ^ (6 * cH) * (3 : ℝ) ^ (-(h : ℝ) * (cH * j)) := by
          rw [← Real.rpow_add three_pos]
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have := mul_le_mul_of_nonneg_left hu2 hcH0.le
          linear_combination this
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _))
        rw [Real.rpow_mul (by norm_num)]
        refine (Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _)
          (AnomalousScaling.Range.three_rpow_neg_block_length_le hγ hγ1' hh)
          (mul_nonneg hcH0.le (Nat.cast_nonneg j))).trans ?_
        rw [← Real.rpow_mul hγ.le, Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_ge hγ hγ1' hcHj
      have hsh : 1 ≤ Real.sqrt h := Real.one_le_sqrt.2 (by linarith only [hhr])
      have h1 : Real.sqrt ((2 + u) * γ) ≤
          Real.sqrt ((j : ℝ) + 3) * Real.sqrt h * Real.sqrt γ := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ hγ.le)
        linarith only [hu1, hhr]
      have h2 : (1 + u) ^ (1 / 2 : ℝ) ≤ Real.sqrt ((j : ℝ) + 2) * Real.sqrt h := by
        rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        linarith only [hu1, hhr]
      have h3 : (1 + u) ^ (1 / 2 : ℝ) * (3 : ℝ) ^ (-cH * u) + Real.sqrt γ ≤
          (Real.sqrt ((j : ℝ) + 2) * (3 : ℝ) ^ (6 * cH) + 1) * Real.sqrt h * Real.sqrt γ := by
        have a1 := mul_le_mul h2 hdecay (Real.rpow_nonneg (by norm_num) _) (by positivity)
        have a2 : Real.sqrt γ ≤ Real.sqrt h * Real.sqrt γ :=
          le_mul_of_one_le_left hsγ.le hsh
        linear_combination a1 + a2
      have h4 := mul_le_mul (mul_le_mul_of_nonneg_left h1 hCe.le) h3
        (add_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith only [hu0]) _)
          (Real.rpow_nonneg (by norm_num) _)) hsγ.le) (by positivity)
      refine (add_le_add h4 le_rfl).trans ?_
      have hh2 : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh0.le
      have hγ2 : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ.le
      have e : Ce * (Real.sqrt ((j : ℝ) + 3) * Real.sqrt h * Real.sqrt γ) *
          ((Real.sqrt ((j : ℝ) + 2) * (3 : ℝ) ^ (6 * cH) + 1) * Real.sqrt h * Real.sqrt γ) =
          Ce * (Real.sqrt ((j : ℝ) + 3) * (Real.sqrt ((j : ℝ) + 2) * (3 : ℝ) ^ (6 * cH) + 1)) *
            γ * h := by
        linear_combination (Ce * Real.sqrt ((j : ℝ) + 3) *
          (Real.sqrt ((j : ℝ) + 2) * (3 : ℝ) ^ (6 * cH) + 1)) *
          (Real.sqrt γ * Real.sqrt γ * hh2 + (h : ℝ) * hγ2)
      rw [e, hCf, hcj]
      set w := Real.sqrt ((j : ℝ) + 3) * (Real.sqrt ((j : ℝ) + 2) * (3 : ℝ) ^ (6 * cH) + 1)
        with hw
      have hw0 : 0 ≤ w := by positivity
      have : 0 ≤ Ce * w * γ * h * ((h : ℝ) - 1) :=
        mul_nonneg (by positivity) (by linarith only [hhr])
      linear_combination this
    set Q : (ℤ → ShellField d) → ℝ := fun ω ↦ Cb *
      (foError (1 / 16) σ (latticePt n 0) m (η₀ ω) +
        foError (1 / 16) σ (latticePt n i.1.1) L (η₀ ω) +
        ∑ t ∈ Finset.Ioc (L - 6) (m - 2), foError (1 / 16) σ (latticePt n i.1.2) t (η₀ ω))
      with hQ
    have h16' : (0 : ℝ) < 1 / 16 := by norm_num
    have hQm : ∀ x l, AEStronglyMeasurable (fun ω ↦ foError (1 / 16) σ x l (η₀ ω)) μ :=
      fun x l ↦ hem L' l x _ h16'
    have hsumm : AEStronglyMeasurable (fun ω ↦ ∑ t ∈ Finset.Ioc (L - 6) (m - 2),
        foError (1 / 16) σ (latticePt n i.1.2) t (η₀ ω)) μ :=
      (Finset.measurable_fun_sum _ fun t _ ↦ osa_measurable_foError M L'
        (latticePt n i.1.2) t h16' hσ).aestronglyMeasurable
    have hQ2 : eLpNorm Q 2 μ ≤ ENNReal.ofReal (2 * Cb * Cf * γ * (h : ℝ) ^ 3) := by
      set Z : ℝ := Cf * γ * (h : ℝ) ^ 2 with hZ
      have hZ0 : 0 ≤ Z := by positivity
      have hsum : eLpNorm (fun ω ↦ ∑ t ∈ Finset.Ioc (L - 6) (m - 2),
          foError (1 / 16) σ (latticePt n i.1.2) t (η₀ ω)) 2 μ ≤
          ((h + 4 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Z := by
        have e : (fun ω ↦ ∑ t ∈ Finset.Ioc (L - 6) (m - 2),
            foError (1 / 16) σ (latticePt n i.1.2) t (η₀ ω)) =
            ∑ t ∈ Finset.Ioc (L - 6) (m - 2), fun ω ↦
              foError (1 / 16) σ (latticePt n i.1.2) t (η₀ ω) :=
          funext fun ω ↦ by rw [Finset.sum_apply]
        rw [e]
        refine (eLpNorm_sum_le one_le_two).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal Z) fun t ht ↦ ?_).trans ?_
        · obtain ⟨a1, a2⟩ := Finset.mem_Ioc.1 ht
          exact hflat _ t (by omega) (by omega)
        · rw [nsmul_eq_mul]
          refine mul_le_mul' (Nat.cast_le.2 ?_) le_rfl
          rw [Int.card_Ioc]
          omega
      have e : Q = Cb • ((fun ω ↦ foError (1 / 16) σ (latticePt n 0) m (η₀ ω)) +
          (fun ω ↦ foError (1 / 16) σ (latticePt n i.1.1) L (η₀ ω)) +
          fun ω ↦ ∑ t ∈ Finset.Ioc (L - 6) (m - 2),
            foError (1 / 16) σ (latticePt n i.1.2) t (η₀ ω)) := rfl
      rw [e, eLpNorm_const_smul, Real.enorm_of_nonneg hCb.le]
      have a1 := hflat (latticePt n 0) m (by omega) le_rfl
      have a2 := hflat (latticePt n i.1.1) L (by omega) hs.2.2
      refine (mul_le_mul' le_rfl ((eLpNorm_add_le one_le_two).trans (add_le_add
        ((eLpNorm_add_le one_le_two).trans (add_le_add a1 a2)) hsum))).trans ?_
      rw [← ENNReal.ofReal_natCast (h + 4), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_add hZ0 hZ0, ← ENNReal.ofReal_add (add_nonneg hZ0 hZ0)
          (mul_nonneg (Nat.cast_nonneg _) hZ0), ← ENNReal.ofReal_mul hCb.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ Cb * Z * ((h : ℝ) - 6) := mul_nonneg (mul_nonneg hCb.le hZ0)
        (by linarith only [hhr])
      rw [Nat.cast_add, Nat.cast_ofNat]
      have e2 : 2 * Cb * Cf * γ * (h : ℝ) ^ 3 = 2 * Cb * Z * h := by
        rw [hZ]
        ring
      rw [e2]
      linear_combination this
    have hQmeas : AEStronglyMeasurable Q μ :=
      (((hQm _ _).add (hQm _ _)).add hsumm).const_mul Cb
    have hfam1 := hfam (L' + 1) (by omega) (by omega)
    set B0 := {ω | ¬IsFoGood s σ L' δ X MV (η (L' + 1) ω)} with hB0
    have hae : ∀ᵐ ω ∂μ, (ω ∉ toMeasurable μ B0 → ‖osaG M hs i L' ω a c‖ ≤ Q ω) ∧
        ‖osaG M hs i L' ω a c‖ ≤ Cc * P * Φ L' ω := by
      refine Filter.Eventually.of_forall fun ω ↦ ⟨fun hω ↦ ?_, hcap L' ω a c⟩
      have hgood : IsFoGood s σ L' δ X MV (η (L' + 1) ω) := by
        by_contra hn
        exact hω (subset_toMeasurable μ B0 hn)
      refine Hb γ hγ hγ256 h hh (by omega) M n L' L m hmL hLL hs i σ hσ ω
        (fun p y l hy ↦ (hgood p y l hy).trans ?_) a c
      exact div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
    refine (osa_eLpNorm_split (hGem L' a c) hQmeas
      ((hΦ4 L' le_rfl (hs.2.1.trans hs.2.2)).1.const_mul _)
      (measurableSet_toMeasurable μ B0) hae).trans ?_
    have h12 : eLpNorm (Φ L') 4 μ ≤ ENNReal.ofReal 12 := by
      rw [ENNReal.ofReal_ofNat]
      exact (hΦ4 L' le_rfl (hs.2.1.trans hs.2.2)).2
    refine (add_le_add hQ2 (hbad B0 hfam1.2.2 (Φ L') 12 (by norm_num) h12)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hγh : γ ^ 2 ≤ γ * (h : ℝ) ^ 3 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hγ1'.trans (one_le_pow₀ (by linarith only [hhr]))) hγ.le
    have := mul_le_mul_of_nonneg_left hγh (show 0 ≤ 12 * Cc by positivity)
    rw [hC₀]
    linear_combination this
  -- Step 2
  have hΔ : ∀ k : ℤ, L' < k → k ≤ m → ∀ a c : Fin d,
      eLpNorm (fun ω ↦ (osaG M hs i k ω + osaG M hs i k (osaNeg k ω) -
          (2 : ℝ) • osaG M hs i (k - 1) ω) a c) 2 μ ≤
        ENNReal.ofReal (C₁ * γ * (h : ℝ) ^ 3) := by
    intro k hk1 hk2 a c
    obtain ⟨hWm, hW8, hμB⟩ := hfam k hk1 hk2
    set W := fun ω ↦ 1 + γ ^ (-(1 / 128) : ℝ) * foSigma s σ L' m X MV (η k ω) with hW
    set B := {ω | ¬IsFoGood s σ L' δ X MV (η k ω)} with hB
    set S : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ Root.shellSize M.gamma k
      (foNbhd k (cube (latticePt n (0 : Fin d → ℤ)) m)) (ω k) with hS
    set Z := fun ω ↦ (S ω).toReal with hZ
    have hSm : Measurable S :=
      (Root.measurable_shellSize _ _ _).comp (measurable_pi_apply k)
    have hZm : AEStronglyMeasurable Z μ := hSm.ennreal_toReal.aestronglyMeasurable
    have hZ8 : eLpNorm Z 8 μ ≤ ENNReal.ofReal (Cz * Real.sqrt h) := by
      have hmk : m - k ≤ ((j + 1 : ℕ) : ℤ) * h := by
        rw [Nat.cast_add_one, ← hmL']
        omega
      refine (eLpNorm_mono_enorm hZm fun ω ↦ ?_).trans
        (Hz M n m k h (by omega) hk2 hmk)
      rw [Real.enorm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    set A : ℝ := Cs * Ci ^ 2 * γ * (h : ℝ) ^ 2 with hA
    have hA0 : 0 ≤ A := by positivity
    set Q := fun ω ↦ A * (Z ω * Z ω * (W ω * W ω)) with hQ
    have hQmeas : AEStronglyMeasurable Q μ := ((hZm.mul hZm).mul (hWm.mul hWm)).const_mul A
    have hQ2 : eLpNorm Q 2 μ ≤ ENNReal.ofReal (4 * Cs * Ci ^ 2 * Cz ^ 2 * γ * (h : ℝ) ^ 3) := by
      have p1 : eLpNorm (fun ω ↦ Z ω * Z ω) 4 μ ≤
          ENNReal.ofReal (Cz * Real.sqrt h) * ENNReal.ofReal (Cz * Real.sqrt h) := by
        refine (osa_eLpNorm_mul 4 hZm hZm).trans ?_
        rw [show (2 : ℝ≥0∞) * 4 = 8 by norm_num]
        exact mul_le_mul' hZ8 hZ8
      have p2 : eLpNorm (fun ω ↦ W ω * W ω) 4 μ ≤ 4 := by
        refine (osa_eLpNorm_mul 4 hWm hWm).trans ?_
        rw [show (2 : ℝ≥0∞) * 4 = 8 by norm_num]
        exact (mul_le_mul' hW8 hW8).trans_eq (by norm_num)
      have p3 : eLpNorm (fun ω ↦ Z ω * Z ω * (W ω * W ω)) 2 μ ≤
          ENNReal.ofReal (Cz * Real.sqrt h) * ENNReal.ofReal (Cz * Real.sqrt h) * 4 := by
        refine (osa_eLpNorm_mul 2 (f := fun ω ↦ Z ω * Z ω) (g := fun ω ↦ W ω * W ω)
          (hZm.mul hZm) (hWm.mul hWm)).trans ?_
        rw [show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
        exact mul_le_mul' p1 p2
      have e : Q = A • fun ω ↦ Z ω * Z ω * (W ω * W ω) := rfl
      rw [e, eLpNorm_const_smul, Real.enorm_of_nonneg hA0]
      refine (mul_le_mul' le_rfl p3).trans ?_
      have hCz0 : 0 ≤ Cz * Real.sqrt h := mul_nonneg hCz.le (Real.sqrt_nonneg _)
      rw [← ENNReal.ofReal_mul hCz0, ← ENNReal.ofReal_ofNat 4,
        ← ENNReal.ofReal_mul (mul_nonneg hCz0 hCz0), ← ENNReal.ofReal_mul hA0]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hh2 : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh0.le
      rw [hA]
      linear_combination (4 * Cs * Ci ^ 2 * Cz ^ 2 * γ * (h : ℝ) ^ 2) * hh2
    set F := fun ω ↦ Φ k ω + Φ k (osaNeg k ω) + 2 * Φ (k - 1) ω with hF
    have hk0 : L' ≤ k - 1 := by omega
    have hk0' : k - 1 ≤ m := by omega
    have hmp := measurePreserving_osaNeg M k
    have hΦk := hΦ4 k hk1.le hk2
    have hΦk0 := hΦ4 (k - 1) hk0 hk0'
    have hΦn : AEStronglyMeasurable (fun ω ↦ Φ k (osaNeg k ω)) μ :=
      hΦk.1.comp_measurePreserving hmp
    have hFm : AEStronglyMeasurable F μ := (hΦk.1.add hΦn).add (hΦk0.1.const_mul 2)
    have hF4 : eLpNorm F 4 μ ≤ ENNReal.ofReal 48 := by
      have h1 : eLpNorm (fun ω ↦ Φ k (osaNeg k ω)) 4 μ ≤ 12 :=
        (eLpNorm_comp_measurePreserving hΦk.1 hmp).le.trans hΦk.2
      have h2 : eLpNorm (fun ω ↦ 2 * Φ (k - 1) ω) 4 μ ≤ 24 := by
        have e : (fun ω ↦ 2 * Φ (k - 1) ω) = (2 : ℝ) • Φ (k - 1) := rfl
        rw [e, eLpNorm_const_smul, Real.enorm_of_nonneg zero_le_two, ENNReal.ofReal_ofNat]
        exact (mul_le_mul' le_rfl hΦk0.2).trans_eq (by norm_num)
      have e : F = Φ k + (fun ω ↦ Φ k (osaNeg k ω)) + fun ω ↦ 2 * Φ (k - 1) ω := rfl
      rw [e, ENNReal.ofReal_ofNat]
      refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add ((eLpNorm_add_le
        (by norm_num)).trans (add_le_add hΦk.2 h1)) h2).trans_eq (by norm_num))
    set Δ := fun ω ↦ (osaG M hs i k ω + osaG M hs i k (osaNeg k ω) -
      (2 : ℝ) • osaG M hs i (k - 1) ω) a c with hΔdef
    have hΔm : AEStronglyMeasurable Δ μ :=
      ((hGem k a c).add ((hGem k a c).comp_measurePreserving hmp)).sub
        ((hGem (k - 1) a c).const_mul 2)
    have hae : ∀ᵐ ω ∂μ, (ω ∉ toMeasurable μ B → ‖Δ ω‖ ≤ Q ω) ∧ ‖Δ ω‖ ≤ Cc * P * F ω := by
      filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
      refine ⟨fun hωB ↦ ?_, ?_⟩
      · have hgood : IsFoGood s σ L' δ X MV (η k ω) := by
          by_contra hn
          exact hωB (subset_toMeasurable μ B hn)
        have h2 := Hs γ hγ hγ256 h hh (by omega) M n L' L m hmL hLL hs i σ hσ k hk1 hk2 ω hω
          (fun p y l hy ↦ (hgood p y l hy).trans
            (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity))) a c
        refine h2.trans ?_
        have hfin : S ω ≠ ⊤ := by
          have h0 := AnomalousScaling.TwoLevel.chain_shellSize_ne_top k (ω k)
            (S := foNbhd k (cube (latticePt n (0 : Fin d → ℤ)) m))
            ((compare_cube_domain _ _).1.isBoundedDomain.isBounded.add
              (Bornology.IsBounded.pi fun _ ↦ Metric.isBounded_Ioo _ _))
          unfold Root.shellSize at h0
          rw [zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at h0
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h0
        have habs : |k - L'| ≤ ((j + 1 : ℕ) : ℤ) * h := hrange k hk1.le hk2
        have hin := (Hi M hM.2.1 (hMγ ▸ gi) h (by rw [hMγ]; exact hh) L' k habs).2.2.2
          (foNbhd k (cube (latticePt n (0 : Fin d → ℤ)) m)) (ω k)
        have hin' : σ⁻¹ * osaS n m k ω ≤ Ci * Real.sqrt γ * Z ω := by
          have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hin
          rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (inv_nonneg.2 hσ.le),
            ENNReal.toReal_ofReal (mul_nonneg hCi.le (Real.sqrt_nonneg _))] at h
          exact h.trans_eq (by rw [hMγ])
        have h0 : 0 ≤ σ⁻¹ * osaS n m k ω :=
          mul_nonneg (inv_nonneg.2 hσ.le) ENNReal.toReal_nonneg
        have h3 := pow_le_pow_left₀ h0 hin' 2
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3 hCs.le) (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
        have hγ2 : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
        rw [hQ, hA]
        change Cs * (Ci * Real.sqrt γ * Z ω) ^ 2 * (h : ℝ) ^ 2 * W ω ^ 2 = _
        rw [mul_pow, mul_pow, hγ2]
        ring
      · have e : Δ ω = osaG M hs i k ω a c + osaG M hs i k (osaNeg k ω) a c -
            2 * osaG M hs i (k - 1) ω a c := rfl
        have h1 := hcap k ω a c
        have h2 := hcap k (osaNeg k ω) a c
        have h3 := hcap (k - 1) ω a c
        rw [e]
        refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
        rw [norm_mul, Real.norm_two, hF]
        linear_combination h1 + h2 + 2 * h3
    refine (osa_eLpNorm_split hΔm hQmeas (hFm.const_mul _) (measurableSet_toMeasurable μ B)
      hae).trans ?_
    refine (add_le_add hQ2 (hbad B hμB F 48 (by norm_num) hF4)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hγh : γ ^ 2 ≤ γ * (h : ℝ) ^ 3 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hγ1'.trans (one_le_pow₀ (by linarith only [hhr]))) hγ.le
    have := mul_le_mul_of_nonneg_left hγh (show 0 ≤ 48 * Cc by positivity)
    rw [hC₁]
    linear_combination this
  -- the completed probability space
  set ν := completedLaw M with hν
  have htrim : ν.trim (pi_le_completedSigma M) = μ := Measure.ext fun t ht ↦ by
    rw [trim_measurableSet_eq _ ht]
    rfl
  have hint : ∀ k : ℤ, L' ≤ k → k ≤ m → Integrable (osaG M hs i k) ν := fun k a1 a2 ↦
    integrable_of_integrable_trim (pi_le_completedSigma M) (htrim.symm ▸ hGint k a1 a2)
  have hnorm : ∀ f : (ℤ → ShellField d) → ℝ, AEStronglyMeasurable f μ →
      eLpNorm f 2 ν = eLpNorm f 2 μ := by
    rintro f ⟨g, hg, h1⟩
    have h2 : f =ᵐ[ν] g := ae_iff.2 (ae_iff.1 h1)
    rw [eLpNorm_congr_ae h2, eLpNorm_congr_ae h1,
      ← eLpNorm_trim (pi_le_completedSigma M) hg, htrim]
  have hLm : L' ≤ m := hs.2.1.trans hs.2.2
  refine ⟨?_, ?_⟩
  · have h1 : osaG M hs i m =ᵐ[μ] coarseSlope M hs i := osaG_top_ae M hs i
    have h2 : osaG M hs i m =ᵐ[ν] coarseSlope M hs i := ae_iff.2 (ae_iff.1 h1)
    exact (hint m hLm le_rfl).congr h2
  change eLpNorm (fun ω ↦ matrixOperatorNorm (condSlope M hs i ω)) 2 ν ≤ _
  have hsign := fo_sign M hs i fun k hk ↦
    hint k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
  have hcond : StronglyMeasurable[completedSigma M] (condSlope M hs i) :=
    stronglyMeasurable_condExp.mono (AnomalousScaling.Root.sigmaLE_le_completedSigma M _ _)
  have hentry : ∀ a c : Fin d,
      StronglyMeasurable[completedSigma M] (fun ω ↦ condSlope M hs i ω a c) ∧
      eLpNorm (fun ω ↦ condSlope M hs i ω a c) 2 ν ≤
        ENNReal.ofReal ((C₀ + ((j : ℝ) + 1) * C₁) * γ * (h : ℝ) ^ 4) := by
    intro a c
    set ℓ : Mat d →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ a c).toContinuousLinearMap with hℓ
    refine ⟨ℓ.continuous.comp_stronglyMeasurable hcond, ?_⟩
    set Δ : ℤ → (ℤ → ShellField d) → Mat d := fun k ω ↦ osaG M hs i k ω +
      osaG M hs i k (osaNeg k ω) - (2 : ℝ) • osaG M hs i (k - 1) ω with hΔdef
    have hΔint : ∀ k ∈ Finset.Ioc L' m, Integrable (Δ k) ν := by
      intro k hk
      obtain ⟨a1, a2⟩ := Finset.mem_Ioc.1 hk
      have h1 := hGint k a1.le a2
      have h2 : Integrable (fun ω ↦ osaG M hs i k (osaNeg k ω)) μ :=
        (measurePreserving_osaNeg M k).integrable_comp_of_integrable h1
      have hμint : Integrable (Δ k) μ :=
        (h1.add h2).sub ((hGint (k - 1) (by omega) (by omega)).smul (2 : ℝ))
      exact integrable_of_integrable_trim (pi_le_completedSigma M) (htrim.symm ▸ hμint)
    have hcomm : ∀ᵐ ω ∂ν, ∀ k ∈ Finset.Ioc L' m,
        (ν[Δ k | sigmaLE M L' Set.univ] ω) a c =
          ν[fun ω' ↦ Δ k ω' a c | sigmaLE M L' Set.univ] ω := by
      refine (Finset.eventually_all _).2 fun k hk ↦ ?_
      exact ℓ.comp_condExp_comm (hΔint k hk)
    have he : (fun ω ↦ condSlope M hs i ω a c) =ᵐ[ν]
        (fun ω ↦ osaG M hs i L' ω a c) + (1 / 2 : ℝ) •
          ∑ k ∈ Finset.Ioc L' m, ν[fun ω' ↦ Δ k ω' a c | sigmaLE M L' Set.univ] := by
      filter_upwards [hsign, hcomm] with ω h1 h2
      rw [h1, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply]
      exact congrArg _ (congrArg _ (Finset.sum_congr rfl h2))
    rw [eLpNorm_congr_ae he]
    refine (eLpNorm_add_le one_le_two).trans ?_
    rw [eLpNorm_const_smul, hnorm _ (hGem L' a c)]
    have hsum : eLpNorm (∑ k ∈ Finset.Ioc L' m,
        ν[fun ω' ↦ Δ k ω' a c | sigmaLE M L' Set.univ]) 2 ν ≤
        (((j + 1) * h : ℕ) : ℝ≥0∞) * ENNReal.ofReal (C₁ * γ * (h : ℝ) ^ 3) := by
      refine (eLpNorm_sum_le one_le_two).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (C₁ * γ * (h : ℝ) ^ 3))
        fun k hk ↦ ?_).trans_eq ?_
      · obtain ⟨a1, a2⟩ := Finset.mem_Ioc.1 hk
        have hΔm : AEStronglyMeasurable (fun ω ↦ Δ k ω a c) μ :=
          ((hGem k a c).add ((hGem k a c).comp_measurePreserving
            (measurePreserving_osaNeg M k))).sub ((hGem (k - 1) a c).const_mul 2)
        exact (eLpNorm_condExp_le_eLpNorm _ one_le_two).trans
          ((hnorm _ hΔm).le.trans (hΔ k a1 a2 a c))
      · have hcard : (Finset.Ioc L' m).card = (j + 1) * h := by
          have h5 : (((j + 1) * h : ℕ) : ℤ) = m - L' := by
            rw [hmL']
            push_cast
            rfl
          rw [Int.card_Ioc]
          omega
        rw [nsmul_eq_mul, hcard]
    have hhalf : ‖(1 / 2 : ℝ)‖ₑ ≤ 1 := by
      rw [Real.enorm_of_nonneg (by norm_num)]
      exact ENNReal.ofReal_le_one.2 (by norm_num)
    refine (add_le_add (hG0 a c) ((mul_le_mul' hhalf hsum).trans_eq (one_mul _))).trans ?_
    have hC₁0 : 0 ≤ C₁ := by positivity
    have hC₀0 : 0 ≤ C₀ := by positivity
    rw [← ENNReal.ofReal_natCast ((j + 1) * h), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ C₀ * γ * (h : ℝ) ^ 3 * ((h : ℝ) - 1) :=
      mul_nonneg (by positivity) (by linarith only [hhr])
    rw [Nat.cast_mul, Nat.cast_add_one]
    linear_combination this
  have hsum : eLpNorm (fun ω ↦ matrixOperatorNorm (condSlope M hs i ω)) 2 ν ≤
      ∑ p : Fin d × Fin d, eLpNorm (fun ω ↦ condSlope M hs i ω p.1 p.2) 2 ν := by
    have hmop : StronglyMeasurable[completedSigma M]
        (fun ω ↦ matrixOperatorNorm (condSlope M hs i ω)) :=
      ShellField.continuous_matrixOperatorNorm.comp_stronglyMeasurable hcond
    refine (eLpNorm_mono_real hmop.aestronglyMeasurable (g := ∑ p : Fin d × Fin d,
      fun ω ↦ ‖condSlope M hs i ω p.1 p.2‖) fun ω ↦ ?_).trans ((eLpNorm_sum_le
        one_le_two).trans (Finset.sum_le_sum fun p _ ↦ (eLpNorm_norm _ (hentry _ _).1.aestronglyMeasurable).le))
    rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _), Finset.sum_apply]
    exact Algsuperdiff.Section3.Provider.Stream.matrixOperatorNorm_le_sum_univ_abs_entry _
  refine hsum.trans ((Finset.sum_le_card_nsmul _ _ _ fun p _ ↦ (hentry p.1 p.2).2).trans ?_)
  have hHr : ((blockLength κ γ : ℤ) : ℝ) = (h : ℝ) := by
    rw [← hh, Int.cast_natCast]
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hHr]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by
    rw [Nat.cast_mul]
    ring))

end AnomalousScaling.FirstOrder
