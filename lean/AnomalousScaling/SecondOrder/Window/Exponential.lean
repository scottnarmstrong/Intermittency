module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.laggedFactor
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.pairIndex
import AnomalousScaling.Ext.Fresh.Field
import AnomalousScaling.Ext.Second.Range
import AnomalousScaling.Frozen.block_independence
import AnomalousScaling.Common.SubGaussian.Lemma
import AnomalousScaling.Proof.Recurrence.Parameters

/-!
# Exponential moments used in the window estimates

AZ (e.so.exp), including the smaller orders in the following sentence, in the range `𝓡₁` of *The
multifractal structure* (`p ≥ 1`); the order-two statement is derived from it.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- Uniform joint bound on the two exponential moments in (e.so.exp), in the range `𝓡₁` of
*The multifractal structure*. -/
theorem window_exponential_moments_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (κ : ℝ) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∀ D : ℕ, let qstar : ℝ := 16 * ((D : ℝ) + 3)
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
    L = residueScale n (blockLength κ M.gamma) r (b - 1) →
    L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
    ∀ (l : ℤ) (x : Vec d) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
    ∀ (G : Set (Vec d)) (hG : MeasurableSet G ∧ G ⊆ cube x l ∧ 0 < volume G),
    ∀ t ∈ Set.Icc (0 : ℝ) (256 * qstar * p),
      (∫⁻ ω, ENNReal.ofReal (Real.exp (t *
        (matrixOperatorNorm (laggedFactor M hs i ω - 1) +
          matrixOperatorNorm (blockFresh M hs i ω)))) ∂M.P.toMeasure) +
      (∫⁻ ω, ENNReal.ofReal (Real.exp (t *
        matrixOperatorNorm (freshMatrix M x l g G hG ω))) ∂M.P.toMeasure) ≤ ENNReal.ofReal C := by
  obtain ⟨JB, hB⟩ := block_independence d hd cstar hcstar κ hκ
  obtain ⟨JF, hF⟩ := fresh_field_of_one_le d hd cstar hcstar κ hκ
  refine ⟨max JB JF, ?_⟩
  intro J j J₀ hJ hj hJ₀ D qstar
  obtain ⟨-, b₀, δB, A, _, hb₀, hb₁, hδB, -, hA, _, hB⟩ :=
    hB J j J₀ ((le_max_left _ _).trans hJ) hj hJ₀
  obtain ⟨F, f₀, hF₁, hf₀, hf₁, hF⟩ :=
    hF J j J₀ ((le_max_right _ _).trans hJ) hj hJ₀
  have hq : 1 ≤ qstar := by dsimp [qstar]; linarith only [Nat.cast_nonneg (α := ℝ) D]
  let K := 256 * qstar ^ 2 * ((j : ℝ) + 1)
  have hK : 0 < K := by dsimp [K]; positivity
  let c₀ := min f₀ (Real.sqrt (b₀ / K))
  have hc₀ : 0 < c₀ := lt_min hf₀ (Real.sqrt_pos.2 (div_pos hb₀ hK))
  let C := A + 2 * Real.exp ((256 * qstar * F) ^ 2 * J₀ / 2)
  refine ⟨C, c₀, hA.trans (le_add_of_nonneg_right (by positivity)),
    ⟨hc₀, (min_le_left _ _).trans hf₁⟩, ?_⟩
  intro c hc
  have hcf := hc.2.trans (min_le_left f₀ (Real.sqrt (b₀ / K)))
  obtain ⟨δF, hδF, hδFmax, hF⟩ := hF c hc.1 hcf
  refine ⟨min δB δF, ⟨lt_min hδB hδF, (min_le_right _ _).trans hδFmax⟩, ?_⟩
  intro γ p hr M hM hR n e e' he he' r b hb hmono m L L' hm hL hL' hs i l x g hg hgmax G hG t ht
  have hrF : (γ, p) ∈ pressureRange κ c δF :=
    ⟨hr.1, hr.2.1.trans (min_le_right _ _), hr.2.2⟩
  obtain ⟨hh, hh4, hrange, -, -, -⟩ :=
    Second.pressure_blockLength_range hκ.1 hc.1 (hcf.trans hf₁) hδFmax hrF
  have hb₀' : K * c ^ 2 ≤ b₀ := by
    have hc' : c ≤ Real.sqrt (b₀ / K) := hc.2.trans (min_le_right _ _)
    have hsq := pow_le_pow_left₀ hc.1.le hc' 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    exact (le_div_iff₀' hK).mp hsq
  have hγ : 0 < γ := hr.1
  have hp : 1 ≤ p := hr.2.2.1
  have hblock : (16 * qstar * p) ^ 2 * γ * (j + 1) * blockLength κ γ ≤ b₀ := by
    have hhR : (blockLength κ γ : ℝ) = ((blockLength κ γ).toNat : ℝ) := by
      exact_mod_cast hh.symm
    rw [hhR]
    calc
      _ = K * (p ^ 2 * γ * ((blockLength κ γ).toNat : ℝ)) := by dsimp [K]; ring
      _ ≤ K * c ^ 2 := mul_le_mul_of_nonneg_left hrange hK.le
      _ ≤ _ := hb₀'
  have hLm : L' < m := by
    have hhpos : 0 < blockLength κ M.gamma := by rw [hM.1, ← hh]; omega
    rw [hm, hL', residueScale, residueScale, add_lt_add_iff_left]
    exact mul_lt_mul_of_pos_right (by omega) hhpos
  have hfirst := (hB γ hr.1 (hr.2.1.trans (min_le_left _ _))
    (hrF.2.1.trans hδFmax) (16 * qstar * p) (by nlinarith only [hq, hp]) hblock
    M hM hR n r b hb m L L' hm hL hL' hs i m hLm le_rfl).2.2.2.2
  have hfirst' :
      (∫⁻ ω, ENNReal.ofReal (Real.exp (t *
        (matrixOperatorNorm (laggedFactor M hs i ω - 1) +
          matrixOperatorNorm (blockFresh M hs i ω)))) ∂M.P.toMeasure) ≤ ENNReal.ofReal A := by
    refine (lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans hfirst
    have hn : 0 ≤ matrixOperatorNorm (laggedFactor M hs i ω - 1) +
        matrixOperatorNorm (blockFresh M hs i ω) :=
      add_nonneg (matrixOperatorNorm_nonneg _) (matrixOperatorNorm_nonneg _)
    have ht' : t ≤ 16 * (16 * qstar * p) := by linarith only [ht.2]
    exact (mul_le_mul_of_nonneg_right ht' hn).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (matrixOperatorNorm_nonneg _))
        (ht.1.trans ht'))
  have hpsi := ((hF γ p hrF M hM hR l x g hg hgmax).1 G hG).2.2
  have hfresh := SubGaussian.lintegral_exp_mul_norm_le
    (mul_nonneg (zero_le_one.trans hF₁) (Real.sqrt_nonneg _)) hpsi t
  simp_rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)] at hfresh
  have hgr : (g : ℝ) ≤ (J₀ : ℝ) * ((blockLength κ γ).toNat : ℝ) := by
    rw [← hh] at hgmax
    exact_mod_cast hgmax
  have hpg : p ^ 2 * γ * (g : ℝ) ≤ J₀ := calc
    _ ≤ p ^ 2 * γ * ((J₀ : ℝ) * ((blockLength κ γ).toNat : ℝ)) :=
      mul_le_mul_of_nonneg_left hgr (by positivity)
    _ = J₀ * (p ^ 2 * γ * ((blockLength κ γ).toNat : ℝ)) := by ring
    _ ≤ J₀ * c ^ 2 := mul_le_mul_of_nonneg_left hrange (Nat.cast_nonneg _)
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hc.1.le (hcf.trans hf₁))
  have harg : t ^ 2 * (F * Real.sqrt (γ * g)) ^ 2 / 2 ≤
      (256 * qstar * F) ^ 2 * J₀ / 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    calc
      _ ≤ (256 * qstar * p) ^ 2 * (F ^ 2 * (γ * g)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2) (by positivity)
      _ = (256 * qstar * F) ^ 2 * (p ^ 2 * γ * g) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpg (sq_nonneg _)
  rw [show ENNReal.ofReal C = ENNReal.ofReal A +
    ENNReal.ofReal (2 * Real.exp ((256 * qstar * F) ^ 2 * J₀ / 2)) from
    ENNReal.ofReal_add (zero_le_one.trans hA) (by positivity)]
  exact add_le_add hfirst' (hfresh.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 harg) (by norm_num))))

/-- Uniform joint bound on the two exponential moments in (e.so.exp). -/
theorem window_exponential_moments (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (κ : ℝ) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∀ D : ℕ, let qstar : ℝ := 16 * ((D : ℝ) + 3)
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
    L = residueScale n (blockLength κ M.gamma) r (b - 1) →
    L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
    ∀ (l : ℤ) (x : Vec d) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
    ∀ (G : Set (Vec d)) (hG : MeasurableSet G ∧ G ⊆ cube x l ∧ 0 < volume G),
    ∀ t ∈ Set.Icc (0 : ℝ) (256 * qstar * p),
      (∫⁻ ω, ENNReal.ofReal (Real.exp (t *
        (matrixOperatorNorm (laggedFactor M hs i ω - 1) +
          matrixOperatorNorm (blockFresh M hs i ω)))) ∂M.P.toMeasure) +
      (∫⁻ ω, ENNReal.ofReal (Real.exp (t *
        matrixOperatorNorm (freshMatrix M x l g G hG ω))) ∂M.P.toMeasure) ≤ ENNReal.ofReal C := by
  have H := window_exponential_moments_of_one_le d hd cstar hcstar κ hκ
  revert H
  gcongr
  exact admissibleRange_subset_pressureRange _ _ _

end AnomalousScaling.SecondOrder
