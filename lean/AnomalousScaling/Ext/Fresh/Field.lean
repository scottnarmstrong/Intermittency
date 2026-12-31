module

public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Frozen.Defs.freshMatrix
public import AnomalousScaling.Frozen.Defs.freshC
public import AnomalousScaling.Frozen.Defs.sideCube
public import AnomalousScaling.Common.SubGaussian.Basic
import AnomalousScaling.Frozen.fresh_field
import AnomalousScaling.Fresh.Fresh.BlockEstimates
import AnomalousScaling.Fresh.Fresh.MatrixMoment
import AnomalousScaling.Fresh.Fresh.Ratio
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Proof.Recurrence.Parameters

/-! # The fresh field in the pressure range

*The multifractal structure*, §6.1 extends AZ Theorem 3.7(c) to orders at least one. The geometry,
covariance and clock are those of AZ Theorem 3.7.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

open AnomalousScaling.Fresh

/-- AZ Theorem 3.7 with the pressure range of *The multifractal structure*. -/
theorem fresh_field_of_one_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (l : ℤ) (x : Vec d) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ J₀ * blockLength κ γ →
      (∀ (D : Set (Vec d)) (hD : MeasurableSet D ∧ D ⊆ cube x l ∧ 0 < volume D),
        Measurable[sigmaIoc M (l - g) l] (freshMatrix M x l g D hD) ∧
        Measure.map (fun ω ↦ -freshMatrix M x l g D hD ω) M.P.toMeasure =
          Measure.map (freshMatrix M x l g D hD) M.P.toMeasure ∧
        SubGaussian.psi2Norm (fun ω ↦ Book.Ch02.matrixOperatorNorm (freshMatrix M x l g D hD ω))
          M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (γ * g))) ∧
      ∀ (y : Vec d) (s : ℝ), 0 < s → s ≤ (3 : ℝ) ^ (l - g) → sideCube y s ⊆ cube x (l - 2) →
      ∀ hQ : MeasurableSet (sideCube y s) ∧ sideCube y s ⊆ cube x l ∧ 0 < volume (sideCube y s),
        (∀ i₁ i₂ i₃ i₄ : Fin d, |∫ ω, freshMatrix M x l g _ hQ ω i₁ i₂ *
            freshMatrix M x l g _ hQ ω i₃ i₄ ∂M.P.toMeasure -
          tau M.nu γ cstar (l - g) g * freshC d i₁ i₂ i₃ i₄| ≤ C * γ) ∧
        ∀ ζ : Vec d, |∫ ω, Book.Ch02.vecNorm (matVecMul (matTranspose
            (1 + freshMatrix M x l g _ hQ ω)) ζ) ^ p ∂M.P.toMeasure -
          Real.exp (growthExponent d p * tau M.nu γ cstar (l - g) g) * Book.Ch02.vecNorm ζ ^ p| ≤
          C * p ^ 2 * γ * Book.Ch02.vecNorm ζ ^ p := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨J₁, hfresh⟩ := fresh_field d hd cstar hcstar κ hκ
  obtain ⟨Cv, hCv, hmom⟩ := exists_abs_freshMatrix_moment_sub_exp_le_of_one_le d hd
  refine ⟨J₁, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨Cf, cf, hCf, hcf, hcf₁, hfield⟩ := hfresh J j J₀ hJ hj hJ₀
  obtain ⟨B, γr, hB, hγr, hshell⟩ := exists_freshMatrix_shell_ratio d (B := J₀) hcstar.1
  let cap := (B * Real.sqrt ((J₀ : ℝ) + 1))⁻¹
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hcap : 0 < cap := inv_pos.mpr (by positivity)
  let C₁ := Cv * (B ^ 3 * (J₀ : ℝ) ^ 2 + B ^ 2) + Real.exp 4 * (d : ℝ) ^ 4 * Cf
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hCf₀ : 0 ≤ Cf := zero_le_one.trans hCf
  refine ⟨Cf + C₁, min cf cap, by linarith, lt_min hcf hcap,
    (min_le_left _ _).trans hcf₁, fun c hc hc₀ ↦ ?_⟩
  have hc' : c ≤ cf := hc₀.trans (min_le_left _ _)
  obtain ⟨γf, hγf, hγfmax, hfield⟩ := hfield c hc hc'
  obtain ⟨γh, hγh, _, hheight⟩ := Range.exists_block_length_threshold hκ.1
    1 (a := 1 / 2) (by norm_num) 2 (lt_min one_pos (half_pos hc))
  refine ⟨min γf (min γh γr), lt_min hγf (lt_min hγh hγr),
    (min_le_left _ _).trans hγfmax, ?_⟩
  intro γ p hr M hM hR l x g hg₁ hg
  obtain ⟨hγ, hγle, hp, hpmax⟩ := hr
  have hγf' := hγle.trans (min_le_left γf (min γh γr))
  have hγh' := hγle.trans ((min_le_right γf _).trans (min_le_left γh γr))
  have hγr' := hγle.trans ((min_le_right γf _).trans (min_le_right γh γr))
  let h := (blockLength κ γ).toNat
  have hh : (h : ℤ) = blockLength κ γ := Int.toNat_of_nonneg
    (Int.ceil_nonneg (mul_nonneg (by linarith only [hκ.1]) (abs_nonneg _)))
  have hhR : (blockLength κ γ : ℝ) = h := by exact_mod_cast hh.symm
  obtain ⟨hh₁, hheight⟩ := hheight γ hγ hγh' h hh
  have hγhsmall : Real.sqrt γ * (h : ℝ) ^ 2 ≤ min 1 (c / 2) := by
    simpa only [Real.sqrt_eq_rpow, Real.rpow_ofNat] using hheight
  have h2 : (2 : ℝ) ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) := by
    have hpos : 0 < γ * (h : ℝ) := mul_pos hγ (zero_lt_one.trans_le hh₁)
    rw [hhR, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.mpr hpos)]
    have hs : Real.sqrt (γ * h) ≤ c / 2 := by
      rw [Real.sqrt_mul hγ.le]
      exact (mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_self_iff.2 (Or.inr hh₁)).trans (le_self_pow₀ hh₁ two_ne_zero))
        (Real.sqrt_nonneg _)).trans (hγhsmall.trans (min_le_right _ _))
    linarith only [hs]
  let q := max p 2
  have hq : 2 ≤ q := le_max_right _ _
  have hpq : p ≤ q := le_max_left _ _
  have hqrange : (γ, q) ∈ admissibleRange κ c γf :=
    ⟨hγ, hγf', hq, max_le hpmax h2⟩
  obtain ⟨_, _, hqsmall, _, _, _⟩ :=
    Proof.recurrence_blockLength_range hκ.1 hc (hc'.trans hcf₁) hγfmax hqrange
  have hg' : g ≤ J₀ * h := by
    rw [← hh, ← Nat.cast_mul] at hg
    exact_mod_cast hg
  obtain ⟨hsmallq, hgγ⟩ := fresh_smallness hγ hq hB hc hc₀ (min_le_right _ _) hg' hqsmall
  have hsmall : p ^ 2 * (g * (B * Real.sqrt γ) ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hp]) hpq 2)
      (by positivity)).trans hsmallq
  have hγg : γ * g ≤ (J₀ : ℝ) := hgγ.trans (by
    exact (by norm_num : (1 / 4 : ℝ) ≤ 1).trans
      (by exact_mod_cast (show 1 ≤ J₀ by omega)))
  obtain ⟨ha, hb⟩ := hfield γ q hqrange M hM hR l x g hg₁ hg
  have hC : Cf ≤ Cf + C₁ := le_add_of_nonneg_right hC₁
  refine ⟨fun D hD ↦ ⟨(ha D hD).1, (ha D hD).2.1, (ha D hD).2.2.trans ?_⟩,
    fun y s hs hside hinner hQ ↦ ?_⟩
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
  obtain ⟨hcov, _⟩ := hb y s hs hside hinner hQ
  refine ⟨fun i j m n ↦ (hcov i j m n).trans (mul_le_mul_of_nonneg_right hC hγ.le),
    fun ζ ↦ ?_⟩
  have hbase : q ^ 2 * (γ * g) ≤ 1 := by
    rw [mul_pow, Real.sq_sqrt hγ.le] at hsmallq
    have h := le_mul_of_one_le_left (show 0 ≤ q ^ 2 * (γ * (g : ℝ)) by positivity)
      (one_le_pow₀ (n := 2) hB)
    linarith only [h, hsmallq,
      show B ^ 2 * (q ^ 2 * (γ * (g : ℝ))) = q ^ 2 * (g * (B ^ 2 * γ)) by ring]
  have hA : growthExponent d p ≤ growthExponent d q := by
    unfold growthExponent
    gcongr
  have hτ : growthExponent d p * tau M.nu γ cstar (l - g) g ≤ 1 :=
    (mul_le_mul_of_nonneg_right hA (Proof.recurrence_tau_nonneg _ _ _ hγ hcstar.1 _ _)).trans
      (fresh_growth_mul_tau_le_one hd hγ hcstar.1 hq _ _ hbase)
  have hm := hmom M x l g (sideCube y s) hQ hp
    (mul_nonneg hB₀.le (Real.sqrt_nonneg _)) (mul_nonneg hCf₀ hγ.le)
    (fun k hk ↦ (hshell γ hγ hγr' M hM l g hγg k hk).2 x _ hQ.1 hQ.2.1 hQ.2.2)
    hsmall hτ hcov ζ
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (vecNorm_nonneg _) _))
  have ht := fresh_taylor_range hγ hB₀.le hg₁ hg' (hγhsmall.trans (min_le_left _ _)) hsmall
  calc
    _ ≤ Cv * ((B ^ 3 * (J₀ : ℝ) ^ 2 + B ^ 2) * (p ^ 2 * γ)) +
        Real.exp 4 * (p ^ 2 * (d : ℝ) ^ 4 * (Cf * γ)) :=
      add_le_add (mul_le_mul_of_nonneg_left ht hCv) le_rfl
    _ = C₁ * (p ^ 2 * γ) := by dsimp [C₁]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCf₀) (by positivity)).trans_eq
      (by ring)

end AnomalousScaling
