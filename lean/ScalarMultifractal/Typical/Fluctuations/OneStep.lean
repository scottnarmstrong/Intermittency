module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.profile
public import IntermittentField.Frozen.Defs.structureFn
public import IntermittentField.Propagation.Law.Meas
public import IntermittentField.Propagation.Semigroup.Basic
import IntermittentField.Block.Remainders.Columns
import IntermittentField.Frozen.log_structureFn_sub_height_le
import IntermittentField.Genealogy.Descent.Scales
import IntermittentField.Heights.Profile
import IntermittentField.Propagation.Semigroup.Norm
import IntermittentField.Propagation.Step.Main
import ScalarMultifractal.Typical.Height.Gradient

/-! # One block for the single-cell averages (Lemma 10.9, Step 1)

Source: `sections/10b-heights.tex:96-98`. The one-step estimate of *The intermittent field*
(Proposition 7.4) for one slot at the ambient scale, with the second moments of the cells bounded by
`C e^{3H/2}` (*The intermittent field* states `pglaw_step` for bounded heights). -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Typical.Fluctuations

variable {d : ℕ}

/-- The structure function of order `p ≥ 2` at a scale `s ≤ m` is at most `C e^{(3/2) A H}`,
`A = growthExponent d p` and `H` the height between `n` and `m`. The constants depend also on
`p`. -/
theorem exists_structureFn_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) (p : ℝ) (hp : 2 ≤ p) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n s m : ℤ, ∀ hs : n + 2 ≤ s, s ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ 1 → ∀ e' : Vec d,
        vecNorm e' = 1 →
        structureFn M e' p s n hs ≤
          ENNReal.ofReal (C * Real.exp (3 / 2 * growthExponent d p * height M.nu γ cstar m n)) := by
  obtain ⟨c, γ₁, C, Hs, hc, -, hγ₁, -, hC, -, H⟩ := log_structureFn_sub_height_le d hd cstar
    hcstar κ hκ
  obtain ⟨γ₂, hγ₂, hγ₂', H2⟩ := Height.exists_threshold hκ.1 (Hs * (1 + 1)) p hc
  refine ⟨Real.exp (C * p), min γ₁ γ₂, Real.exp_pos _, by positivity,
    fun γ hγ hle M hM hrot n s m hs hsm hρ e' he' ↦ ?_⟩
  have hγ2 : γ ≤ γ₂ := hle.trans (min_le_right _ _)
  obtain ⟨h1, -, h2⟩ := H2 γ hγ hγ2
  obtain ⟨-, -, -, h3⟩ := H 1 zero_le_one γ hγ (hle.trans (min_le_left _ _)) h1 M hM hrot n hρ p hp
    h2 e' he' s hs
  refine h3.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← Real.exp_add]
  have hA : 0 ≤ 3 / 2 * growthExponent d p := by unfold growthExponent; positivity
  have h4 : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have h5 := mul_le_mul_of_nonneg_left (gndesc_height_mono (ν := M.nu) hγ hcstar.1 hs hsm) hA
  have h6 : C * p * Real.sqrt γ ≤ C * p := mul_le_of_le_one_right (by positivity) h4
  exact Real.exp_le_exp.2 (add_le_add h6 h5)

/-- **The one step of a block** for the cells of scale `n`, with the dependence `e^{3H/2}` on the
height. -/
theorem exists_one_step (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j₀ j₁ : ℕ, J₁ ≤ J → 1 ≤ J → 2 * J + 2 ≤ j₀ → j₁ = j₀ + J + 1 →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n s m : ℤ, s ≤ m → n + 2 + j₁ * blockLength κ γ ≤ s → molecularRatio M.nu γ cstar (n + 2) ≤
        1 →
      ∀ D : Design d 1, D.ambient = n → D.slot = (fun _ ↦ n) → D.HasMarginalConstant 1 →
      ∀ g : (Fin 1 → Fin 1 → Mat d) → ℝ, ContDiff ℝ 4 g → pgsemiNorm g ≠ ⊤ →
        |∫ x, g x ∂pglawOne M D s - ∫ x, g x ∂pglawOne M D (s - blockLength κ γ) -
          (Real.log (profile M.nu γ cstar (s : ℝ)) -
            Real.log (profile M.nu γ cstar ((s - blockLength κ γ : ℤ) : ℝ))) *
            ∫ x, pgsemiL g x ∂pglawOne M D (s - blockLength κ γ)| ≤
          C * Real.exp (3 / 2 * height M.nu γ cstar m n) * γ * (pgsemiNorm g).toReal := by
  obtain ⟨Hs, -, J₁, H1⟩ := pgstep_one_step d hd cstar hcstar κ hκ
  obtain ⟨C₂, γ₂, hC₂, hγ₂, H2⟩ := exists_structureFn_le d hd cstar hcstar κ hκ 2 le_rfl
  obtain ⟨γ₃, hγ₃, -, H3⟩ := Height.exists_threshold hκ.1 (max 1 (Hs * (1 + 1))) 1 one_pos
  refine ⟨J₁, fun J j₀ j₁ hJ hJ1 hj₀ hj₁ ↦ ?_⟩
  obtain ⟨C₁, γ₁, hγ₁, H1⟩ := H1 J j₀ j₁ hJ hJ1 hj₀ hj₁
  refine ⟨(|C₁| + 1) * (2 * C₂), min γ₁ (min γ₂ γ₃), by positivity, by positivity,
    fun γ hγ hle M hM hrot n s m hsm hs hρ D hD hD' hK g hg hgn ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨hB, -, -⟩ := H3 γ hγ hle.2.2
  have hh : (0 : ℤ) < blockLength κ γ := by
    have : (0 : ℝ) < blockLength κ γ := one_pos.trans_le ((le_max_left _ _).trans hB)
    exact_mod_cast this
  have hj : (j₁ : ℤ) * blockLength κ γ = j₀ * blockLength κ γ + J * blockLength κ γ +
    blockLength κ γ := by
    rw [hj₁]; push_cast; ring
  have hj0 : 0 ≤ (j₀ : ℤ) * blockLength κ γ := by positivity
  have hJ0 : 0 ≤ (J : ℤ) * blockLength κ γ := by positivity
  obtain ⟨a, sl, hsl, law⟩ := D
  simp only at hD hD'
  subst hD hD'
  set D : Design d 1 := ⟨a, fun _ ↦ a, hsl, law⟩
  have hDm : a + 2 ≤ s := by linarith
  have hDL : a + 2 ≤ s - blockLength κ γ := by linarith
  have hDL' : a + 2 ≤ s - blockLength κ γ - j₀ * blockLength κ γ := by linarith
  have he' := bkrem_vecNorm_single (d := d) ⟨0, by omega⟩
  let g₁ : (Fin 1 → Mat d) → ℝ := fun U ↦ g fun _ ↦ U
  have hg₁ : ContDiff ℝ 4 g₁ := hg.comp (contDiff_pi.2 fun _ ↦ contDiff_id)
  have hge : (fun W : Fin 1 → Fin 1 → Mat d ↦ g₁ (W 0)) = g := funext fun W ↦
    congrArg g (funext fun i ↦ by rw [Subsingleton.elim i 0])
  have key :=
    (H1 1 zero_le_one γ hγ hle.1 ((le_max_right _ _).trans hB) M hM hrot a hρ s hs _ he' 1 D 1 hK
    (fun _ ↦ le_rfl) hs hDm hDL (fun _ ↦ hDL) (fun _ ↦ hDL')).1 g₁ hg₁ (by rw [hge]; exact hgn)
  have e3 : ∫ U, generator g₁ U ∂designLaw M D (s - blockLength κ γ) hDL =
      ∫ x, pgsemiL g x ∂pglawOne M D (s - blockLength κ γ) := by
    rw [pglawOne_integral M D hDL (pgsemiL_continuous hg)]
    exact integral_congr_ae (ae_of_all _ fun U ↦ by
      have := pgsemi_generator_one (hg₁.of_le (by norm_num)) fun _ ↦ U
      rw [hge] at this
      exact this.symm)
  have hp := profile_pos (ν := M.nu) hγ hcstar.1
  rw [hge, e3, ← show _ = ∫ U, g₁ U ∂designLaw M D s hDm from
    pglawOne_integral M D hDm hg.continuous,
    ← show _ = ∫ U, g₁ U ∂designLaw M D (s - blockLength κ γ) hDL from
      pglawOne_integral M D hDL hg.continuous,
    Real.log_div (hp _).ne' (hp _).ne', Fin.sum_univ_one] at key
  have hS (t : ℤ) (ht : a + 2 ≤ t) (htm : t ≤ m) := H2 γ hγ hle.2.1 M hM hrot a t m ht htm hρ _ he'
  have hA2 : growthExponent d 2 = 1 := by unfold growthExponent; field_simp; ring
  simp only [hA2, mul_one] at hS
  set E := Real.exp (3 / 2 * height M.nu γ cstar m a)
  have hE : 0 < E := Real.exp_pos _
  have h5 := key.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (show
    C₁ * 1 * (pgsemiNorm g).toReal * γ ≤ (|C₁| + 1) * (pgsemiNorm g).toReal * γ by
      have := le_abs_self C₁
      rw [mul_one]
      gcongr
      linarith)) (add_le_add (hS _ hDL (by omega)) (hS _ hDL' (by omega))))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  simp only [Int.cast_sub]
  refine h5.trans_eq ?_
  ring

end ScalarMultifractal.Typical.Fluctuations
