module

public import AZCondensed.Fresh.Multiplier2.Symmetry
public import AZCondensed.Frozen.Defs.freshTensor
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.molecularRatio
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import AZCondensed.Homogenization.Inputs.Diffusivity
import AZCondensed.Fresh.AppShell.Average
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! Moment bounds for the directional fresh average and its shell summands. -/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal BigOperators Matrix.Norms.Elementwise

namespace AZCondensed.Fresh.Multiplier2

private theorem directional_rpow_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {A : Ω → Mat d} (hA : AEStronglyMeasurable A μ) {σ : ℝ} (hσ : 0 ≤ σ)
    (η : Vec d) (hη : vecNorm η = 1) {q B : ℝ} (hq : 1 ≤ q) (hB : 0 ≤ B)
    (h : eLpNorm (fun ω ↦ matrixOperatorNorm (A ω)) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal B) :
    Integrable (fun ω ↦ vecNorm (σ • matVecMul (A ω).transpose η) ^ q) μ ∧
      (∫ ω, vecNorm (σ • matVecMul (A ω).transpose η) ^ q ∂μ) ^ (1 / q) ≤ σ * B := by
  let V (ω : Ω) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (σ • matVecMul (A ω).transpose η)
  have hc : Continuous (fun X : Mat d ↦ WithLp.toLp 2 (σ • matVecMul X.transpose η)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      ((continuous_id.matrix_transpose.matrix_mulVec continuous_const).const_smul σ)
  have hV : AEStronglyMeasurable V μ := hc.comp_aestronglyMeasurable hA
  have hnorm (ω : Ω) : ‖V ω‖ ≤ σ * matrixOperatorNorm (A ω) := by
    have hT (D : Mat d) : matrixOperatorNorm D.transpose = matrixOperatorNorm D := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, matrixOperatorNorm_eq_l2_opNorm,
        Matrix.l2_opNorm_conjTranspose, ← matrixOperatorNorm_eq_l2_opNorm]
    have hdom := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (A ω).transpose η
    rw [hT, hη, mul_one] at hdom
    change ‖σ • WithLp.toLp 2 (matVecMul (A ω).transpose η)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg hσ]
    exact mul_le_mul_of_nonneg_left hdom hσ
  have hbound : eLpNorm V (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (σ * B) := by
    refine (eLpNorm_mono_real hV hnorm).trans ?_
    change eLpNorm (σ • (fun ω ↦ matrixOperatorNorm (A ω))) _ _ ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hσ,
      ENNReal.ofReal_mul hσ]
    gcongr
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hLp : MemLp V (ENNReal.ofReal q) μ := memLp_iff.2 (hbound.trans_lt ENNReal.ofReal_lt_top)
  have hqne := (ENNReal.ofReal_pos.2 hq₀).ne'
  have hi := hLp.integrable_norm_rpow hqne ENNReal.ofReal_ne_top
  rw [hLp.eLpNorm_eq_integral_rpow_norm hqne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq₀.le, ← one_div] at hbound
  rw [ENNReal.toReal_ofReal hq₀.le] at hi
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hσ hB)).1 hbound⟩

/-- Equation (4.33). The directional single-shell moments have scale `√(q γ)`; the directional
fresh-average moments have scale `√(q γ g)`. -/
theorem fresh_shell_vector_moments_of_inputs {d : ℕ} [NeZero d]
    (hd : 2 ≤ d) (J : ℕ) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (fresh_moments :
      ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
      ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m : ℤ) (g : ℕ) (U : Set (Vec d)),
        NullMeasurableSet U volume → U ⊆ cube z m → 0 < volume U →
      (∀ x ∈ U, ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - a)) →
      ∀ q : ℝ, 1 ≤ q →
      let L : ℤ := m - g
      let B := C * Real.sqrt q * (sigmaBar M L)⁻¹ *
        Real.sqrt (∑ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (2 * γ * k))
      AEStronglyMeasurable (fun ω ↦ volumeAverageMat U (freshTensor M z m g ω)) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (volumeAverageMat U (freshTensor M z m g ω)))
          (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B ∧
        B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g)) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ lam : ℝ, 0 ≤ lam →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (m : ℤ) (g : ℕ), 1 ≤ g → (g : ℤ) ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * (g : ℝ) ≤ 1 →
    let L : ℤ := m - g
    molecularRatio M.nu γ cstar L ≤ lam / (blockLength γ : ℝ) →
    ∀ U : Set (Vec d), NullMeasurableSet U volume → U ⊆ cube 0 m → 0 < volume U →
    (∀ x ∈ U, ∀ y ∈ U, vecNorm (x - y) ≤ Real.sqrt d * (3 : ℝ) ^ L) →
    (∀ x ∈ U, ∀ y ∈ frontier (cube 0 m), (3 : ℝ) ^ m / 4 ≤ vecNorm (x - y)) →
    ∀ η : Vec d, vecNorm η = 1 →
    ∀ q : ℝ, 1 ≤ q →
    let μ := M.P.toMeasure
    let X (ω : ℤ → ShellField d) := matVecMul (volumeAverageMat U (freshTensor M 0 m g ω)).transpose η
    (∀ k : ℤ, L < k → k ≤ m →
      Integrable (fun ω ↦ vecNorm (freshShellVector M m L k U η ω) ^ q) μ ∧
      (∫ ω, vecNorm (freshShellVector M m L k U η ω) ^ q ∂μ) ^ (1 / q) ≤
        C * Real.sqrt (q * γ)) ∧
    Integrable (fun ω ↦ vecNorm (X ω) ^ q) μ ∧
      (∫ ω, vecNorm (X ω) ^ q ∂μ) ^ (1 / q) ≤ C * Real.sqrt (q * γ * g) := by
  obtain ⟨_, C₁, γ₁, _, hC₁, hγ₁, hγ₁max, hm⟩ := fresh_moments
  obtain ⟨C₂, hC₂, hshell⟩ := one_shell_tensor_volume_average_moment (d := d)
  obtain ⟨_, _, hs⟩ := sigmaBar_approximation d hd
  obtain ⟨_, γ₂, _, hγ₂, _, hscalar⟩ := hs cstar hcstar.1 hcstar.2
  let K := (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ))
  have hK : 0 ≤ K := mul_nonneg (by norm_num) (Real.rpow_nonneg hcstar.1.le _)
  let C := 3 * (C₁ + C₂ * K)
  have hC : 0 < C := mul_pos (by norm_num) (add_pos_of_pos_of_nonneg hC₁ (mul_nonneg hC₂.le hK))
  refine ⟨C, min γ₁ γ₂, hC, lt_min hγ₁ hγ₂,
    (min_le_left _ _).trans hγ₁max, ?_⟩
  intro lam _ γ hγ hγmax M hM hR m g _ _ p hp hscale L _ U hU hUQ hUpos _ hint η hη q hq μ X
  have hγg : γ * g ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ p ^ 2 by nlinarith)
      (show 0 ≤ γ * g by positivity)
    nlinarith only [h, hscale]
  have hpow (x : ℝ) (hx : x ≤ 1) : (3 : ℝ) ^ x ≤ 3 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hx).trans_eq (Real.rpow_one 3)
  have hσ : 0 < sigmaBar M L := (Annealed.sigmaBar M L).2
  have hnorm := (hscalar γ hγ (hγmax.trans (min_le_right _ _)) M hM hR L).2.2
  let _ : TopologicalSpace.PseudoMetrizableSpace (Mat d) :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin d → Fin d → ℝ))
  let _ : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  refine ⟨?_, ?_⟩
  · intro k _ hkm
    let A (ω : ℤ → ShellField d) := volumeAverageMat U (oneShellTensor 0 m (ω k))
    obtain ⟨hA, ht⟩ := hshell γ cstar M hM hR 0 m k hkm U hU hUQ hUpos hint q hq
    have hAm : AEStronglyMeasurable A μ :=
      (hA.comp (ShellField.measurable_shellCoordinate k)).aestronglyMeasurable
    obtain ⟨hi, hI⟩ := directional_rpow_moment_le hAm (inv_nonneg.mpr hσ.le) η hη hq
      (by positivity) ht
    refine ⟨hi, hI.trans ?_⟩
    have hkL : (k : ℝ) - L ≤ g := by
      have hk' : (k : ℝ) ≤ m := by exact_mod_cast hkm
      simp only [L, Int.cast_sub, Int.cast_natCast]
      linarith only [hk']
    have hqγ : 0 ≤ q := zero_le_one.trans hq
    calc
      _ = ((sigmaBar M L)⁻¹ * (3 : ℝ) ^ (γ * (L : ℝ))) *
          (3 : ℝ) ^ (γ * ((k : ℝ) - L)) * (C₂ * Real.sqrt q) := by
        rw [show γ * (k : ℝ) = γ * (L : ℝ) + γ * ((k : ℝ) - L) by ring,
          Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        ring
      _ ≤ (K * Real.sqrt γ) * 3 * (C₂ * Real.sqrt q) := by
        gcongr
        exact hpow _ ((mul_le_mul_of_nonneg_left hkL hγ.le).trans hγg)
      _ = (3 * C₂ * K) * Real.sqrt (q * γ) := by rw [Real.sqrt_mul hqγ]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        dsimp only [C]
        linarith only [hC₁]
  · obtain ⟨hA, hB, hB'⟩ := hm γ hγ (hγmax.trans (min_le_left _ _)) M hM hR 0 m g U hU hUQ hUpos hint q hq
    have hbound := hB.trans (ENNReal.ofReal_le_ofReal hB')
    obtain ⟨hi, hI⟩ := directional_rpow_moment_le hA zero_le_one η hη hq (by positivity) hbound
    simp only [one_smul, one_mul] at hi hI
    refine ⟨hi, hI.trans ?_⟩
    calc
      _ ≤ C₁ * Real.sqrt (q * γ * g) * 3 := by gcongr; exact hpow _ hγg
      _ = (3 * C₁) * Real.sqrt (q * γ * g) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
        have hprod := mul_nonneg hC₂.le hK
        dsimp only [C]
        linarith only [hprod]

end AZCondensed.Fresh.Multiplier2
