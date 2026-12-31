module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.Defs.sigmaBar
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Prelim.Cubes.Maximum
import AZCondensed.Prelim.Grid.Partition
import AZCondensed.Homogenization.Inputs.CutoffMoments

/-! The maximum over the two local coarse partitions. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Local

/-- Equation (7.9). The maximum of the cutoff-scale errors over the two translated partitions has
moment of order 16t bounded by C√((t+h)γ). -/
theorem local_coarse_maximum_moment_le (d : ℕ) (hd : 2 ≤ d) (J : ℕ) (hJ : 64 ≤ J) :
    ∀ cstar : ℝ, 0 < cstar → cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z₀ x : Vec d) (m₀ L i : ℤ), L < i → i ≤ m₀ →
      m₀ - L ≤ 3 * (J : ℤ) * blockLength γ →
      ((3 * (J : ℤ) * blockLength γ : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
      ∀ t : ℝ, 1 ≤ t → t ≤ A * p →
      let j := if i ≤ m₀ - 2 then i + 1 else m₀
      let z := if i ≤ m₀ - 2 then x else z₀
      let E (y : Vec d) (ω : ℤ → ShellField d) :=
        ENNReal.ofReal (homogenizationError y L (1 / (J : ℝ)) (coeffField M.nu L ω) (sigmaBar M L))
      let X (ω : ℤ → ShellField d) :=
        (⨆ k : {k // k ∈ cellIndex d L j}, E (z + (3 : ℝ) ^ L • fun a ↦ (k.1 a : ℝ)) ω) ⊔
        (⨆ k : {k // k ∈ cellIndex d L i}, E (x + (3 : ℝ) ^ L • fun a ↦ (k.1 a : ℝ)) ω)
      AEMeasurable X M.P.toMeasure ∧
      (∫⁻ ω, X ω ^ (16 * t) ∂M.P.toMeasure) ^ (1 / (16 * t)) ≤
        ENNReal.ofReal (C * Real.sqrt ((t + (blockLength γ : ℝ)) * γ)) := by
  intro cstar hc hc'
  obtain ⟨D, δ, hD, hδ, hδ', hcut⟩ :=
    homogenization_cutoff_moment_le d hd J hJ cstar hc hc'
  let C₀ : ℝ := max 256 (3 * (J : ℝ))
  have hC₀ : 1 ≤ C₀ := (by norm_num : (1 : ℝ) ≤ 256).trans (le_max_left _ _)
  refine ⟨C₀, le_rfl, fun A hA ↦ ?_⟩
  let S : ℝ := 16 * A + d + 1
  have hS : 1 ≤ S := by dsimp [S]; linarith
  let γ₀ := min δ (min C₀⁻¹ (S⁻¹ ^ 2))
  let C := 3 * D * Real.sqrt (17 + 3 * d * J)
  refine ⟨C, γ₀, ?_, ?_, min_le_of_right_le (min_le_left _ _), ?_⟩
  · have hs : 1 ≤ Real.sqrt (17 + 3 * (d : ℝ) * J) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith [show 0 ≤ (3 : ℝ) * d * J by positivity])
    dsimp [C]
    nlinarith only [hD, hs, mul_nonneg (by linarith : 0 ≤ D - 1) (by linarith : 0 ≤ Real.sqrt (17 + 3 * (d : ℝ) * J) - 1)]
  · dsimp [γ₀]
    positivity
  intro γ hγ hγ₀ p hp hph M hM hrot z₀ x m₀ L i hLi him hgap hgap' t ht htA j z E X
  have hγδ : γ ≤ δ := hγ₀.trans (min_le_left _ _)
  have hγS : γ ≤ S⁻¹ ^ 2 := hγ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hh : 1 ≤ (blockLength γ : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ blockLength γ by
      by_contra! h
      have hmul := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 3 * (J : ℤ) by positivity) (show blockLength γ ≤ 0 by omega)
      omega)
  have hpγ : p ^ 2 * γ ≤ 1 := by
    exact (le_mul_of_one_le_right (by positivity) hh).trans (hph.trans (inv_le_one_of_one_le₀ hC₀))
  have hroot : Real.sqrt γ ≤ S⁻¹ := by
    rw [← Real.sqrt_sq (show 0 ≤ S⁻¹ by positivity)]
    exact Real.sqrt_le_sqrt hγS
  have hpγ' : p * γ ≤ Real.sqrt γ := by
    have := Real.sq_sqrt hγ.le
    have h := mul_le_mul_of_nonneg_right hpγ hγ.le
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    nlinarith only [h, this]
  have hγ' : γ ≤ Real.sqrt γ := by
    have h := hγδ.trans (hδ'.trans (by norm_num : (1 / 4 : ℝ) ≤ 1))
    have h1 := mul_le_mul_of_nonneg_left h hγ.le
    exact le_of_sq_le_sq (by rw [Real.sq_sqrt hγ.le]; nlinarith only [h1]) (Real.sqrt_nonneg _)
  let n := (m₀ - L).toNat
  have hn : (n : ℝ) = ((m₀ - L : ℤ) : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m₀ - L)
  have hgapReal : (n : ℝ) ≤ 3 * (J : ℝ) * blockLength γ := by
    rw [hn]
    exact_mod_cast hgap
  have hnγ : (n : ℝ) * γ ≤ Real.sqrt γ := by
    have hg : (n : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) := hgapReal.trans (by exact_mod_cast hgap')
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow] at hg
    refine (mul_le_mul_of_nonneg_right hg hγ.le).trans_eq ?_
    have hspos := Real.sqrt_pos.2 hγ
    calc
      (Real.sqrt γ)⁻¹ * γ = (Real.sqrt γ)⁻¹ * (Real.sqrt γ * Real.sqrt γ) := by
        rw [← pow_two, Real.sq_sqrt hγ.le]
      _ = Real.sqrt γ := by rw [← mul_assoc, inv_mul_cancel₀ hspos.ne', one_mul]
  let r : ℝ := 16 * t + 1 + d * n
  have hqr : 16 * t ≤ r := by
    dsimp [r]
    linarith [show 0 ≤ (d : ℝ) * n by positivity]
  have hq : 1 ≤ 16 * t := by linarith
  have hr : 1 ≤ r := hq.trans hqr
  have hrγ : r ≤ 3 * γ⁻¹ := by
    have htγ := mul_le_mul_of_nonneg_right htA hγ.le
    have htγ' : t * γ ≤ A * Real.sqrt γ := by
      exact htγ.trans (by rw [mul_assoc]; gcongr)
    have hrd : r * γ ≤ S * Real.sqrt γ := by
      dsimp [r, S]
      nlinarith only [htγ', hnγ, hγ', mul_nonneg (show 0 ≤ (d : ℝ) by positivity) (sub_nonneg.mpr hnγ)]
    have hS' : S * Real.sqrt γ ≤ 1 := (mul_le_mul_of_nonneg_left hroot (by positivity)).trans_eq (mul_inv_cancel₀ (by positivity))
    have hrg : r * γ ≤ (3 : ℝ) := (hrd.trans hS').trans (by norm_num)
    simpa only [div_eq_mul_inv] using (le_div_iff₀ hγ).2 hrg
  have hj : L ≤ j ∧ j ≤ m₀ := by
    dsimp [j]
    split <;> omega
  have hfin (k : ℤ) (hk : L ≤ k) : (cellIndex d L k).Finite :=
    Set.finite_of_ncard_ne_zero (by rw [Prelim.ncard_cellIndex hk]; positivity)
  let : Fintype {k // k ∈ cellIndex d L j} := (hfin j hj.1).fintype
  let : Fintype {k // k ∈ cellIndex d L i} := (hfin i hLi.le).fintype
  let T := {k // k ∈ cellIndex d L j} ⊕ {k // k ∈ cellIndex d L i}
  let y : T → Vec d := Sum.elim (fun k ↦ z + (3 : ℝ) ^ L • fun a ↦ (k.1 a : ℝ))
    (fun k ↦ x + (3 : ℝ) ^ L • fun a ↦ (k.1 a : ℝ))
  let N := Fintype.card T
  let e := Fintype.equivFin T
  let W (b : Fin N) := E (y (e.symm b))
  have hW (b : Fin N) : AEMeasurable (W b) M.P.toMeasure :=
    (hcut γ hγ hγδ M hM hrot (y (e.symm b)) L r hr hrγ).1.ennreal_ofReal
  have hWmoment (b : Fin N) : (∫⁻ ω, W b ω ^ r ∂M.P.toMeasure) ^ (1 / r) ≤
      ENNReal.ofReal (D * Real.sqrt (r * γ)) :=
    (hcut γ hγ hγδ M hM hrot (y (e.symm b)) L r hr hrγ).2
  have hX (ω : ℤ → ShellField d) : X ω = ⨆ b, W b ω := by
    apply le_antisymm
    · refine sup_le (iSup_le fun k ↦ ?_) (iSup_le fun k ↦ ?_)
      · exact le_iSup_of_le (e (Sum.inl k)) (by simp [W, y])
      · exact le_iSup_of_le (e (Sum.inr k)) (by simp [W, y])
    · apply iSup_le
      intro b
      rcases hb : e.symm b with k | k
      · exact le_sup_of_le_left (le_iSup_of_le k (by simp [W, hb, y]))
      · exact le_sup_of_le_right (le_iSup_of_le k (by simp [W, hb, y]))
  have hXmeas : AEMeasurable X M.P.toMeasure := by
    exact (AEMeasurable.iSup hW).congr (Filter.Eventually.of_forall fun ω ↦ (hX ω).symm)
  let V (b : Fin N) := (hW b).mk (W b)
  have hV : ∀ b, Measurable (V b) := fun b ↦ (hW b).measurable_mk
  have hWV : ∀ᵐ ω ∂M.P.toMeasure, ∀ b, W b ω = V b ω :=
    ae_all_iff.2 fun b ↦ (hW b).ae_eq_mk
  have hXV : ∀ᵐ ω ∂M.P.toMeasure, X ω = ⨆ b, V b ω := by
    filter_upwards [hWV] with ω hω
    simp_rw [hX, hω]
  have hVmoment (b : Fin N) : (∫⁻ ω, V b ω ^ r ∂M.P.toMeasure) ^ (1 / r) ≤
      ENNReal.ofReal (D * Real.sqrt (r * γ)) := by
    rw [lintegral_congr_ae ((hW b).ae_eq_mk.symm.mono fun ω h ↦ congrArg (· ^ r) h)]
    exact hWmoment b
  have hN : N ≤ 3 ^ (d * n + 1) := by
    dsimp [N, T]
    rw [Fintype.card_sum]
    rw [← Nat.card_eq_fintype_card (α := ↥(cellIndex d L j)), Nat.card_coe_set_eq,
      ← Nat.card_eq_fintype_card (α := ↥(cellIndex d L i)), Nat.card_coe_set_eq]
    rw [Prelim.ncard_cellIndex hj.1, Prelim.ncard_cellIndex hLi.le, pow_succ]
    have h1 : (j - L).toNat ≤ n := Int.toNat_le_toNat (by omega)
    have h2 : (i - L).toNat ≤ n := Int.toNat_le_toNat (by omega)
    have ha := Nat.pow_le_pow_right (by norm_num : 0 < 3) (Nat.mul_le_mul_left d h1)
    have hb := Nat.pow_le_pow_right (by norm_num : 0 < 3) (Nat.mul_le_mul_left d h2)
    omega
  have hNroot : (N : ℝ≥0∞) ^ (1 / r) ≤ ENNReal.ofReal 3 := by
    have hexp : ((d * n + 1 : ℕ) : ℝ) * (1 / r) ≤ 1 := by
      rw [mul_one_div, div_le_iff₀ (by positivity : 0 < r)]
      dsimp [r]
      push_cast
      linarith
    have hcast : (N : ℝ≥0∞) ≤ ((3 ^ (d * n + 1) : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hN
    refine (ENNReal.rpow_le_rpow hcast (show 0 ≤ 1 / r by positivity)).trans ?_
    push_cast
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    exact (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq (by norm_num)
  have hrbound : r ≤ (17 + 3 * (d : ℝ) * J) * (t + (blockLength γ : ℝ)) := by
    dsimp [r]
    have h := mul_le_mul_of_nonneg_left hgapReal (show 0 ≤ (d : ℝ) by positivity)
    nlinarith only [h, ht, hh, mul_nonneg (show 0 ≤ (d : ℝ) by positivity) (show 0 ≤ (J : ℝ) * t by positivity)]
  have hsqrt : Real.sqrt (r * γ) ≤ Real.sqrt (17 + 3 * (d : ℝ) * J) *
      Real.sqrt ((t + (blockLength γ : ℝ)) * γ) := by
    rw [← Real.sqrt_mul (by positivity), ← mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hrbound hγ.le)
  refine ⟨hXmeas, ?_⟩
  rw [lintegral_congr_ae (hXV.mono fun ω h ↦ congrArg (· ^ (16 * t)) h)]
  calc
    _ ≤ (N : ℝ≥0∞) ^ (1 / r) * (⨆ b, (∫⁻ ω, V b ω ^ r ∂M.P.toMeasure) ^ (1 / r)) :=
      (Prelim.moment_iSup_le (μ := M.P.toMeasure) hq hqr V hV).1.trans
        (Prelim.moment_iSup_le (μ := M.P.toMeasure) hq hqr V hV).2
    _ ≤ ENNReal.ofReal 3 * ENNReal.ofReal (D * Real.sqrt (r * γ)) :=
      mul_le_mul' hNroot (iSup_le hVmoment)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [C]
      rw [mul_assoc (3 * D)]
      exact (by have := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 3 * D by positivity)
                linarith only [this])

end AZCondensed.Local
