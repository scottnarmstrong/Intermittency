module

public import QuenchedIntermittency.Lower.Energy.SmallCube
public import QuenchedIntermittency.Lower.Main.BadEnergy
public import QuenchedIntermittency.Lower.Main.EnergyBudget
import QuenchedIntermittency.Lower.Main.Interior
import QuenchedIntermittency.Lower.Main.Strip
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Inviscid.Coarse.Geometry

/-! # Energy lost at the boundary and in bad base cells

The same full-cube regularity event controls both discarded regions in
Step 4 of Theorem 3.1 (`05-lower.tex:36`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency

/-- Convert the small-cube energy estimate of Lemma 7.1 to a volume
budget using the full-cube error threshold of Step 4. -/
theorem qilowC_small_cube_energy_budget {d : ℕ} [NeZero d] (M : ABKModel d)
    (ω : ℤ → ShellField d) (x : Vec d) (m r k : ℤ) (Creg Cα C₄ γ : ℝ)
    (f : Vec d → ℝ)
    (herr : 1 + homogErrorS (1 / 32) 1 0 m (coeffField M.nu m ω) (sigmaBar M m) ≤
      C₄ * ((k : ℝ) + 3) ^ 6) :
    let R := 1 + 2 * homogErrorS (1 / 16) 1 (0 : Vec d) m (coeffField M.nu m ω) (sigmaBar M m)
    (∫ z in cube x r, f z) ≤ Creg ^ 2 *
      (3 : ℝ) ^ (-((d : ℝ) - 2 + 2 * (1 - Cα * Real.sqrt γ)) * ((m - r : ℤ) : ℝ)) *
      (3 : ℝ) ^ ((d : ℝ) * (m : ℝ)) * sigmaBar M m * R ^ 2 →
    (∫ z in cube x r, f z) ≤ 4 * Creg ^ 2 * C₄ ^ 2 * ((k : ℝ) + 3) ^ 12 * sigmaBar M m *
      (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - r : ℤ) : ℝ)) * volume.real (cube x r) := by
  intro R H
  let a := 2 * Cα * Real.sqrt γ
  let K := 4 * Creg ^ 2 * C₄ ^ 2 * ((k : ℝ) + 3) ^ 12 * sigmaBar M m
  have hσ := (Annealed.sigmaBar M m).2
  have hR : R ^ 2 ≤ 4 * C₄ ^ 2 * ((k : ℝ) + 3) ^ 12 := by
    have H := homogErrorS_antitone (by norm_num : (0 : ℝ) < 1 / 32)
      (by norm_num : (1 / 32 : ℝ) ≤ 1 / 16) 1 0 m (coeffField M.nu m ω) (sigmaBar M m)
    have hR0 : 0 ≤ R := by
      dsimp only [R]
      linarith only [homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 16) 1 0 m
        (coeffField M.nu m ω) (sigmaBar M m)]
    calc
      _ ≤ (2 * (C₄ * ((k : ℝ) + 3) ^ 6)) ^ 2 :=
        pow_le_pow_left₀ hR0 (by dsimp only [R]; linarith only [herr, H]) 2
      _ = _ := by ring
  change _ ≤ K * (3 : ℝ) ^ (a * ((m - r : ℤ) : ℝ)) * _
  have ha : -((d : ℝ) - 2 + 2 * (1 - Cα * Real.sqrt γ)) * ((m - r : ℤ) : ℝ) +
      (d : ℝ) * (m : ℝ) = a * ((m - r : ℤ) : ℝ) + (r : ℝ) * d := by
    push_cast
    dsimp [a]
    ring
  refine H.trans ?_
  rw [measureReal_def, TwoLevel.chain_volume_cube, ← Real.rpow_natCast ((3 : ℝ) ^ r) d,
    ← Real.rpow_intCast 3 r, ← Real.rpow_mul three_pos.le]
  calc
    _ = Creg ^ 2 * sigmaBar M m * (3 : ℝ) ^
          (a * ((m - r : ℤ) : ℝ) + (r : ℝ) * d) * R ^ 2 := by
      rw [← ha, Real.rpow_add three_pos]
      ring
    _ ≤ _ := by
      rw [Real.rpow_add three_pos]
      dsimp only [K]
      convert mul_le_mul_of_nonneg_left hR
        (show 0 ≤ Creg ^ 2 * sigmaBar M m *
          ((3 : ℝ) ^ (a * ((m - r : ℤ) : ℝ)) * (3 : ℝ) ^ ((r : ℝ) * d)) by positivity) using 1
      ring

/-- On the full-cube regularity event, the two discarded regions together
satisfy the energy budget used in the threshold of Theorem 3.1. The event
simultaneously controls every unit slope and every choice of bad cells. -/
theorem qilowC_discarded_energy_and_small_cubes (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ Creg Cα γSS : ℝ, 1 ≤ Creg ∧ 1 ≤ Cα ∧ 0 < γSS ∧
    ∀ γ ≤ γSS, ∀ (M : ABKModel d), IsShellModel M γ cstar → ∀ m : ℤ,
      ∃ X : (ℤ → ShellField d) → ℕ, Measurable X ∧
        (∀ j : ℕ, M.P.toMeasure {ω | j ≤ X ω} ≤
          ENNReal.ofReal (Creg * Real.exp (2 * Creg) * Real.exp (-(2 * j)))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (m' k : ℤ) (y : Fin d → ℤ) (Δ : ℕ),
          4 ≤ Δ → 25 * (Δ : ℤ) ≤ k → (X ω : ℤ) ≤ lowS k →
          2 * Cα * Real.sqrt γ ≤ 1 / (12 * (Δ : ℝ)) →
          let U := cube (latticePt m' y) m'
          U ⊆ cube 0 (m - 2) → m' ≤ m →
          ∀ C₄ : ℝ, 1 ≤ C₄ →
          1 + homogErrorS (1 / 32) 1 0 m (coeffField M.nu m ω) (sigmaBar M m) ≤
            C₄ * ((k : ℝ) + 3) ^ 6 →
          let s := m' - lowS k
          let L := m' - k
          let Ω₀ := lowInteriorRegion U s
          ∀ bad : (Fin d → ℤ) → Set (ℤ → ShellField d),
          let V := lowBadRegion L Ω₀ bad ω
          volume V ≤ (1 / 3) ^ lowT Δ k * volume U →
          ∀ ξ : Vec d, vecNorm ξ = 1 →
          let grad := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
            (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
          let f (x : Vec d) := M.nu * vecNormSq (grad x)
          IntegrableOn f (U \ Ω₀) ∧ IntegrableOn f V ∧
          (∫ x in U \ Ω₀, f x) + (∫ x in V, f x) ≤
            (8 * d * Creg ^ 2 * C₄ ^ 2) * ((k : ℝ) + 3) ^ 12 *
              (sigmaBar M m * volume.real U) *
              (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
              ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
                (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ∧
          (∀ x ∈ U, ∀ r : ℤ, lowS k ≤ m - r → IntegrableOn f (cube x r) ∧
            (∫ z in cube x r, f z) ≤ 4 * Creg ^ 2 * C₄ ^ 2 * ((k : ℝ) + 3) ^ 12 * sigmaBar M m *
              (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - r : ℤ) : ℝ)) * volume.real (cube x r)) := by
  obtain ⟨kC, C₁, Creg, Cα, γSS, _, _, hreg, rfl, hss, _, hα, H⟩ :=
    qienergy_small_cube d cstar hcstar
  let Cα := max Creg (Real.sqrt (2 * Creg))
  refine ⟨Creg, Cα, γSS, hreg, hreg.trans (le_max_left ..), hss, ?_⟩
  intro γ hγ M hM m
  have hcα : 0 ≤ Cα := zero_le_one.trans (hreg.trans (le_max_left ..))
  have ha8 : Cα * Real.sqrt γ ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hγ) hcα).trans hα
  obtain ⟨hXm, hXt, hsmall⟩ := H γ hγ M hM (1 - Cα * Real.sqrt γ) (by linarith) le_rfl 0 m
  refine ⟨_, hXm, hXt, ?_⟩
  filter_upwards [hsmall] with ω Hω m' k y Δ hΔ hk hX hdis U hU hml C₄ h₄ herr s L Ω₀ bad V hvol ξ hξ grad f
  let a := 2 * Cα * Real.sqrt γ
  let K := 4 * Creg ^ 2 * C₄ ^ 2 * ((k : ℝ) + 3) ^ 12 * sigmaBar M m
  have hσ := (Annealed.sigmaBar M m).2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hcell (x : Vec d) (hx : x ∈ U) (r : ℤ) (hr : m - r ≥ lowS k) :
      IntegrableOn f (cube x r) ∧
        ∫ z in cube x r, f z ≤ K * (3 : ℝ) ^ (a * ((m - r : ℤ) : ℝ)) * volume.real (cube x r) := by
    have hx' := TwoLevel.chainA_cube_subset (0 : Vec d) (show m - 2 ≤ m - 1 by omega) (hU hx)
    obtain ⟨hi, H⟩ := Hω ξ x hx' (m - r) (hX.trans hr)
    rw [sub_sub_cancel] at hi H
    change IntegrableOn f _ at hi
    change (∫ z in cube x r, f z) ≤ _ at H
    rw [← vecNorm_sq_eq_vecNormSq, hξ, one_pow, mul_one] at H
    exact ⟨hi, qilowC_small_cube_energy_budget M ω x m r k Creg Cα C₄ γ f herr H⟩
  have hks : lowS k ≤ k := by unfold lowS; omega
  have hsz : 0 ≤ lowS k := Int.ediv_nonneg (by omega) (by norm_num)
  have hLs : L ≤ s := by dsimp [L, s]; omega
  have hsm : s ≤ m' := by dsimp [s]; omega
  obtain ⟨hfin, hbase⟩ := qilowC_interior_base_cells hLs hsm y
  have habad : (1 / 3 : ℝ≥0∞) ^ lowT Δ k =
      ENNReal.ofReal ((3 : ℝ) ^ (-(lowT Δ k : ℝ))) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast, ← inv_pow, ← one_div,
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hE := qilowC_bad_region_energy L hfin bad ω f
    (E := K * (3 : ℝ) ^ (a * ((m - L : ℤ) : ℝ)))
    (by positivity) (Real.rpow_nonneg three_pos.le _)
    (volume_cube_lt_top (latticePt m' y) m').ne ((habad ▸ hvol) : _)
    (fun z hz _ ↦ hcell _ (hbase z hz (TwoLevel.twoRem_centre_mem_cube _ _)) L
      (by dsimp [L]; omega))
  let t := (lowS k).toNat
  have ht : (t : ℤ) = lowS k := Int.toNat_of_nonneg hsz
  obtain ⟨B, hB, hBu, hcover⟩ := qilowC_boundary_cells m' t y
  rw [ht] at hBu hcover
  let W (j : Fin d → ℤ) := cube (latticePt s j) s
  have hI (j) (hj : j ∈ B) := hcell (latticePt s j) (hBu j hj).1 s (by dsimp [s]; omega)
  let BS := ⋃ j ∈ B, W j
  have hfi : IntegrableOn f BS := integrableOn_finset_iUnion.2 (fun j hj ↦ (hI j hj).1)
  have hnon : 0 ≤ᵐ[volume.restrict BS] f :=
    Filter.Eventually.of_forall fun x ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)
  have hsplit : (∫ x in BS, f x) = ∑ j ∈ B, ∫ x in W j, f x := by
    exact integral_biUnion_finset B (fun j _ ↦ measurableSet_cube _ _)
      (fun i _ j _ hij ↦ IntermittentField.ivcoarse_cube_disjoint _ hij) (fun j hj ↦ (hI j hj).1)
  have heach (j) (hj : j ∈ B) : ∫ x in W j, f x ≤
      K * (3 : ℝ) ^ (a * ((m - s : ℤ) : ℝ)) * (((3 : ℝ) ^ s) ^ d) := by
    simpa only [measureReal_def, TwoLevel.chain_volume_cube] using (hI j hj).2
  have hstrip := (setIntegral_mono_set hfi hnon hcover).trans
    (hsplit.le.trans (Finset.sum_le_sum heach))
  rw [Finset.sum_const, nsmul_eq_mul] at hstrip
  have hp : (3 : ℝ) ^ ((d - 1) * t : ℕ) * (((3 : ℝ) ^ s) ^ d) =
      volume.real U * (3 : ℝ) ^ (-(lowS k : ℝ)) := by
    rw [measureReal_def, TwoLevel.chain_volume_cube,
      ← Real.rpow_natCast ((3 : ℝ) ^ s) d, ← Real.rpow_intCast 3 s, ← Real.rpow_mul three_pos.le,
      ← Real.rpow_natCast ((3 : ℝ) ^ m') d, ← Real.rpow_intCast 3 m', ← Real.rpow_mul three_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_add three_pos, ← Real.rpow_add three_pos]
    congr 1
    have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
    have htr : (t : ℝ) = (lowS k : ℝ) := by exact_mod_cast ht
    dsimp only [s]
    push_cast [Nat.cast_sub hd]
    rw [htr]
    ring
  have hB' : (B.card : ℝ) ≤ 2 * d * (3 : ℝ) ^ ((d - 1) * t : ℕ) := by exact_mod_cast hB
  have hst := hstrip.trans (mul_le_mul_of_nonneg_right hB' (by positivity))
  obtain ⟨hsdisc, hbdisc⟩ := qilowC_energy_discounts hΔ hk hdis
  refine ⟨Integrable.mono_measure hfi (Measure.restrict_mono_ae hcover), hE.1, ?_, hcell⟩
  have hstrip' : ∫ x in U \ Ω₀, f x ≤
      2 * d * K * volume.real U * (3 : ℝ) ^ (a * ((m - m' : ℤ) : ℝ)) *
        (3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) := by
    refine hst.trans ?_
    have he : a * ((m - s : ℤ) : ℝ) =
        a * ((m - m' : ℤ) : ℝ) + a * (lowS k : ℝ) := by dsimp [s]; push_cast; ring
    rw [he, Real.rpow_add three_pos]
    calc
      _ = 2 * d * K * (3 : ℝ) ^ (a * ((m - m' : ℤ) : ℝ)) *
          ((3 : ℝ) ^ ((d - 1) * t : ℕ) * (((3 : ℝ) ^ s) ^ d)) *
          (3 : ℝ) ^ (a * (lowS k : ℝ)) := by ring
      _ = 2 * d * K * volume.real U * (3 : ℝ) ^ (a * ((m - m' : ℤ) : ℝ)) *
          (3 : ℝ) ^ (-(lowS k : ℝ) + a * (lowS k : ℝ)) := by
        rw [hp, Real.rpow_add three_pos]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsdisc (by positivity)
  have hbad' : ∫ x in V, f x ≤ K * volume.real U * (3 : ℝ) ^ (a * ((m - m' : ℤ) : ℝ)) *
      (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ)))) := by
    refine hE.2.trans ?_
    have he : a * ((m - L : ℤ) : ℝ) =
        a * ((m - m' : ℤ) : ℝ) + a * (k : ℝ) := by dsimp [L]; push_cast; ring
    rw [he, Real.rpow_add three_pos]
    calc
      _ = K * volume.real U * (3 : ℝ) ^ (a * ((m - m' : ℤ) : ℝ)) *
          ((3 : ℝ) ^ (-(lowT Δ k : ℝ)) * (3 : ℝ) ^ (a * (k : ℝ))) := by ring
      _ ≤ _ := by rw [← Real.rpow_add three_pos]; exact mul_le_mul_of_nonneg_left hbdisc (by positivity)
  refine (add_le_add hstrip' hbad').trans ?_
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hcoef : K ≤ 2 * d * K := by nlinarith only [mul_nonneg hK (show 0 ≤ 2 * (d : ℝ) - 1 by linarith)]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity))
    (by positivity))).trans_eq ?_
  dsimp only [K, a]
  ring

/-- On the full-cube regularity event, the two discarded regions together
satisfy the energy budget used in the threshold of Theorem 3.1. The event
simultaneously controls every unit slope and every choice of bad cells. -/
theorem qilowC_discarded_energy (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ Creg Cα γSS : ℝ, 1 ≤ Creg ∧ 1 ≤ Cα ∧ 0 < γSS ∧
    ∀ γ ≤ γSS, ∀ (M : ABKModel d), IsShellModel M γ cstar → ∀ m : ℤ,
      ∃ X : (ℤ → ShellField d) → ℕ, Measurable X ∧
        (∀ j : ℕ, M.P.toMeasure {ω | j ≤ X ω} ≤
          ENNReal.ofReal (Creg * Real.exp (2 * Creg) * Real.exp (-(2 * j)))) ∧
        ∀ᵐ ω ∂M.P.toMeasure, ∀ (m' k : ℤ) (y : Fin d → ℤ) (Δ : ℕ),
          4 ≤ Δ → 25 * (Δ : ℤ) ≤ k → (X ω : ℤ) ≤ lowS k →
          2 * Cα * Real.sqrt γ ≤ 1 / (12 * (Δ : ℝ)) →
          let U := cube (latticePt m' y) m'
          U ⊆ cube 0 (m - 2) → m' ≤ m →
          ∀ C₄ : ℝ, 1 ≤ C₄ →
          1 + homogErrorS (1 / 32) 1 0 m (coeffField M.nu m ω) (sigmaBar M m) ≤
            C₄ * ((k : ℝ) + 3) ^ 6 →
          let s := m' - lowS k
          let L := m' - k
          let Ω₀ := lowInteriorRegion U s
          ∀ bad : (Fin d → ℤ) → Set (ℤ → ShellField d),
          let V := lowBadRegion L Ω₀ bad ω
          volume V ≤ (1 / 3) ^ lowT Δ k * volume U →
          ∀ ξ : Vec d, vecNorm ξ = 1 →
          let grad := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
            (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
          let f (x : Vec d) := M.nu * vecNormSq (grad x)
          IntegrableOn f (U \ Ω₀) ∧ IntegrableOn f V ∧
          (∫ x in U \ Ω₀, f x) + (∫ x in V, f x) ≤
            (8 * d * Creg ^ 2 * C₄ ^ 2) * ((k : ℝ) + 3) ^ 12 *
              (sigmaBar M m * volume.real U) *
              (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
              ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
                (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) := by
  obtain ⟨Creg, Cα, γSS, hreg, hCα, hss, Hreg⟩ := qilowC_discarded_energy_and_small_cubes d hcstar
  refine ⟨Creg, Cα, γSS, hreg, hCα, hss, fun γ hγ M hM m ↦ ?_⟩
  obtain ⟨X, hXm, hXt, hregAE⟩ := Hreg γ hγ M hM m
  refine ⟨X, hXm, hXt, ?_⟩
  filter_upwards [hregAE] with ω Hω m' k y Δ hΔ hk hX hdis U hU hml C₄ h₄ herr s L Ω₀ bad V hvol ξ hξ
  obtain ⟨hstrip, hbad, henergy, _⟩ := Hω m' k y Δ hΔ hk hX hdis hU hml C₄ h₄ herr bad hvol ξ hξ
  exact ⟨hstrip, hbad, henergy⟩

end QuenchedIntermittency
