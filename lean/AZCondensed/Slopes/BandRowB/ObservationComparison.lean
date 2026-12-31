module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.maximalHistory
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Prelim.Grid.Partition
import Algsuperdiff.Section5.Support.VecGauge
import Algsuperdiff.Section3.Provider.Homogenization.UnionDirectionNet

/-! Passing from directional to vector observation differences on the two grids. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal BigOperators

namespace AZCondensed.Slopes

noncomputable section

private theorem band_vecNorm_rpow_le_coord_sum {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 0 < p)
    (v : Vec d) : vecNorm v ^ p ≤ (d : ℝ) ^ p * ∑ i, |v i| ^ p := by
  let S := ∑ i, |v i| ^ p
  have hn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : Real.sqrt d ≤ (d : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [hD, mul_nonneg (show (0 : ℝ) ≤ d by positivity) (sub_nonneg.mpr hD)]
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ (1 / p : ℝ)) ^ p = x := by
    rw [← Real.rpow_mul hx, one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
  have hv : ‖v‖ ≤ S ^ (1 / p : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hn _)).2 fun i ↦ ?_
    have hi : |v i| ^ p ≤ S := Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.mem_univ i)
    rw [Real.norm_eq_abs]
    apply (Real.rpow_le_rpow_iff (abs_nonneg _) (Real.rpow_nonneg hn _) hp).mp
    rwa [hpow S hn]
  calc
    _ ≤ ((d : ℝ) * S ^ (1 / p : ℝ)) ^ p := by
      exact Real.rpow_le_rpow (vecNorm_nonneg _) ((Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm v).trans
        (mul_le_mul hsq hv (norm_nonneg _) (by positivity))) hp.le
    _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ (d : ℝ)) (Real.rpow_nonneg hn _), hpow S hn]

private theorem band_average_vector_moment {d : ℕ} (hd : 1 ≤ d)
    {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [Fintype β]
    (μ : Measure Ω) (p : ℝ) (hp : 1 ≤ p) (Z : α → β → Ω → Vec d) (R : ℝ≥0∞)
    (F : α → Fin d → Ω → ℝ)
    (hF : ∀ a i ω, F a i ω = (Fintype.card β : ℝ)⁻¹ * ∑ b, |Z a b ω i| ^ p)
    (hmeas : ∀ a i, AEMeasurable (F a i) μ)
    (hdir : ∀ a i, (∫⁻ ω, ENNReal.ofReal (F a i ω) ∂μ) ^ (1 / p) ≤ R) :
    (∫⁻ ω, ENNReal.ofReal ((Fintype.card α : ℝ)⁻¹ *
        ∑ a, (Fintype.card β : ℝ)⁻¹ * ∑ b, vecNorm (Z a b ω) ^ p) ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal ((d : ℝ) ^ 2) * R := by
  let N := (Fintype.card α : ℝ)
  let K := (d : ℝ) ^ p
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hN0 : 0 ≤ N := by dsimp [N]; positivity
  have hK0 : 0 ≤ K := Real.rpow_nonneg (by positivity) _
  have hFn (a i ω) : 0 ≤ F a i ω := by
    rw [hF]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun b _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hpoint (a ω) :
      (Fintype.card β : ℝ)⁻¹ * ∑ b, vecNorm (Z a b ω) ^ p ≤ K * ∑ i, F a i ω := by
    calc
      _ ≤ (Fintype.card β : ℝ)⁻¹ * ∑ b, K * ∑ i, |Z a b ω i| ^ p :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦
          band_vecNorm_rpow_le_coord_sum hd hp0 (Z a b ω)) (by positivity)
      _ = _ := by
        simp_rw [hF, ← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun b i ↦ |Z a b ω i| ^ p)]
        ring
  have hlin (a : α) (i : Fin d) : (∫⁻ ω, ENNReal.ofReal (F a i ω) ∂μ) ≤ R ^ p :=
    (ENNReal.rpow_inv_le_iff hp0).mp (by simpa only [one_div] using hdir a i)
  have hNcard : (Fintype.card α : ℝ≥0∞) * ENNReal.ofReal N⁻¹ ≤ 1 := by
    calc
      _ = ENNReal.ofReal (N * N⁻¹) := by
        rw [ENNReal.ofReal_mul hN0]
        simp only [N, ENNReal.ofReal_natCast]
      _ ≤ _ := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        by_cases hN : N = 0
        · simp [hN]
        · rw [mul_inv_cancel₀ hN]
  have hKP : (d : ℝ≥0∞) ≤ ENNReal.ofReal K := by
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simpa only [ENNReal.ofReal_natCast] using
      ENNReal.ofReal_le_ofReal (Real.self_le_rpow_of_one_le hd' hp)
  have hD : ENNReal.ofReal K * ENNReal.ofReal K = (ENNReal.ofReal ((d : ℝ) ^ 2)) ^ p := by
    have hd0 : (0 : ℝ) ≤ d := by positivity
    rw [← ENNReal.ofReal_mul hK0, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      pow_two (d : ℝ), Real.mul_rpow hd0 hd0]
  rw [one_div]
  apply (ENNReal.rpow_inv_le_iff hp0).2
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← hD]
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (N⁻¹ * K * ∑ a, ∑ i, F a i ω) ∂μ := by
      apply lintegral_mono
      intro ω
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ N⁻¹ * ∑ a, K * ∑ i, F a i ω :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hpoint a ω) (inv_nonneg.mpr hN0)
        _ = _ := by rw [← Finset.mul_sum, mul_assoc]
    _ = ENNReal.ofReal N⁻¹ * ENNReal.ofReal K *
        ∑ a, ∑ i, ∫⁻ ω, ENNReal.ofReal (F a i ω) ∂μ := by
      simp only [ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hN0) hK0),
        ENNReal.ofReal_mul (inv_nonneg.mpr hN0), ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ hFn _ _ _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Finset.sum_nonneg (fun _ _ ↦ hFn _ _ _))]
      rw [lintegral_const_mul' _ _ (by finiteness)]
      congr 1
      calc
        _ = ∑ a, ∫⁻ ω, ∑ i, ENNReal.ofReal (F a i ω) ∂μ :=
          lintegral_finsetSum' Finset.univ
            (f := fun a ω ↦ ∑ i, ENNReal.ofReal (F a i ω))
            (fun a _ ↦ Finset.aemeasurable_fun_sum Finset.univ
              (fun i _ ↦ (hmeas a i).ennreal_ofReal))
        _ = _ := Finset.sum_congr rfl fun a _ ↦
          lintegral_finsetSum' Finset.univ (f := fun i ω ↦ ENNReal.ofReal (F a i ω))
            (fun i _ ↦ (hmeas a i).ennreal_ofReal)
    _ ≤ ENNReal.ofReal N⁻¹ * ENNReal.ofReal K * ∑ _ : α, ∑ _ : Fin d, R ^ p :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun i _ ↦ hlin a i)
    _ = ((Fintype.card α : ℝ≥0∞) * ENNReal.ofReal N⁻¹) *
        (ENNReal.ofReal K * ((d : ℝ≥0∞) * R ^ p)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
      ac_rfl
    _ ≤ 1 * (ENNReal.ofReal K * (ENNReal.ofReal K * R ^ p)) :=
      mul_le_mul' hNcard (mul_le_mul' le_rfl (mul_le_mul' hKP le_rfl))
    _ = _ := by rw [one_mul, mul_assoc]

/-- Equation (8.38). Uniform comparisons in unit directions imply the vector comparison on the
nested observation grids. -/
theorem vector_observation_comparison_of_inputs (d J : ℕ) (hd : 2 ≤ d) (hJ : 64 ≤ J)
    (C₁ cstar : ℝ) (hC₁ : 1 ≤ C₁)
    (observation_comparison :
      ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
        0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
        ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
        ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
        ∀ k : ℕ, 3 * J ≤ k →
        let h := blockLength γ
        let S := fun j ↦ observationMoment M n e' obs p j 0
        maximalHistory S n g₀ h (k - 1) →
        let L' := ladderScale g₀ h k - ((J : ℤ) + 1) * h
        let j := max (n + 2) (L' - h * ⌈C₁ * (1 + p / (h : ℝ))⌉)
        ∀ a ∈ cellIndex d (j - 2) (L' - 2), ∀ ξ : Vec d, vecNorm ξ = 1 →
        let z : Vec d := (3 : ℝ) ^ (j - 2) • fun i ↦ (a i : ℝ)
        let F (ω : ℤ → ShellField d) := latticeAverage z n (j - 2) (fun y ↦
          |vecDot (observationVector M n e' obs 0 L' y ω - observationVector M n e' obs z j y ω) ξ| ^ p)
        AEMeasurable F M.P.toMeasure ∧
        (∫⁻ ω, ENNReal.ofReal (F ω) ∂M.P.toMeasure) ^ (1 / p) ≤
          ENNReal.ofReal (C * (p + (h : ℝ)) * Real.sqrt (p * γ)) * S L' ^ (1 / p)) :
    ∃ C₀ C γ₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < C ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (n : ℤ) (e' : Vec d), vecNorm e' = 1 → ∀ obs : Observation d n,
      ∀ g₀ : ℤ, n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
      ∀ k : ℕ, 3 * J ≤ k →
      let h := blockLength γ
      let S := fun j ↦ observationMoment M n e' obs p j 0
      maximalHistory S n g₀ h (k - 1) →
      let L' := ladderScale g₀ h k - ((J : ℤ) + 1) * h
      let j := max (n + 2) (L' - h * ⌈C₁ * (1 + p / (h : ℝ))⌉)
      (∫⁻ ω, ENNReal.ofReal (latticeAverage 0 (j - 2) (L' - 2) (fun z ↦
        latticeAverage z n (j - 2) (fun y ↦
          vecNorm (observationVector M n e' obs 0 L' y ω - observationVector M n e' obs z j y ω) ^ p)))
          ∂M.P.toMeasure) ^ (1 / p) ≤
        ENNReal.ofReal (C * (p + (h : ℝ)) * Real.sqrt (p * γ)) * S L' ^ (1 / p) := by
  obtain ⟨C₀, C, γ₀, hC₀, hC, hγ₀, hγ₀', hcomp⟩ := observation_comparison
  refine ⟨C₀, (d : ℝ) ^ 2 * C, γ₀, hC₀, by positivity, hγ₀, hγ₀', ?_⟩
  intro γ hγ hγmax p hp hrange M hM hR n e' he' obs g₀ hg₀ hg₁ k hk h S hist L' j
  have hh : 0 ≤ h := Int.ceil_nonneg (by positivity)
  have hk' : (J : ℤ) + 1 ≤ k := by exact_mod_cast (show J + 1 ≤ k by omega)
  have hL : n + 2 ≤ L' := by
    dsimp only [L', ladderScale]
    linarith only [hg₀, mul_le_mul_of_nonneg_right hk' hh]
  have hceil : 0 ≤ ⌈C₁ * (1 + p / (h : ℝ))⌉ := Int.ceil_nonneg (by positivity)
  have hj : j ≤ L' := max_le hL (sub_le_self _ (mul_nonneg hh hceil))
  have hn : n ≤ j - 2 := by
    have := le_max_left (n + 2) (L' - h * ⌈C₁ * (1 + p / (h : ℝ))⌉)
    change n + 2 ≤ j at this
    omega
  let α := cellIndex d (j - 2) (L' - 2)
  let β := cellIndex d n (j - 2)
  have ha : α.Finite := Set.finite_of_ncard_ne_zero (by
    change (cellIndex d (j - 2) (L' - 2)).ncard ≠ 0
    rw [Prelim.ncard_cellIndex (by omega : j - 2 ≤ L' - 2)]
    positivity)
  have hb : β.Finite := Set.finite_of_ncard_ne_zero (by
    change (cellIndex d n (j - 2)).ncard ≠ 0
    rw [Prelim.ncard_cellIndex hn]
    positivity)
  let := ha.fintype
  let := hb.fintype
  let z (a : α) : Vec d := (3 : ℝ) ^ (j - 2) • fun i ↦ (a.val i : ℝ)
  let Z (a : α) (b : β) (ω : ℤ → ShellField d) :=
    let y := z a + (3 : ℝ) ^ n • fun i ↦ (b.val i : ℝ)
    observationVector M n e' obs 0 L' y ω - observationVector M n e' obs (z a) j y ω
  let F (a : α) (i : Fin d) (ω : ℤ → ShellField d) := latticeAverage (z a) n (j - 2)
    (fun y ↦ |vecDot (observationVector M n e' obs 0 L' y ω -
      observationVector M n e' obs (z a) j y ω) (Pi.single i 1)| ^ p)
  let R := ENNReal.ofReal (C * (p + (h : ℝ)) * Real.sqrt (p * γ)) * S L' ^ (1 / p)
  have hF (a : α) (i : Fin d) (ω : ℤ → ShellField d) :
      F a i ω = (Fintype.card β : ℝ)⁻¹ * ∑ b, |Z a b ω i| ^ p := by
    simp only [F, Z, latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype,
      vecDot_single_right, div_eq_inv_mul, Set.fintypeCard_eq_ncard, β]
  have hdir (a : α) (i : Fin d) : AEMeasurable (F a i) M.P.toMeasure ∧
      (∫⁻ ω, ENNReal.ofReal (F a i ω) ∂M.P.toMeasure) ^ (1 / p) ≤ R :=
    hcomp γ hγ hγmax p hp hrange M hM hR n e' he' obs g₀ hg₀ hg₁ k hk hist a.val a.property
      (Pi.single i 1) (Algsuperdiff.Section3.Provider.Homogenization.vecNorm_single_one i)
  have hvec := band_average_vector_moment (show 1 ≤ d by omega) M.P.toMeasure p (by linarith)
    Z R F hF (fun a i ↦ (hdir a i).1) (fun a i ↦ (hdir a i).2)
  have he (ω : ℤ → ShellField d) :
      latticeAverage 0 (j - 2) (L' - 2) (fun z ↦
        latticeAverage z n (j - 2) (fun y ↦
          vecNorm (observationVector M n e' obs 0 L' y ω - observationVector M n e' obs z j y ω) ^ p)) =
        (Fintype.card α : ℝ)⁻¹ * ∑ a, (Fintype.card β : ℝ)⁻¹ * ∑ b, vecNorm (Z a b ω) ^ p := by
    simp only [latticeAverage, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype,
      div_eq_inv_mul, zero_add, Set.fintypeCard_eq_ncard, α, β, Z, z]
  simp_rw [he]
  refine hvec.trans_eq ?_
  dsimp only [R]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (d : ℝ) ^ 2)]
  congr 2
  ring

end

end AZCondensed.Slopes
