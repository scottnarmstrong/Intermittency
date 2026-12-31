module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Prelim.Defs.Seminorms
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.inviscidSolution
import IntermittentField.Exponents.Conventions.Step.Short
import IntermittentField.Exponents.Oscillation.Main
import IntermittentField.Exponents.Oscillation.Sum.Linear
import IntermittentField.Exponents.Oscillation.Sum.Meas
import IntermittentField.Exponents.Oscillation.Sum.Sum
import IntermittentField.Inviscid.Limit.Solution
import IntermittentField.Genealogy.Descent.Startup

/-!
# Lemma 8.5, Step 2 (08:190-195), on compact subsets of `D`

`∑_z w_z E[M(U_z; u⁰_0[ξ])^p] ≤ C 𝒮⁰_p(J)` for `U_z = z + □_{j₀-J}` in `{|x|_∞ ≤ 1/2 - 3^{-k}/54}`, `z ∈ 3^{-J}ℤ^d`,
`w_z ≤ C₀ 3^{-Jd}` (`exosc_sum_compact`); `exosc_sum` is the case `U_z ⊆ ½D`.
By `exosc_sum_pointwise` the left side is at most `∑_n ρ^n E ∑_{Q ∈ 𝒞_{-J-(n-j₀)}} |Q| |𝔹_Q ξ|^p`, with
`ρ = 3^{-(p+1)/2}`; (e.ex.fixed) bounds the `n`-th term by `C 𝒮⁰_p(J + (n-j₀)_+)`, and (e.ex.short) by
`3^{ξ̄ n} 𝒮⁰_p(J)` with `ξ̄ < p/2`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- **(e.ex.oscsum) on compact subsets** (Lemma 8.5, Step 2): the cubes `U_z` lie in
`{|x|_∞ ≤ 1/2 - 3^{-k}/54}` (in particular in `[-1/2 + 3^{-k}, 1/2 - 3^{-k}]^d`). -/
theorem exosc_sum_compact (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ (k j₀ : ℕ) (C₀ : ℝ), 1 ≤ C₀ → ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 →
      ∀ (J : ℤ) (hJ : 2 ≤ J) (Z : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ),
        (∀ m ∈ Z, 0 ≤ w m ∧ w m ≤ C₀ * (3 : ℝ) ^ (-(J * d : ℤ)) ∧
          cube (latticePt (-J) m) ((j₀ : ℤ) - J) ⊆ Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-(k : ℤ)) / 54)) →
        ∫⁻ ω, ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation (cube (latticePt (-J) m) ((j₀ : ℤ) - J))
            ((j₀ : ℤ) - J) (inviscidSolution 0 ξ ω) ^ p) ∂M.P.toMeasure ≤
          ENNReal.ofReal C * inviscidStructureFn M e' p J hJ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ1, crg1, h1, hc1, HF⟩ := exosc_fixed_compact d hd cstar hcstar κ hκ
  obtain ⟨γ2, crg2, Cs, h2, hc2, hCs, HS⟩ := exconv_short d hd cstar hcstar κ hκ
  obtain ⟨γ3, h3, HL⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  obtain ⟨γ4, h4, HM⟩ := exosc_aemeasurable_cellMatrix d hd cstar hcstar
  obtain ⟨C₁, hC₁, HO⟩ := exosc_osc_pow_le d
  refine ⟨min (min γ1 γ2) (min γ3 γ4), min crg1 crg2, lt_min (lt_min h1 h2) (lt_min h3 h4),
    lt_min hc1 hc2, fun γ hγ hle p hp hpc k j₀ C₀ hC₀ ↦ ?_⟩
  set W : Set (Vec d) := Metric.closedBall 0 (1 / 2 - (3 : ℝ) ^ (-(k : ℤ)) / 54) with hWd
  simp only [le_min_iff] at hle
  obtain ⟨⟨hle1, hle2⟩, hle3, hle4⟩ := hle
  have hbl : (0 : ℝ) ≤ blockLength κ γ := by
    exact_mod_cast Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have hX : 0 ≤ (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg hγ.le hbl) _
  obtain ⟨Cf, hCf, HF'⟩ := HF γ hγ hle1 p hp (hpc.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hX)) k
  obtain ⟨hξ, Cp, hCp, HS'⟩ := HS γ hγ hle2 p hp (hpc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hX))
  obtain ⟨α, -, HL'⟩ := HL γ hγ hle3
  have hp0 : 0 ≤ p := by linarith
  set ξb : ℝ := γ * growthExponent d p * (1 + Cs / blockLength κ γ) with hξb
  set ξp : ℝ := max ξb 0 with hξp
  have hξp1 : ξp < p / 2 := max_lt hξ (by linarith)
  set ρ : ℝ := (3 : ℝ) ^ (-((p + 1) / 2)) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) _
  set q : ℝ := (3 : ℝ) ^ (ξp - (p + 1) / 2) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1q : 0 < 1 - q := by linarith
  set r : ℝ := (3 : ℝ) ^ (-(1 / 2 : ℝ)) with hr
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hK0 : 0 < C₁ ^ p * ((1 - r)⁻¹) ^ (p - 1) :=
    mul_pos (Real.rpow_pos_of_pos hC₁ _) (Real.rpow_pos_of_pos (inv_pos.2 (by linarith)) _)
  have hC₀0 : 0 ≤ C₀ := by linarith
  refine ⟨C₁ ^ p * ((1 - r)⁻¹) ^ (p - 1) * (C₀ * Cf * Cp * (1 - q)⁻¹),
    mul_pos hK0 (mul_pos (mul_pos (mul_pos (by linarith) hCf) hCp) (inv_pos.2 h1q)),
    fun M hM hrot e' ξ he' hξn J hJ Z w hZ ↦ ?_⟩
  set μ := M.P.toMeasure with hμ
  have hlin : ∀ᵐ ω ∂μ, inviscidSolution 0 ξ ω =
      fun x ↦ ∑ k, ξ k * inviscidSolution 0 (Pi.single k 1) ω x :=
    (HL' M hM hrot).2.mono fun ω h ↦ exosc_linear_sum (U := fun ξ ↦ inviscidSolution 0 ξ ω) (fun a b ξ η ↦ h 0 a b ξ η) ξ
  have hball : W ⊆ cube 0 0 := fun x hx ↦ by
    rw [mem_cube_iff_norm_sub_lt, sub_zero, zpow_zero]
    have := mem_closedBall_zero_iff.1 hx
    have : (0 : ℝ) < (3 : ℝ) ^ (-(k : ℤ)) := zpow_pos (by norm_num) _
    linarith
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation
      (cube (latticePt (-J) m) ((j₀ : ℤ) - J)) ((j₀ : ℤ) - J) (inviscidSolution 0 ξ ω) ^ p) ≤
      ENNReal.ofReal (C₁ ^ p * ((1 - r)⁻¹) ^ (p - 1)) * ∑' n : ℕ,
        ENNReal.ofReal (ρ ^ n * (C₀ * exoscCells W ω ξ p (J + ((n - j₀ : ℕ) : ℤ)))) := by
    filter_upwards [hlin] with ω hω
    exact exosc_sum_pointwise hp j₀ J W hball Z w hC₀0 (fun m hm ↦ (hZ m hm).1) (fun m hm ↦ (hZ m hm).2.1)
      (fun m hm ↦ (hZ m hm).2.2) ξ ω hω
      (fun z ↦ HO p hp _ z _ (continuous_inviscidSolution 0 ξ ω) j₀)
  have hmeasC : ∀ n : ℤ, 2 ≤ n → AEMeasurable (fun ω ↦ ENNReal.ofReal (exoscCells W ω ξ p n)) μ := by
    intro n hn
    refine ENNReal.measurable_ofReal.comp_aemeasurable ?_
    unfold exoscCells
    simp only [finsum_mem_eq_finite_toFinset_sum _ (exosc_finite_cellsIn (d := d) n W)]
    refine Finset.aemeasurable_fun_sum _ fun y hy ↦ ?_
    have hy' := (exosc_finite_cellsIn (d := d) n W).mem_toFinset.1 hy
    have hv : Continuous fun B : Mat d ↦ vecNorm (matVecMul B ξ) := by
      unfold vecNorm matVecMul; fun_prop
    have hc : Continuous fun B : Mat d ↦ (3 : ℝ) ^ (-(n * d : ℤ)) * vecNorm (matVecMul B ξ) ^ p :=
      continuous_const.mul (hv.rpow_const fun _ ↦ Or.inr hp0)
    have hsub : cube (latticePt (-n) y) (-n) ⊆ cube 0 0 := by
      have h := hy'.1
      rwa [← gndesc_cellIndex_eq (by omega : -n ≤ 0)] at h
    exact HM γ hγ hle4 M hM hrot (-n) y hsub _ hc
  have hSJ := (HS' M hM hrot e' he' J hJ 0)
  set s : ℝ := (inviscidStructureFn M e' p J hJ).toReal with hs
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hsplit : ∀ (n : ℕ) (c : ℝ), ENNReal.ofReal (ρ ^ n * (C₀ * c)) =
      ENNReal.ofReal (ρ ^ n * C₀) * ENNReal.ofReal c := fun n c ↦ by
    rw [← mul_assoc]
    exact ENNReal.ofReal_mul (mul_nonneg (pow_pos hρ0 n).le hC₀0)
  have hterm : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (ρ ^ n * (C₀ * exoscCells W ω ξ p
      (J + ((n - j₀ : ℕ) : ℤ)))) ∂μ ≤ ENNReal.ofReal (C₀ * Cf * Cp * s * q ^ n) := by
    intro n
    set t : ℕ := n - j₀ with ht
    have hk : 2 ≤ J + (t : ℤ) := by omega
    have hρn : ρ ^ n = (3 : ℝ) ^ (-((p + 1) / 2) * n) := by
      rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hqn : q ^ n = (3 : ℝ) ^ ((ξp - (p + 1) / 2) * n) := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hSt := HS' M hM hrot e' he' (J + t) hk 0
    have hSt' := HS' M hM hrot e' he' J hJ t
    have hxp : ξb * t ≤ ξp * n := by
      have h1 : ξb ≤ ξp := le_max_left _ _
      have h2 : (t : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n j₀
      have h3 : 0 ≤ ξp := le_max_right _ _
      calc ξb * t ≤ ξp * t := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
        _ ≤ ξp * n := mul_le_mul_of_nonneg_left h2 h3
    have hkey : ρ ^ n * (3 : ℝ) ^ (ξb * t) ≤ q ^ n := by
      rw [hρn, hqn]
      calc (3 : ℝ) ^ (-((p + 1) / 2) * n) * (3 : ℝ) ^ (ξb * t) ≤
          (3 : ℝ) ^ (-((p + 1) / 2) * n) * (3 : ℝ) ^ (ξp * n) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hxp)
              (Real.rpow_nonneg (by norm_num) _)
        _ = (3 : ℝ) ^ ((ξp - (p + 1) / 2) * n) := by
            rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hStr : (inviscidStructureFn M e' p (J + t) hk).toReal ≤ Cp * (3 : ℝ) ^ (ξb * t) * s := hSt'.2.2
    have hfin : inviscidStructureFn M e' p (J + t) hk ≠ ⊤ := hSt.2.1.ne
    have h1 := HF' M hM hrot e' ξ he' hξn (J + t) hk W subset_rfl
    calc ∫⁻ ω, ENNReal.ofReal (ρ ^ n * (C₀ * exoscCells W ω ξ p (J + ((n - j₀ : ℕ) : ℤ)))) ∂μ
        = ENNReal.ofReal (ρ ^ n * C₀) * ∫⁻ ω, ENNReal.ofReal (exoscCells W ω ξ p (J + t)) ∂μ := by
          simp only [hsplit]
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (ρ ^ n * C₀) * (ENNReal.ofReal Cf * inviscidStructureFn M e' p (J + t) hk) :=
          mul_le_mul' le_rfl h1
      _ ≤ ENNReal.ofReal (ρ ^ n * C₀) * (ENNReal.ofReal Cf *
            ENNReal.ofReal (Cp * (3 : ℝ) ^ (ξb * t) * s)) := by
          gcongr
          rw [← ENNReal.ofReal_toReal hfin]
          exact ENNReal.ofReal_le_ofReal hStr
      _ = ENNReal.ofReal (ρ ^ n * C₀ * (Cf * (Cp * (3 : ℝ) ^ (ξb * t) * s))) := by
          rw [← ENNReal.ofReal_mul hCf.le, ← ENNReal.ofReal_mul (mul_nonneg (pow_pos hρ0 n).le hC₀0)]
      _ ≤ ENNReal.ofReal (C₀ * Cf * Cp * s * q ^ n) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc ρ ^ n * C₀ * (Cf * (Cp * (3 : ℝ) ^ (ξb * t) * s))
              = (C₀ * Cf * Cp * s) * (ρ ^ n * (3 : ℝ) ^ (ξb * t)) := by ring
            _ ≤ (C₀ * Cf * Cp * s) * q ^ n :=
              mul_le_mul_of_nonneg_left hkey (mul_nonneg (mul_nonneg (mul_nonneg hC₀0 hCf.le) hCp.le) hs0)
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω ↦ ENNReal.ofReal (ρ ^ n * (C₀ * exoscCells W ω ξ p
      (J + ((n - j₀ : ℕ) : ℤ))))) μ := fun n ↦ by
    simp only [hsplit]
    exact (hmeasC _ (by omega)).const_mul _
  have hSfin : inviscidStructureFn M e' p J hJ ≠ ⊤ := hSJ.2.1.ne
  have hgeo : ∑' n : ℕ, ENNReal.ofReal (C₀ * Cf * Cp * s * q ^ n) =
      ENNReal.ofReal (C₀ * Cf * Cp * s * (1 - q)⁻¹) := by
    have hc : 0 ≤ C₀ * Cf * Cp * s := mul_nonneg (mul_nonneg (mul_nonneg hC₀0 hCf.le) hCp.le) hs0
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg hc (pow_pos hq0 n).le)
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left _), tsum_mul_left,
      tsum_geometric_of_lt_one hq0.le hq1]
  calc ∫⁻ ω, ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation (cube (latticePt (-J) m) ((j₀ : ℤ) - J))
          ((j₀ : ℤ) - J) (inviscidSolution 0 ξ ω) ^ p) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (C₁ ^ p * ((1 - r)⁻¹) ^ (p - 1)) * ∑' n : ℕ,
        ENNReal.ofReal (ρ ^ n * (C₀ * exoscCells W ω ξ p (J + ((n - j₀ : ℕ) : ℤ)))) ∂μ :=
        lintegral_mono_ae hpt
    _ = ENNReal.ofReal (C₁ ^ p * ((1 - r)⁻¹) ^ (p - 1)) * ∑' n : ℕ,
        ∫⁻ ω, ENNReal.ofReal (ρ ^ n * (C₀ * exoscCells W ω ξ p (J + ((n - j₀ : ℕ) : ℤ)))) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_tsum hmeas]
    _ ≤ ENNReal.ofReal (C₁ ^ p * ((1 - r)⁻¹) ^ (p - 1)) *
        ∑' n : ℕ, ENNReal.ofReal (C₀ * Cf * Cp * s * q ^ n) :=
        mul_le_mul' le_rfl (ENNReal.tsum_le_tsum hterm)
    _ = ENNReal.ofReal (C₁ ^ p * ((1 - r)⁻¹) ^ (p - 1) * (C₀ * Cf * Cp * (1 - q)⁻¹)) *
        ENNReal.ofReal s := by
        rw [hgeo, ← ENNReal.ofReal_mul hK0.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ = ENNReal.ofReal (C₁ ^ p * ((1 - r)⁻¹) ^ (p - 1) * (C₀ * Cf * Cp * (1 - q)⁻¹)) *
        inviscidStructureFn M e' p J hJ := by
        rw [hs, ENNReal.ofReal_toReal hSfin]

theorem exosc_sum (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ (j₀ : ℕ) (C₀ : ℝ), 1 ≤ C₀ → ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d, IsShellModel M γ cstar →
      IsRotationInvariant M → ∀ e' ξ : Vec d, vecNorm e' = 1 → vecNorm ξ = 1 →
      ∀ (J : ℤ) (hJ : 2 ≤ J) (Z : Finset (Fin d → ℤ)) (w : (Fin d → ℤ) → ℝ),
        (∀ m ∈ Z, 0 ≤ w m ∧ w m ≤ C₀ * (3 : ℝ) ^ (-(J * d : ℤ)) ∧
          cube (latticePt (-J) m) ((j₀ : ℤ) - J) ⊆ Metric.ball (0 : Vec d) (1 / 4)) →
        ∫⁻ ω, ENNReal.ofReal (∑ m ∈ Z, w m * cubeOscillation (cube (latticePt (-J) m) ((j₀ : ℤ) - J))
            ((j₀ : ℤ) - J) (inviscidSolution 0 ξ ω) ^ p) ∂M.P.toMeasure ≤
          ENNReal.ofReal C * inviscidStructureFn M e' p J hJ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γB, crg, hγB, hcrg, H⟩ := exosc_sum_compact d hd cstar hcstar κ hκ
  refine ⟨γB, crg, hγB, hcrg, fun γ hγ hle p hp hpc j₀ C₀ hC₀ ↦ ?_⟩
  obtain ⟨C, hC, H'⟩ := H γ hγ hle p hp hpc 0 j₀ C₀ hC₀
  refine ⟨C, hC, fun M hM hrot e' ξ he' hξ J hJ Z w hZ ↦
    H' M hM hrot e' ξ he' hξ J hJ Z w fun m hm ↦ ⟨(hZ m hm).1, (hZ m hm).2.1,
      (hZ m hm).2.2.trans (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by norm_num)))⟩⟩

end IntermittentField
