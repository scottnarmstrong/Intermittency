module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import ScalarMultifractal.Forced.Recursion.Contraction
import AnomalousScaling.Model.CellPartition.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import ScalarMultifractal.ExceptionalLeaves.Volume
import ScalarMultifractal.Forced.Recursion.Average
import ScalarMultifractal.Forced.Recursion.Main
import ScalarMultifractal.Forced.Recursion.Rate
import ScalarMultifractal.WeightedRecursion.Main
import ScalarMultifractal.WeightedRecursion.Parameters

/-! # The fractional moment of the forced scalar (Proposition 13.6(c))

Source: `sections/14-forced.tex:255`. For `I₀ = z + □_{-2}`, `N = K M_b + 2` and
`α₁ = (2γ/(d+2))(1 - 2ε/5)`, `E ⨍_{P ∈ C_{-N}(I₀)} y_P^q ≤ C 3^{-α₁(1-q)N}`, uniformly in the
viscosities `ν` with `ϱ_{2-N}(ν) ≤ 1/h`. The proof gives a majorant `B`, measurable for the
completed law, with this mean which bounds the average for almost every sample; the energies need
not be measurable. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.WeightedRecursion
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The mean of the majorant `A e^{c X²} + v^{1-q} Y`. -/
private theorem lintegral_majorant_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {c q A Y a : ℝ} {X v : Ω → ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hA : 0 ≤ A) (hY : 0 ≤ Y)
    (ha : 0 ≤ a)
    (hXm : AEMeasurable X μ) (hvm : AEMeasurable v μ)
    (hX : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω ^ 2)) ∂μ ≤ 2)
    (hv : ∫⁻ ω, ENNReal.ofReal (v ω) ∂μ ≤ ENNReal.ofReal a) :
    AEMeasurable (fun ω ↦ ENNReal.ofReal (A * Real.exp (c * X ω ^ 2)) +
      ENNReal.ofReal (v ω) ^ (1 - q) *
      ENNReal.ofReal Y) μ ∧
    ∫⁻ ω, ENNReal.ofReal (A * Real.exp (c * X ω ^ 2)) + ENNReal.ofReal (v ω) ^ (1 - q) *
      ENNReal.ofReal Y ∂μ ≤
      ENNReal.ofReal (2 * A + a ^ (1 - q) * Y) := by
  have h1q : 0 ≤ 1 - q := (sub_pos.2 hq.2).le
  have hm : AEMeasurable (fun ω ↦ ENNReal.ofReal (Real.exp (c * X ω ^ 2))) μ :=
    ((hXm.pow_const 2).const_mul c).exp.ennreal_ofReal
  have hm₂ : AEMeasurable (fun ω ↦ ENNReal.ofReal (v ω) ^ (1 - q)) μ :=
    hvm.ennreal_ofReal.pow_const _
  simp only [ENNReal.ofReal_mul hA]
  refine ⟨(hm.const_mul _).add (hm₂.mul_const _), ?_⟩
  have hJ : ∫⁻ ω, ENNReal.ofReal (v ω) ^ (1 - q) ∂μ ≤ ENNReal.ofReal a ^ (1 - q) := by
    have h := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
      (g := fun _ ↦ 1) hvm.ennreal_ofReal aemeasurable_const h1q
      hq.1.le (sub_add_cancel 1 q)
    simp only [ENNReal.one_rpow, mul_one, lintegral_one, measure_univ] at h
    exact h.trans (ENNReal.rpow_le_rpow hv h1q)
  rw [lintegral_add_left' (hm.const_mul _), lintegral_const_mul'' _ hm, lintegral_mul_const'' _ hm₂,
    ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ a ^ (1 - q)),
    ← ENNReal.ofReal_rpow_of_nonneg ha h1q, mul_comm (2 : ℝ), ENNReal.ofReal_mul hA,
      ENNReal.ofReal_ofNat]
  gcongr

/-- `1/h ≤ 1` for an integer `h`. -/
private theorem one_div_intCast_le_one (h : ℤ) : 1 / (h : ℝ) ≤ 1 := by
  rcases le_or_gt h 0 with h0 | h0
  · exact (one_div_nonpos.2 (Int.cast_nonpos.2 h0)).trans zero_le_one
  · exact (div_le_one (Int.cast_pos.2 h0)).2 (by exact_mod_cast h0)

/-- The constant of the mean: the good leaves at the rate `w₁ = (1 - ε/5) ϖ`, the bad ones at the
rate `2 (1 - q) Λ`. -/
private theorem majorant_rate {β w₁ q Λ C₀ Y A₀ ρ₁ : ℝ} {T K : ℕ} (hK : 2 ≤ K)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hΛ : 0 ≤ Λ) (h₁ : β * T * Real.log 3 ≤ w₁) (h₂ : w₁ ≤ 2 * (1 - q) * Λ) (hC₀ : 0 ≤ C₀)
    (hY : 0 ≤ Y) (hA₀ : 0 ≤ A₀)
    (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ Real.exp (-w₁)) :
    2 * (2 * ρ₁ ^ (K - 2) * (C₀ * (Y + A₀))) + (16 * Real.exp (-(2 * Λ * K))) ^ (1 - q) * Y ≤
      (4 * C₀ * (Y + A₀) + 16 * Y + 1) * (3 : ℝ) ^ (β * (2 + 2 * T)) *
        (3 : ℝ) ^ (-(β * ((2 + K * T : ℤ) : ℝ))) := by
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  have hr := exp_pow_le_rate hK h₁
  set r := (3 : ℝ) ^ (β * (2 + 2 * T)) * (3 : ℝ) ^ (-(β * ((2 + K * T : ℤ) : ℝ))) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hgood : ρ₁ ^ (K - 2) ≤ r := (pow_le_pow_left₀ hρ₁ hρ _).trans hr
  have hbad : (16 * Real.exp (-(2 * Λ * K))) ^ (1 - q) ≤ 16 * r := by
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
    refine mul_le_mul
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hq.1])).trans_eq
      (Real.rpow_one _)) (le_trans ?_ hr) (Real.exp_pos _).le (by norm_num)
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have hK' : ((K - 2 : ℕ) : ℝ) ≤ K := Nat.cast_le.2 (Nat.sub_le _ _)
    have a := mul_le_mul_of_nonneg_left h₂ (K - 2 : ℕ).cast_nonneg
    have b := mul_le_mul_of_nonneg_right hK' (by positivity : 0 ≤ 2 * (1 - q) * Λ)
    linarith only [a, b]
  have a := mul_le_mul_of_nonneg_right hgood (by positivity : 0 ≤ 4 * (C₀ * (Y + A₀)))
  have b := mul_le_mul_of_nonneg_right hbad hY
  rw [mul_assoc (4 * C₀ * (Y + A₀) + 16 * Y + 1), ← hrdef]
  linarith only [a, b, hr0]

/-- **The fractional moment, with a majorant.** For `q ∈ [1 - ε/50, 1)` there are `Λ`, `b` and a
threshold `γ₁`, which depend only on the data, `ε` and `q`; with `M = ⌊Λ/(γ log 3)⌋`,
`M_b = M + b + 2` and `N = K M_b + 2`, `K ≥ 10`, there is a function `B`, measurable for the
completed law, with `E B ≤ C 3^{-α₁(1-q)N}` which bounds the average of `y_P^q` over the cells `P`
of scale `-N` of `z + □_{-2}` for almost every sample. `C` depends on the data, `ε`, `q`, `γ`, `λ`
and on bounds of `‖f‖₂` and `‖f‖_∞`, and not on `ν`, `z`, `K` or the law. -/
theorem exists_forced_moment_majorant (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) {ε q : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hqε : 1 - ε / 50 ≤ q) (hq1 : q < 1) :
    ∃ (Λ : ℝ) (b : ℕ) (γ₁ : ℝ), 1 ≤ Λ ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 256 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ → ∀ lam c F : ℝ, 0 < lam → 0 ≤ c → 0 ≤ F →
      ∃ C : ℝ, 0 < C ∧
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Fin d → ℤ) (K : ℕ), 10 ≤ K →
    let N : ℤ := 2 + K * (⌊Λ / (γ * Real.log 3)⌋₊ + b + 2 : ℕ)
    molecularRatio M.nu γ cstar (2 - N) ≤ 1 / blockLength κ γ →
    ∃ B : (ℤ → ShellField d) → ℝ≥0∞, AEMeasurable B M.P.toMeasure ∧
      ∫⁻ ω, B ω ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * (3 : ℝ) ^ (-(2 * γ / (d + 2) * (1 - 2 * ε / 5) * (1 - q) * (N : ℝ)))) ∧
      ∀ᵐ ω ∂M.P.toMeasure,
        ∀ (hω : ω ∈ OmegaReg d γ) (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
        (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
          Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
        ‖f‖ ≤ F → (∀ᵐ x, |f x| ≤ c) → isWholeSpaceWeakResolvent hγ ⟨ω, hω⟩ ⟨M.nu,
          M.nu_pos⟩ lam f u →
        ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
          cellDissipation M.nu u.2 (cube (latticePt (-2) z + latticePt (-N) y) (-N)) ^ q) ≤
            B ω := by
  classical
  have : NeZero d := ⟨by lia⟩
  have hq : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith only [hqε, hε.2], hq1⟩
  obtain ⟨k, εs, Cexc, Ccmp, S, γa, -, hεs, -, hCcmp, hS, hγa, Hrec⟩ :=
    forced_recursion d hd hcstar.1
  obtain ⟨Λ, hΛ, hP2, b, hb, hP3, -, ε₂, hε₂, hexc, hP4⟩ := exists_parameters (d := d) k Cexc 1 Ccmp
    hεs.1 hq hε.1
  have hexc' : Cexc * b * ε₂ ≤ 1 := by linarith only [hexc]
  obtain ⟨γb, hγb, Hvol⟩ := ExceptionalLeaves.exceptional_volume_le d hd cstar hcstar κ hκ q hq ε hε
    Λ hΛ b ε₂ hε₂.1
  obtain ⟨γ₁, hγ₁, hle₁, hle₂, Hγ⟩ := exists_forced_gamma (by lia : 1 ≤ d) hq.1 hε.1 hΛ b
    (lt_min hγa hγb)
  obtain ⟨c₀, hc₀, Hgauss⟩ := farShellSum_gaussian d
  obtain ⟨C₀, hC₀, HC₀⟩ := exp_rpow_mul_le (shellConstant_nonneg d b Λ q) hc₀ hq
  refine ⟨Λ, b, γ₁, hΛ, hγ₁, hle₂, fun γ hγ hγ1 lam c F hlam hc hF ↦ ?_⟩
  obtain ⟨hP7, hdepth, hMΛ, hMb⟩ := Hγ γ hγ.1 hγ1
  set Mdep : ℕ := ⌊Λ / (γ * Real.log 3)⌋₊
  obtain ⟨hrate₁, hrate₂⟩ := forced_block_rate d hε hqε hq1 (zero_le_one.trans hΛ) hγ.1 hMΛ hMb
  set β := 2 * γ / (d + 2) * (1 - 2 * ε / 5) * (1 - q)
  set A₀ := sourceConstant d Ccmp ε₂ q S c
  have hA₀ : 0 ≤ A₀ := sourceConstant_nonneg d (zero_le_one.trans hCcmp) hε₂.1.le hS
  set Y₀ := (cubeVolume (originCube d (-2)))⁻¹ * ((4 * lam)⁻¹ * F ^ 2)
  have hV : 0 ≤ (cubeVolume (originCube d (-2)))⁻¹ := (inv_pos.2 (cubeVolume_pos _)).le
  have hY₀ : 0 ≤ Y₀ := by positivity
  have hYq := Real.rpow_nonneg hY₀ q
  refine ⟨(4 * C₀ * (Y₀ ^ q + A₀) + 16 * Y₀ ^ q + 1) *
    (3 : ℝ) ^ (β * (2 + 2 * (Mdep + b + 2 : ℕ))), by positivity, ?_⟩
  intro M hM hrot z K hK N hmol
  obtain ⟨hvm, hv⟩ := Hvol γ hγ.1 (hγ1.trans (hle₁.trans (min_le_right _ _))) M hM hrot 2 z
    zero_le_two K hK hmol
  have hG := Hgauss M z
  rw [hM.1] at hG
  obtain ⟨hfar, hXm, hX⟩ := hG
  obtain ⟨-, hρ⟩ := recursionRate_bounds (by lia : 1 ≤ d) hCcmp (zero_le_one.trans hΛ) hq hε hP2
  set ρ₁ := 2 * recursionRate d Ccmp Λ q ^ (1 - ε / 10)
  have hρ₁ : 0 ≤ ρ₁ := by
    have : 0 ≤ recursionRate d Ccmp Λ q := by unfold recursionRate; positivity
    positivity
  obtain ⟨hBm, hB⟩ := lintegral_majorant_le (μ := M.P.toMeasure)
    (A := 2 * ρ₁ ^ (K - 2) * (C₀ * (Y₀ ^ q + A₀)))
    (Y := Y₀ ^ q) hq (by positivity) hYq (by positivity) hXm hvm hX hv
  refine ⟨_, hBm, hB.trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · exact majorant_rate (by lia) hq (zero_le_one.trans hΛ) hrate₁ hrate₂ hC₀.le hYq hA₀ hρ₁ hρ
  filter_upwards [hfar] with ω hω₁ hω f u hfF hfc hu
  have hy (Q : Set (Vec d)) : 0 ≤ cellDissipation M.nu u.2 Q := cellDissipation_nonneg M.nu_pos _ Q
  have hroot : cellDissipation M.nu u.2 (cube (latticePt (-2) z) (-2)) ≤ Y₀ :=
    (cellDissipation_le hd hγ ⟨ω, hω⟩ ⟨M.nu, M.nu_pos⟩ hlam f u hu _ _).trans
      (by simp only [Y₀]; gcongr)
  have hgood := Hrec M hM (hγ1.trans (hle₁.trans (min_le_left _ _))) b ε ε₂ q Λ hε hb hε₂ hexc' hq
    (zero_le_one.trans hΛ) hP2 hP3 hP4 hP7 Mdep hdepth hγ hω hlam hc f u hu hfc z K (by lia)
    (hmol.trans (one_div_intCast_le_one _)) hω₁
  have hN : -N ≤ -2 := by simp only [N]; lia
  refine (average_le_good_add_bad (finite_cellIndex d (-N) (-2)) hq
    (fun y ↦ IsGoodLeaf M γ q Λ ε₂ (ε / 10) b Mdep 2 z K (latticePt (-2) z + latticePt (-N) y) ω)
    (y := fun y ↦ cellDissipation M.nu u.2 (cube (latticePt (-2) z + latticePt (-N) y) (-N)))
      fun _ ↦ hy _).trans ?_
  refine add_le_add (ENNReal.ofReal_le_ofReal (hgood.trans ?_)) (mul_le_mul' le_rfl ?_)
  · have h₁ := HC₀ (farShellSum γ z ω) (Y₀ ^ q) A₀ (farShellSum_nonneg γ z ω) hYq hA₀
    have h₂ := mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow (hy _) hroot hq.1.le)
      (le_refl (A₀ * (1 + farShellSum γ z ω ^ (2 * q)))))
      (Real.exp_pos (shellConstant d b Λ q * farShellSum γ z ω ^ (2 * q))).le
    have h₃ := mul_le_mul_of_nonneg_left (h₂.trans h₁) (by positivity : 0 ≤ 2 * ρ₁ ^ (K - 2))
    linarith only [h₃]
  · rw [← cellDissipation_eq_cellAvg M.nu u.2 _ hN, ENNReal.ofReal_rpow_of_nonneg (hy _) hq.1.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hy _) hroot hq.1.le)

/-- **The fractional moment of the energies of the viscous scalar**, uniformly in `ν` with
`ϱ_{2-N}(ν) ≤ 1/h`: `E ⨍_{P ∈ C_{-N}(z + □_{-2})} y_P^q ≤ C 3^{-α₁(1-q)N}`,
`α₁ = (2γ/(d+2))(1 - 2ε/5)`, for the resolvents of the sample and for those of the reversed sample
`-ω`, which has the same law. -/
theorem forced_fractional_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) {ε q : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hqε : 1 - ε / 50 ≤ q) (hq1 : q < 1) :
    ∃ (Λ : ℝ) (b : ℕ) (γ₁ : ℝ), 1 ≤ Λ ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 256 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γ₁ → ∀ lam c : ℝ, 0 < lam → 0 ≤ c →
    ∀ f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))), (∀ᵐ x, |f x| ≤ c) → ∃ C : ℝ, 0 < C ∧
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Fin d → ℤ) (K : ℕ), 10 ≤ K →
    let N : ℤ := 2 + K * (⌊Λ / (γ * Real.log 3)⌋₊ + b + 2 : ℕ)
    ∀ ν : {v : ℝ // 0 < v}, molecularRatio ν.1 γ cstar (2 - N) ≤ 1 / blockLength κ γ →
    ∀ g : (ℤ → ShellField d) → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)),
    ((∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ω ∈ OmegaReg d γ,
      isWholeSpaceWeakResolvent hγ ⟨ω, hω⟩ ν lam f (g ω)) ∨
      ∀ᵐ ω ∂M.P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ,
        isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam f (g ω)) →
    ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
        cellDissipation ν.1 (g ω).2 (cube (latticePt (-2) z + latticePt (-N) y) (-N)) ^ q)
          ∂M.P.toMeasure ≤
      ENNReal.ofReal (C * (3 : ℝ) ^ (-(2 * γ / (d + 2) * (1 - 2 * ε / 5) * (1 - q) * (N : ℝ))))
        := by
  obtain ⟨Λ, b, γ₁, hΛ, hγ₁, hle, H⟩ := exists_forced_moment_majorant d hd cstar hcstar κ
    hκ hε hqε hq1
  refine ⟨Λ, b, γ₁, hΛ, hγ₁, hle, fun γ hγ hγ1 lam c hlam hc f hf ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H γ hγ hγ1 lam c ‖f‖ hlam hc (norm_nonneg f)
  refine ⟨C, hC, ?_⟩
  intro M hM hrot z K hK N ν hmol g hg
  obtain ⟨B, hBm, hB, hae⟩ := H { M with nu := ν.1, nu_pos := ν.2 } hM hrot z K hK hmol
  change AEMeasurable B M.P.toMeasure at hBm
  change ∫⁻ ω, B ω ∂M.P.toMeasure ≤ _ at hB
  change ∀ᵐ ω ∂M.P.toMeasure, _ at hae
  rcases hg with hg | hg
  · refine (lintegral_mono_ae ?_).trans hB
    filter_upwards [hae, hg] with ω h ⟨hω, hu⟩
    exact h hω f (g ω) le_rfl hf hu
  · have hP : MeasurePreserving ShellField.negateSequence M.P.toMeasure M.P.toMeasure :=
      ⟨ShellField.measurable_negateSequence, congrArg ProbabilityMeasure.toMeasure M.J3.negation⟩
    have hB' : ∫⁻ ω, B (ShellField.negateSequence ω) ∂M.P.toMeasure = ∫⁻ ω, B ω ∂M.P.toMeasure := by
      have h := lintegral_map' (μ := M.P.toMeasure) (g := ShellField.negateSequence)
        (by rwa [hP.map_eq])
        hP.measurable.aemeasurable
      rw [← h, hP.map_eq]
    refine (lintegral_mono_ae ?_).trans (hB'.trans_le hB)
    filter_upwards [hP.quasiMeasurePreserving.ae hae, hg] with ω h ⟨hω, hu⟩
    exact h hω f (g ω) le_rfl hf hu

end ScalarMultifractal.Forced
