module

public import AnomalousScaling.Ext.Increment.Recurrence.ChainVector
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.admissibleRange
import AnomalousScaling.Block.Defect12.Pathwise
import AnomalousScaling.Ext.Increment.First
import AnomalousScaling.Ext.Increment.Recurrence.SecondRemainder
import AnomalousScaling.Proof.Recurrence.BlockMeasurable
import AnomalousScaling.Root.Near.Radius
import AnomalousScaling.SecondOrder.Chain23.Shells
import AnomalousScaling.SecondOrder.Crude.Bottom

/-!
# The lowest step of the chain for the increments

AZ, Proposition 14.18, hypothesis (ii) of Lemma 14.8 at the lowest scales
(`sections/14-increments.tex:252-262`): Lemma 14.16 and Hölder's inequality bound the mixed moments
of `𝐡_{V_0(y), y}` and `𝐡_{V_1(y), y} - (1 + T)ᵗ 𝐡_{V_0(y), y}`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.SecondOrder
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

/-- Hölder's inequality with the exponents `4`, `4`, `2`. -/
private theorem chainBase_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E a R : Ω → ℝ} (hE : AEMeasurable E μ) (ha : AEMeasurable a μ)
    (hR : AEMeasurable R μ) (hE₀ : ∀ ω, 0 ≤ E ω) (ha₀ : ∀ ω, 0 ≤ a ω) (hR₀ : ∀ ω, 0 ≤ R ω)
    {p q K A B : ℝ} (hq : 1 ≤ q) (hqp : q ≤ p) (hK : 1 ≤ K) (hA : 0 ≤ A)
    (hEm : ∫⁻ ω, ENNReal.ofReal (E ω) ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal K)
    (ham : ∫⁻ ω, ENNReal.ofReal (a ω) ^ (4 * p) ∂μ ≤ ENNReal.ofReal A)
    (hRm : eLpNorm R (ENNReal.ofReal (4 * q)) μ ≤ ENNReal.ofReal B) :
    ∫⁻ ω, ENNReal.ofReal (E ω * a ω ^ (p - q) * R ω ^ q) ∂μ ≤
      ENNReal.ofReal (K * (1 + A)) * ENNReal.ofReal B ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hpq := sub_nonneg.2 hqp
  have hone {x : ℝ≥0∞} {t : ℝ} (hx : 1 ≤ x) (ht : t ≤ 1) : x ^ t ≤ x :=
    (ENNReal.rpow_le_rpow_of_exponent_le hx ht).trans_eq (ENNReal.rpow_one x)
  have h1 : ∫⁻ ω, (ENNReal.ofReal (a ω) ^ (p - q)) ^ (4 : ℝ) ∂μ ≤ ENNReal.ofReal (1 + A) := by
    refine (lintegral_mono fun ω ↦ (?_ : _ ≤ 1 + ENNReal.ofReal (a ω) ^ (4 * p))).trans ?_
    · rw [← ENNReal.rpow_mul]
      rcases le_total (ENNReal.ofReal (a ω)) 1 with h | h
      · exact (ENNReal.rpow_le_one h (by positivity)).trans le_self_add
      · exact (ENNReal.rpow_le_rpow_of_exponent_le h (by linarith only [hq0])).trans le_add_self
    · rw [lintegral_add_left measurable_const, lintegral_one, measure_univ,
        ENNReal.ofReal_add zero_le_one hA, ENNReal.ofReal_one]
      exact add_le_add_right ham 1
  have h2 : ∫⁻ ω, (ENNReal.ofReal (R ω) ^ q) ^ (4 : ℝ) ∂μ ≤ ENNReal.ofReal B ^ (4 * q) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top
      hR.aestronglyMeasurable, ENNReal.toReal_ofReal (by positivity)] at hRm
    have h := ENNReal.rpow_le_rpow hRm (show 0 ≤ 4 * q by positivity)
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (by positivity), ENNReal.rpow_one] at h
    refine (lintegral_congr fun ω ↦ ?_).le.trans h
    rw [Real.enorm_of_nonneg (hR₀ ω), ← ENNReal.rpow_mul, mul_comm q]
  have h := so_lintegral_holder_442 (ha.ennreal_ofReal.pow_const (p - q))
    (hR.ennreal_ofReal.pow_const q) hE.ennreal_ofReal
  refine (lintegral_congr fun ω ↦ ?_).trans_le (h.trans ?_)
  · rw [ENNReal.ofReal_mul (mul_nonneg (hE₀ ω) (Real.rpow_nonneg (ha₀ ω) _)),
      ENNReal.ofReal_mul (hE₀ ω), ENNReal.ofReal_rpow_of_nonneg (ha₀ ω) hpq,
      ENNReal.ofReal_rpow_of_nonneg (hR₀ ω) hq0.le]
    ring
  · have h3 : (ENNReal.ofReal B ^ (4 * q)) ^ (1 / 4 : ℝ) = ENNReal.ofReal B ^ q := by
      rw [← ENNReal.rpow_mul, show 4 * q * (1 / 4) = q by ring]
    refine (mul_le_mul' (mul_le_mul'
      ((ENNReal.rpow_le_rpow h1 (by norm_num)).trans
        (hone (ENNReal.one_le_ofReal.2 (by linarith only [hA])) (by norm_num)))
      ((ENNReal.rpow_le_rpow h2 (by norm_num)).trans_eq h3))
      ((ENNReal.rpow_le_rpow hEm (by norm_num)).trans
        (hone (ENNReal.one_le_ofReal.2 hK) (by norm_num)))).trans_eq ?_
    rw [mul_right_comm, ← ENNReal.ofReal_mul (by linarith only [hA]), mul_comm (1 + A)]

private theorem chainBase_constant {K C γ q : ℝ} {P : ℝ≥0∞} (hK : 1 ≤ K) (hC : 1 ≤ C)
    (hq : 1 ≤ q) (hP : ENNReal.ofReal (1 / 2) ≤ P) :
    ENNReal.ofReal (K * (1 + C)) * ENNReal.ofReal (C * Real.sqrt (4 * q * γ)) ^ q ≤
      ENNReal.ofReal (8 * C ^ 2 * K * Real.sqrt (q * γ)) ^ q * P := by
  have hq0 := zero_le_one.trans hq
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2 * P := by
    refine le_trans ?_ (mul_le_mul' le_rfl hP)
    rw [← ENNReal.ofReal_mul zero_le_two]
    norm_num
  have h2 : 1 ≤ 4 * C * K := by nlinarith only [hK, hC]
  have h3 : ENNReal.ofReal (K * (1 + C)) * ENNReal.ofReal 2 ≤ ENNReal.ofReal (4 * C * K) ^ q := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine (ENNReal.ofReal_le_ofReal (?_ : _ ≤ 4 * C * K)).trans
      ((ENNReal.rpow_one _).symm.trans_le
        (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_ofReal.2 h2) hq))
    nlinarith only [hK, hC]
  have h4 : Real.sqrt (4 * q * γ) = 2 * Real.sqrt (q * γ) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two]
  calc
    _ ≤ ENNReal.ofReal (K * (1 + C)) * ENNReal.ofReal (C * Real.sqrt (4 * q * γ)) ^ q *
        (ENNReal.ofReal 2 * P) := le_mul_of_one_le_right' h1
    _ = (ENNReal.ofReal (K * (1 + C)) * ENNReal.ofReal 2) *
        ENNReal.ofReal (C * Real.sqrt (4 * q * γ)) ^ q * P := by ring
    _ ≤ ENNReal.ofReal (4 * C * K) ^ q * ENNReal.ofReal (C * Real.sqrt (4 * q * γ)) ^ q * P :=
        mul_le_mul' (mul_le_mul' h3 le_rfl) le_rfl
    _ = _ := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0, ← ENNReal.ofReal_mul (by positivity), h4]
        congr 3
        ring

/-- **The lowest step of the chain** (hypothesis (ii) of Lemma 14.8 at the lowest scales): for
every shift, `𝒟(L₀) ≥ 1/2`, and the mixed moments of the first remainder at every cell are
bounded in terms of an exponential moment of the fresh matrix. -/
theorem exists_increment_chain_base (d : ℕ) (hd : 2 ≤ d) {cstar κ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ} (hp : (γ, p) ∈ admissibleRange κ c γ₀),
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ {r : ℝ} {n : ℤ} (hr : (3 : ℝ) ^ (n - 2) < r ∧ r ≤ (3 : ℝ) ^ (n - 1)) {e e' : Vec d},
      vecNorm e = 1 → ∀ he' : vecNorm e' = 1,
    ∀ ϑ : cube (0 : Vec d) 0,
    let 𝒟 := incrementCellStructure M n r hr ϑ e' he' p hp.2.2.1
    ENNReal.ofReal (1 / 2) ≤ 𝒟 ⟨n + 2, le_rfl⟩ ∧
    ∀ {l : ℤ} (hl : n + 2 ≤ l), n + 3 ≤ l → l ≤ n + 2 + J₀ * blockLength κ γ →
    ∀ (y : Fin d → ℤ) {K : ℝ}, 1 ≤ K →
      (∫⁻ ω, ENNReal.ofReal (Real.exp (4 * p * matrixOperatorNorm (soFresh M le_rfl hl y ω)))
        ∂M.P.toMeasure) ≤ ENNReal.ofReal K →
    ∀ q : ℝ, 1 ≤ q → q ≤ p →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * matrixOperatorNorm (soFresh M le_rfl hl y ω)) *
        vecNorm (incrementChain M le_rfl ϑ hr he' y ω) ^ (p - q) *
        vecNorm (incrementChain M hl ϑ hr he' y ω -
          matVecMul (matTranspose (1 + soFresh M le_rfl hl y ω))
            (incrementChain M le_rfl ϑ hr he' y ω)) ^ q) ∂M.P.toMeasure ≤
        ENNReal.ofReal (C * K * Real.sqrt (q * γ)) ^ q * 𝒟 ⟨n + 2, le_rfl⟩ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨J₁, H⟩ := inc_first d hd cstar hcstar κ hκ
  refine ⟨J₁, fun J j J₀ hJ hj hJ₀ ↦ ?_⟩
  obtain ⟨C, c₀, hC, hc₀, hc₁, H⟩ := H J j J₀ hJ hj hJ₀
  refine ⟨8 * C ^ 2, c₀, by nlinarith only [hC], ⟨hc₀, hc₁⟩, fun c hc ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hγ₁, H⟩ := H c hc.1 hc.2
  refine ⟨γ₀, ⟨hγ₀, hγ₁⟩, ?_⟩
  intro γ p hp M hM hrot r n hr e e' he he' ϑ
  obtain ⟨⟨-, -, -, hhalf⟩, Hb⟩ := H γ p hp M hM hrot r n hr e e' he he' ϑ
  refine ⟨hhalf, fun {l} hl hl3 hlJ y K hK hT q hq hqp ↦ ?_⟩
  have hp0 : 0 < p := two_pos.trans_le hp.2.2.1
  obtain ⟨g, rfl⟩ : ∃ g : ℕ, l = n + 2 + g := ⟨(l - (n + 2)).toNat, by omega⟩
  have hz := sub_soCentre_mem hl y
  have hgeo := (Block.blk_cell_geometry (by omega : n + 3 ≤ n + 2 + (g : ℤ)) hz).2
  have hTs := soFresh_bottom_eq M hl y hgeo
  have hv0 : ∀ h, incrementChain M le_rfl ϑ hr he' y =
      incrementVector M.nu_pos n (n + 2) le_rfl y y h ϑ r hr e' he' := by
    have key : ∀ (y₁ : Fin d → ℤ) (_ : y₁ = y) h₁ h,
        incrementVector M.nu_pos n (n + 2) le_rfl y₁ y h₁ ϑ r hr e' he' =
          incrementVector M.nu_pos n (n + 2) le_rfl y y h ϑ r hr e' he' := by
      rintro y₁ rfl h₁ h
      rfl
    exact fun h ↦ key _ (soCentre_bottom n y) (sub_soCentre_mem le_rfl y) h
  obtain ⟨hint, hmom, hres⟩ := Hb (soCentre n (n + 2 + g) y) g (by omega) (by omega) y hz
  simp only [← hTs, ← hv0] at hint hmom hres
  let : MeasurableSpace.CountablyGenerated (Mat d) :=
    inferInstanceAs (MeasurableSpace.CountablyGenerated (Fin d → Fin d → ℝ))
  have hTm : AEMeasurable (soFresh M le_rfl hl y) M.P.toMeasure :=
    Proof.recurrence_aemeasurable_sigmaIoc (so_chain_fresh_measurable M le_rfl hl y)
  have hTn := ShellField.continuous_matrixOperatorNorm.measurable.comp_aemeasurable hTm
  have hv {l : ℤ} (hl : n + 2 ≤ l) : AEMeasurable (incrementChain M hl ϑ hr he' y) M.P.toMeasure :=
    incrementVector_aemeasurable hd M hl _ y (sub_soCentre_mem hl y) ϑ hr he'
  have hn {f : (ℤ → ShellField d) → Vec d} (hf : AEMeasurable f M.P.toMeasure) :=
    Root.rootNear_continuous_vecNorm.measurable.comp_aemeasurable hf
  refine (chainBase_holder (Real.measurable_exp.comp_aemeasurable (hTn.const_mul (2 * p)))
    (hn (hv le_rfl)) (hn ((hv hl).sub (Proof.recurrence_aemeasurable_transposeMul
      (hTm.const_add 1) (hv le_rfl)))) (fun _ ↦ Real.exp_nonneg _) (fun _ ↦ vecNorm_nonneg _)
    (fun _ ↦ vecNorm_nonneg _) hq hqp hK (zero_le_one.trans hC) ?_ ?_
    (hres (4 * q) (by linarith only [hq]) (by linarith only [hqp, hp0]))).trans
      (chainBase_constant hK hC hq hhalf)
  · refine (lintegral_congr fun ω ↦ ?_).trans_le hT
    simp only [Function.comp_apply]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) zero_le_two, ← Real.exp_mul]
    congr 2
    ring
  · refine (lintegral_congr fun ω ↦ ?_).trans_le
      ((ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω ↦
        Real.rpow_nonneg (vecNorm_nonneg _) _)).symm.trans_le (ENNReal.ofReal_le_ofReal hmom))
    exact ENNReal.ofReal_rpow_of_nonneg (vecNorm_nonneg _) (by positivity)

end AnomalousScaling
