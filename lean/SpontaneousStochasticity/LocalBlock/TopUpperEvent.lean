module

public import SpontaneousStochasticity.LocalBlock.UpperEvent
import all SpontaneousStochasticity.LocalBlock.UpperEvent
import all SpontaneousStochasticity.Blocks.DerivativeMoments
import SpontaneousStochasticity.LocalBlock.AssignmentIndex
import SpontaneousStochasticity.LocalBlock.UpperGrid
import SpontaneousStochasticity.LocalBlock.TriadicAssignment

/-! # The common upper event for the actual local block windows -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization
open scoped ENNReal

private theorem localBlock_upperCenters_card_log {d : ℕ} (hd : 2 ≤ d) {m h : ℤ}
    (hh : 0 < h) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hwidth : (h : ℝ) ≤ (Real.sqrt γ)⁻¹) :
    ∃ S : Finset (Vec d), 2 ≤ S.card ∧
      Real.log (S.card : ℝ) * Real.sqrt γ ≤ 2 * d * Real.log 3 ∧
      (∀ y : Vec d, y ∈ S ↔
        y ∈ openCube 0 ((3 : ℝ) ^ (m + h + 1)) ∧
          ∃ l : Fin d → ℤ, y = (3 : ℝ) ^ m • (fun i => (l i : ℝ))) ∧
      ∀ x ∈ openCube (0 : Vec d) ((3 : ℝ) ^ (m + h + 1)),
        ∃ y ∈ S, x ∈ openCube y ((3 : ℝ) ^ (m + 1)) := by
  obtain ⟨N, hN⟩ := localBlock_exists_odd_triadic_ratio (h + 1) (by omega)
  let a : ℝ := (3 : ℝ) ^ m
  have ha : 0 < a := by dsimp [a]; positivity
  let y (l : Fin d → ℤ) : Vec d := a • fun i => (l i : ℝ)
  have hy : Function.Injective y := by
    intro l l' h
    funext i
    have e := congrFun h i
    change a * (l i : ℝ) = a * (l' i : ℝ) at e
    exact_mod_cast mul_left_cancel₀ ha.ne' e
  classical
  let S := (localBlock_parentGrid d N).image y
  have hcard : S.card = (2 * N + 1) ^ d := by
    rw [Finset.card_image_of_injective _ hy, localBlock_card_parentGrid]
  have hside : (2 * (N : ℝ) + 1) * a = (3 : ℝ) ^ (m + h + 1) := by
    rw [hN]
    dsimp only [a]
    rw [show m + h + 1 = (h + 1) + m by omega]
    exact (zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0) (h + 1) m).symm
  have hs : Real.sqrt γ ≤ 1 := by simpa using Real.sqrt_le_sqrt hγ₁
  have hhs : (h : ℝ) * Real.sqrt γ ≤ 1 :=
    (le_div_iff₀ (Real.sqrt_pos.mpr hγ)).mp (by rwa [one_div])
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · have hN₃ : (3 : ℝ) ≤ 2 * (N : ℝ) + 1 := by
      rw [hN]
      calc
        (3 : ℝ) = 3 ^ (1 : ℤ) := (zpow_one _).symm
        _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hN₃' : 3 ≤ 2 * N + 1 := by exact_mod_cast hN₃
    rw [hcard]
    have hP : (2 * N + 1) ^ 1 ≤ (2 * N + 1) ^ d :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at hP
    omega
  · rw [hcard]
    push_cast
    rw [hN, Real.log_pow, Real.log_zpow]
    have hp : (h + 1 : ℝ) * Real.sqrt γ ≤ 2 := by
      rw [add_mul, one_mul]
      linarith only [hhs, hs]
    calc
      _ = ((h + 1 : ℝ) * Real.sqrt γ) * (d * Real.log 3) := by push_cast; ring
      _ ≤ 2 * (d * Real.log 3) := mul_le_mul_of_nonneg_right hp
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
      _ = _ := by ring
  · intro x
    constructor
    · intro hx
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨?_, l, rfl⟩
      rw [← hside]
      exact (localBlock_upperCenters_mem_iff N ha l).2 hl
    · rintro ⟨hx, l, rfl⟩
      rw [← hside] at hx
      exact Finset.mem_image.mpr ⟨l, (localBlock_upperCenters_mem_iff N ha l).1 hx, rfl⟩
  · intro x hx
    rw [← hside] at hx
    obtain ⟨l, hl, hxl⟩ := localBlock_upperCenters_cover N ha x hx
    refine ⟨y l, Finset.mem_image.mpr ⟨l, hl, rfl⟩, ?_⟩
    rwa [zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_comm]

/-- At fixed cell spacings the simultaneous upper event of lines 461–463
has a Gaussian failure bound. The same maximum controlling this event
controls every scale-`m + 1` window contained in the top parent. -/
theorem localBlock_topUpperEvent (d : ℕ) (hd : 2 ≤ d) (cstar p δ : ℝ)
    (hcs : 0 < cstar) (hp : 1 ≤ p) (hδ : 0 < δ) (k k1 k2 : ℤ)
    (hk : 0 ≤ k) (hk1 : 0 ≤ k1) (hk2 : 3 ≤ k2) :
    ∃ γ₀ C c : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 32 ∧ 0 < C ∧ 0 < c ∧
      ∀ {γ : ℝ}, 0 < γ → γ ≤ γ₀ →
      ∀ {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
        (ν : {v : ℝ // 0 < v}) (m h : ℤ), 4 * (k + k1 + k2) ≤ h →
      (h : ℝ) ≤ (Real.sqrt γ)⁻¹ →
      ∀ (T : Finset (Vec d)), (∀ z ∈ T, z ∈ openCube 0 ((3 : ℝ) ^ (m + h))) →
      ∃ (E : Set (ShellSequence d)) (X : ShellSequence d → ℝ),
        @MeasurableSet _ (Shell.upperSigma m) E ∧
        @Measurable _ ℝ (Shell.upperSigma m) _ X ∧
        eLpNorm X (ENNReal.ofReal p) P.toMeasure ≤ ENNReal.ofReal C ∧
        P.toMeasure.real Eᶜ ≤ Real.exp 1 * Real.exp (-c / γ) ∧
        (∀ ω, 0 ≤ X ω) ∧
        (∀ ω ∈ E, X ω ≤ δ) ∧
        (∀ ω ∈ E, ∀ z ∈ T,
          Blocks.blockDerivativeSize (m + k + k1 + k2 + 3) z
            (Blocks.normalizedUpperBlock P hP ν m h 0 ω) ≤ δ) ∧
        ∀ ω z, openCube z ((3 : ℝ) ^ (m + 1)) ⊆ openCube 0 ((3 : ℝ) ^ (m + h + 1)) →
          Blocks.blockDerivativeSize (m + 1) z (Blocks.normalizedUpperBlock P hP ν m h 0 ω) ≤ 2 * X ω := by
  let L : ℝ := 2 * d * Real.log 3
  let D : ℝ := (3 : ℝ) ^ (k + k1 + k2 + 2) + (3 : ℝ) ^ (2 * (k + k1 + k2 + 2))
  have hL : 0 < L := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    dsimp only [L]
    positivity
  have hD₁ : 1 ≤ (3 : ℝ) ^ (k + k1 + k2 + 2) :=
    one_le_zpow₀ (by norm_num) (by omega)
  have hD : 1 ≤ D := by
    dsimp only [D]
    have hD₂ : (0 : ℝ) ≤ (3 : ℝ) ^ (2 * (k + k1 + k2 + 2)) := by positivity
    linarith
  obtain ⟨γ₀, C, c, hg, hg₁, hC, hc, h⟩ := localBlock_upperEvent d cstar L p δ D hcs hL hp hδ hD
  refine ⟨γ₀, C, c, hg, hg₁, hC, hc, ?_⟩
  intro γ hγ hsmall P hP ν m hwidth hh hcap T hT
  have hγ₁ : γ ≤ 1 := hsmall.trans (hg₁.trans (by norm_num))
  have hwp : 0 < hwidth := by omega
  have hcap' : (hwidth : ℝ) ≤ γ⁻¹ := by
    refine hcap.trans (inv_le_inv₀ (Real.sqrt_pos.mpr hγ) hγ |>.2 ?_)
    exact Real.le_sqrt_of_sq_le (by rw [pow_two]; exact mul_le_of_le_one_right hγ.le hγ₁)
  obtain ⟨S, hSc, hlog, _, hcover⟩ := localBlock_upperCenters_card_log (m := m) hd hwp hγ hγ₁ hcap
  let j := m + k + k1 + k2 + 3
  let Q : Finset (ℤ × Vec d) := T.image fun z => (j, z)
  have hRatio (a : ℤ × Vec d) (ha : a ∈ Q) :
      (3 : ℝ) ^ (a.1 - (m + 1)) + (3 : ℝ) ^ (2 * (a.1 - (m + 1))) ≤ D := by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ha
    change (3 : ℝ) ^ (j - (m + 1)) + (3 : ℝ) ^ (2 * (j - (m + 1))) ≤ D
    rw [show j - (m + 1) = k + k1 + k2 + 2 by dsimp only [j]; omega]
  have hCover (a : ℤ × Vec d) (ha : a ∈ Q) (x : Vec d)
      (hx : x ∈ openCube a.2 ((3 : ℝ) ^ a.1)) :
      ∃ y ∈ S, x ∈ openCube y ((3 : ℝ) ^ (m + 1)) := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    exact hcover x (localBlock_cellWindow_subset_topParent hk hk1 hk2 hh (hT z hz) hx)
  obtain ⟨hE, hX, hnorm, hXδ, htail⟩ :=
    h hγ hsmall hP ν m hwidth hwp hcap' S hSc hlog Q hRatio hCover
  refine ⟨_, _, hE, hX, hnorm, htail, ?_, hXδ, ?_, ?_⟩
  · intro ω
    obtain ⟨y, hy⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    exact (Blocks.blockDerivativeSize_nonneg (m + 1) y _).trans
      (Finset.le_sup' (fun y => Blocks.blockDerivativeSize (m + 1) y
        (Blocks.normalizedUpperBlock P hP ν m hwidth 0 ω)) hy)
  · intro ω hω z hz
    exact hω.2 (j, z) (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
  · intro ω z hz
    let G (y : Vec d) := Blocks.blockDerivativeSize (m + 1) y
      (Blocks.normalizedUpperBlock P hP ν m hwidth 0 ω)
    let X := S.sup' (Finset.card_pos.mp (by omega)) G
    have hb (y : Vec d) (hy : y ∈ S) : G y ≤ X := Finset.le_sup' G hy
    have hgauge := localBlock_coverDerivativeSize (M := X) _
      (localBlock_normalizedUpperBlock_contDiff hP ν m hwidth ω) (m + 1) (m + 1) z S hb
        (fun x hx => hcover x (hz hx))
    simpa only [sub_self, mul_zero, zpow_zero, one_add_one_eq_two] using hgauge

end SpontaneousStochasticity.LocalBlock
