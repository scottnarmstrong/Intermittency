module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Levels.Parent.Viscous
import AnomalousScaling.Common.Range.Arithmetic
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Corollaries.LLN.Facts
import IntermittentField.Exponents.Joining.Main.Limit
import QuenchedIntermittency.Lower.Main.GoodScale
import ScalarMultifractal.Levels.OneParent.Assembly
import ScalarMultifractal.Levels.OneParent.CellTail
import ScalarMultifractal.Levels.OneParent.Decouple
import ScalarMultifractal.Levels.OneParent.Exponent
import ScalarMultifractal.Levels.OneParent.Events
import ScalarMultifractal.Levels.OneParent.Failure
import ScalarMultifractal.Levels.OneParent.Loss
import ScalarMultifractal.Levels.OneParent.Numbers

/-!
# The relaxed statement holds with high probability

Source: `sections/07-levels.tex:96-133` (proof of Proposition 7.5, Steps 1-6).
-/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted IntermittentField QuenchedIntermittency
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open ScalarMultifractal.Levels.Parent ScalarMultifractal.Levels.Surfaces
open scoped ENNReal

namespace ScalarMultifractal.Levels.OneParent

/-- The structure functions and the molecular ratio of the tests at small viscosity. -/
private theorem eventually_viscosity {d : ℕ} [NeZero d] {M : ABKModel d} {γ cstar R A₁ A₂ A₄ A₀ θ W : ℝ} {ξ : ℝ → ℝ} {p₁ p₂ p₀ : ℝ} (hR : 0 < R)
    (h : ∀ p A, (p = p₁ ∧ A = A₁ ∨ p = p₂ ∧ A = A₂ ∨ p = 4 ∧ A = A₄ ∨ p = p₀ ∧ A = A₀) → ∀ (a : Fin d) (m n : ℤ) (hmn : n + 2 ≤ m),
      ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
        ENNReal.ofReal (A⁻¹ * (3 : ℝ) ^ ((ξ p - θ) * (m - n : ℤ))) ≤ structureFn { M with nu := ν.1, nu_pos := ν.2 } (Pi.single a 1) p m n hmn ∧
          structureFn { M with nu := ν.1, nu_pos := ν.2 } (Pi.single a 1) p m n hmn ≤ ENNReal.ofReal (A * (3 : ℝ) ^ ((ξ p + θ) * (m - n : ℤ))))
    {n n' v : ℤ} (N : ℕ) {b : ℝ} (hb : 0 ≤ b) (h₁ : b * A₁ ≤ W) (h₂ : b * A₂ ≤ W) (h₄ : b * A₄ ≤ W) (h₀ : 0 < A₀)
    (h₀' : A₀ ≤ W) :
    ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0), molecularRatio ν.1 γ cstar (min n n' - N + 2) ≤ R ∧
      (∀ τ ∈ testList d p₁ p₂ n n' N, ∀ hτ : τ.2.2 + 2 ≤ v + 2,
        ENNReal.ofReal b * structureFn { M with nu := ν.1, nu_pos := ν.2 } (Pi.single τ.1 1) τ.2.1 (v + 2) τ.2.2 hτ ≤
          ENNReal.ofReal (W * (3 : ℝ) ^ ((ξ τ.2.1 + θ) * ((v + 2 - τ.2.2 : ℤ) : ℝ)))) ∧
      ∀ l : ℤ, n' ≤ l → ∀ hnl : n + 2 ≤ l + 2, l + 2 ≤ v →
        ENNReal.ofReal (W⁻¹ * (3 : ℝ) ^ ((ξ p₀ - θ) * (l + 2 - n : ℤ))) ≤
          structureFn { M with nu := ν.1, nu_pos := ν.2 } (Pi.single 0 1) p₀ (l + 2) n hnl := by
  have hup {p A : ℝ} (hA : b * A ≤ W) (hp : p = p₁ ∧ A = A₁ ∨ p = p₂ ∧ A = A₂ ∨ p = 4 ∧ A = A₄ ∨ p = p₀ ∧ A = A₀) (τ : Fin d × ℝ × ℤ) (e : τ.2.1 = p)
      (hτ : τ.2.2 + 2 ≤ v + 2) : ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
        ENNReal.ofReal b * structureFn { M with nu := ν.1, nu_pos := ν.2 } (Pi.single τ.1 1) τ.2.1 (v + 2) τ.2.2 hτ ≤
          ENNReal.ofReal (W * (3 : ℝ) ^ ((ξ τ.2.1 + θ) * ((v + 2 - τ.2.2 : ℤ) : ℝ))) := by
    subst e
    filter_upwards [h _ A hp τ.1 (v + 2) τ.2.2 hτ] with ν hν
    refine (mul_le_mul' le_rfl hν.2).trans ?_
    rw [← ENNReal.ofReal_mul hb, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hA (by positivity))
  refine (exjmain_eventually_molecular γ cstar _ hR).and (((eventually_all_finset _).2 fun τ hτ ↦ eventually_all.2 fun hτ' ↦ ?_).and ?_)
  · obtain ⟨a, r, -, h5 | h5 | h5⟩ := mem_testList.1 hτ
    · exact hup h₁ (Or.inl ⟨rfl, rfl⟩) τ (by rw [h5]) hτ'
    · exact hup h₂ (Or.inr (Or.inl ⟨rfl, rfl⟩)) τ (by rw [h5]) hτ'
    · exact hup h₄ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) τ (by rw [h5]) hτ'
  · have h6 : ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0), ∀ l ∈ Finset.Icc n' v, ∀ hnl : n + 2 ≤ l + 2,
        ENNReal.ofReal (W⁻¹ * (3 : ℝ) ^ ((ξ p₀ - θ) * (l + 2 - n : ℤ))) ≤
          structureFn { M with nu := ν.1, nu_pos := ν.2 } (Pi.single 0 1) p₀ (l + 2) n hnl := by
      refine (eventually_all_finset _).2 fun l _ ↦ eventually_all.2 fun hnl ↦ ?_
      filter_upwards [h _ A₀ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) 0 (l + 2) n hnl] with ν hν
      refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))) hν.1
      exact inv_anti₀ h₀ h₀'
    filter_upwards [h6] with ν h6 l h7 hnl h8
    exact h6 l (Finset.mem_Icc.2 ⟨h7, by omega⟩) hnl

/-- The surfaces fail together with a small probability, for the list of the window tests. -/
private theorem measure_surfaces_le {d : ℕ} {M : ABKModel d} {γ cstar R Cδ θ W P p₁ p₂ A : ℝ} (hγ : 0 < γ) (hc : 0 < cstar) {ξ : ℝ → ℝ}
    {h m N Δ : ℕ} {c : Vec d} {good : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d)} (hW : 0 < W)
    (Hf : ∀ (𝒯 : Finset (Fin d × ℝ × ℤ)) (Λ : ℝ → ℤ → ℝ≥0∞), (𝒯.card : ℝ) ≤ ((m : ℝ) + 1) ^ 3 →
      (∀ τ ∈ 𝒯, 1 ≤ τ.2.1 ∧ τ.2.1 ≤ P ∧ molecularRatio M.nu γ cstar (τ.2.2 + 2) ≤ R ∧
        Λ τ.2.1 τ.2.2 ≠ 0 ∧ Λ τ.2.1 τ.2.2 ≠ ⊤ ∧ ∃ hn : τ.2.2 + 2 + h ≤ boxScale d m + 2,
        ENNReal.ofReal (((m : ℝ) + 1) ^ ((7 * d + 3 + 5 : ℕ) : ℝ)) *
          structureFn M (Pi.single τ.1 1) τ.2.1 (boxScale d m + 2) τ.2.2 (by omega) ≤ Λ τ.2.1 τ.2.2) →
      ∀ J : Finset ℕ, (∀ j ∈ J, j ≤ m) → M.P.toMeasure (⋂ j ∈ J, flatFail M Cδ c m 𝒯 Λ j) ≤
        ENNReal.ofReal (((m : ℝ) + 1) ^ (-4 : ℝ)) ^ J.card + 2 * ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2)))
    (Hl : ∀ J : Finset ℕ, (∀ j ∈ J, j ≤ m) → M.P.toMeasure (⋂ j ∈ J, lowerFail c m j Δ good) ≤ ENNReal.ofReal (((m : ℝ) + 1) ^ (-4 : ℝ)) ^ J.card)
    (hA : (2 : ℝ≥0∞) ^ (m + 1) * (ENNReal.ofReal (((m : ℝ) + 1) ^ (-4 : ℝ)) ^ ((m + 1) / 2) + 2 * ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2))) ≤
      ENNReal.ofReal (Real.exp (-(A * m)))) (hcard : ((3 * (d * N) : ℕ) : ℝ) ≤ ((m : ℝ) + 1) ^ 3)
    (hp₁ : p₁ ∈ Set.Icc 1 P) (hp₂ : p₂ ∈ Set.Icc 1 P) (hP : 4 ≤ P) (hn : childScale m + h ≤ boxScale d m) (hn' : (h : ℤ) ≤ prepDepth m)
    (hmol : molecularRatio M.nu γ cstar (min (childScale m) (boxScale d m - prepDepth m) - N + 2) ≤ R)
    (hS : ∀ τ ∈ testList d p₁ p₂ (childScale m) (boxScale d m - prepDepth m) N, ∀ hτ : τ.2.2 + 2 ≤ boxScale d m + 2,
      ENNReal.ofReal (((m : ℝ) + 1) ^ ((7 * d + 3 + 5 : ℕ) : ℝ)) * structureFn M (Pi.single τ.1 1) τ.2.1 (boxScale d m + 2) τ.2.2 hτ ≤
        ENNReal.ofReal (W * (3 : ℝ) ^ ((ξ τ.2.1 + θ) * ((boxScale d m + 2 - τ.2.2 : ℤ) : ℝ)))) :
    M.P.toMeasure (⋂ j ∈ Finset.range (m + 1), (flatFail M Cδ c m (testList d p₁ p₂ (childScale m) (boxScale d m - prepDepth m) N)
      (fun p n ↦ ENNReal.ofReal (W * (3 : ℝ) ^ ((ξ p + θ) * ((boxScale d m + 2 - n : ℤ) : ℝ)))) j ∪ lowerFail c m j Δ good)) ≤
        ENNReal.ofReal (Real.exp (-(A * m))) := by
  have hq : ENNReal.ofReal (((m : ℝ) + 1) ^ (-4 : ℝ)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num))
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hrange (J : Finset ℕ) (hJ : J ⊆ Finset.range (m + 1)) : ∀ j ∈ J, j ≤ m := fun j hj ↦ Nat.lt_succ_iff.1 (Finset.mem_range.1 (hJ hj))
  refine (measure_iInter_union_le M.P.toMeasure (m + 1) _ _ hq (r := 2 * ENNReal.ofReal (Real.exp (-(m : ℝ) ^ 2)))
    (fun J hJ ↦ Hf _ _ ?_ (fun τ hτ ↦ ?_) J (hrange J hJ)) fun J hJ ↦ (Hl J (hrange J hJ)).trans le_self_add).trans hA
  · exact le_trans (by exact_mod_cast card_testList_le d p₁ p₂ _ _ N) hcard
  · have h1 : min (childScale m) (boxScale d m - prepDepth m) - N ≤ τ.2.2 ∧ τ.2.2 + h ≤ boxScale d m ∧ 1 ≤ τ.2.1 ∧ τ.2.1 ≤ P := by
      obtain ⟨a, r, hr, h5 | h5 | h5⟩ := mem_testList.1 hτ <;> rw [h5] <;> dsimp only
      · exact ⟨by omega, by omega, hp₁⟩
      · exact ⟨by omega, by omega, hp₂⟩
      · exact ⟨by omega, by omega, by norm_num, hP⟩
    obtain ⟨h1, h2, h3, h4⟩ := h1
    exact ⟨h3, h4, (Corollaries.LLN.molecularRatio_anti hγ hc (by omega)).trans hmol, (ENNReal.ofReal_pos.2 (by positivity)).ne', ENNReal.ofReal_ne_top, by omega,
      hS τ hτ (by omega)⟩

/-- The orders and the small parameter of the tests at `b`. -/
private theorem exists_orders {T ξ : ℝ → ℝ} {q0 q1 P b δ η : ℝ} {Δ : ℕ} (hq0 : 1 / 2 ≤ q0) (hq1 : 2 * q1 + 1 ≤ P) (hP : 4 ≤ P)
    (hb : b ∈ Set.Ioo q0 q1) (hdiff : DifferentiableAt ℝ T b) (hδ : 0 < δ) (hη : 0 < η) (hbδ : (b + 1) * δ ≤ η / 4)
    (hξ : ∀ p ∈ Set.Icc 1 P, 0 < ξ p ∧ ξ p ≤ 1 / (16 * Δ)) (hΔ : 4 ≤ Δ) :
    ∃ ε θ : ℝ, 0 < ε ∧ b - ε ∈ Set.Ioo q0 q1 ∧ b + ε ∈ Set.Ioo q0 q1 ∧ 0 < θ ∧
      (∀ p, p = 2 * (b - ε) ∨ p = 2 * (b + ε) ∨ p = 4 ∨ p = 2 * b → θ ≤ ξ p ∧ ξ p + θ ≤ 1 / 3) ∧ ξ 4 + θ ≤ 1 / (8 * Δ) ∧
      T b - ε * deriv T b - ε * (δ / 4) ≤ T (b - ε) ∧ T b + ε * deriv T b - ε * (δ / 4) ≤ T (b + ε) ∧
      5 * θ ≤ 3 / 4 * (ε * δ) ∧ 3 * θ + b * δ ≤ η / 2 := by
  obtain ⟨ε, hε, hb1, hb2, hc1, hc2⟩ := exists_chord_step hb hdiff hδ
  obtain ⟨hT1, hT2⟩ := abs_sub_chord_le hε hc1 hc2
  have hI {q : ℝ} (hq : q ∈ Set.Ioo q0 q1) : 2 * q ∈ Set.Icc 1 P := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
  have hs1 : 1 / (16 * (Δ : ℝ)) ≤ 1 / 64 := by
    have : (4 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨h1, h1'⟩ := hξ _ (hI hb1)
  obtain ⟨h2, h2'⟩ := hξ _ (hI hb2)
  obtain ⟨h3, h3'⟩ := hξ 4 ⟨by norm_num, hP⟩
  obtain ⟨h4, h4'⟩ := hξ _ (hI hb)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = min (min (ε * δ / 8) (η / 12)) (min (min (ξ (2 * (b - ε))) (ξ (2 * (b + ε)))) (min (min (ξ 4) (ξ (2 * b))) (1 / (16 * Δ)))) :=
    ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ' := hθ.le
  simp only [le_min_iff] at hθ'
  obtain ⟨⟨t1, t2⟩, ⟨t3, t4⟩, ⟨t5, t6⟩, t7⟩ := hθ'
  refine ⟨ε, θ, hε, hb1, hb2, hθ0, fun p hp ↦ ?_, ?_, by linarith [(abs_le.1 hT1).1], by linarith [(abs_le.1 hT2).1], by nlinarith [mul_pos hε hδ], by linarith⟩
  · rcases hp with rfl | rfl | rfl | rfl
    exacts [⟨t3, by linarith⟩, ⟨t4, by linarith⟩, ⟨t5, by linarith⟩, ⟨t6, by linarith⟩]
  · have e : 1 / (8 * (Δ : ℝ)) = 1 / (16 * Δ) + 1 / (16 * Δ) := by field_simp; norm_num
    linarith

/-- **The relaxed statement of Proposition 7.5 at small viscosity**, for `m` large, outside an event of probability at most `C_A e^{-Am}`. -/
theorem exists_measure_not_relaxedStatement_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (q0 q1 : ℝ) (hq0 : 1 / 2 < q0) :
      ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ ξe : ℝ → ℝ, (∀ p ∈ Set.Icc (q0 + 1 / 2) (2 * q1 + 1), IsInviscidExponent M p (ξe p)) →
        ∀ T : ℝ → ℝ, (∀ b, T b = (d : ℝ) * (b - 1) - (ξe (2 * b) - γ * b)) →
        ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 →
        ∀ H : ℝ, ∀ b ∈ Set.Ioo q0 q1, DifferentiableAt ℝ T b → 0 < b * deriv T b - T b →
        ∀ η : ℝ, 0 < η → ∀ A : ℝ, 0 < A → ∃ CA : ℝ, 0 < CA ∧ ∃ m0 : ℕ,
          ∀ m : ℕ, m0 ≤ m → ∀ y : Fin d → ℤ, latticePt (-(m : ℤ)) y ∈ K →
            ∀ᶠ ν : {v : ℝ // 0 < v} in comap Subtype.val (𝓝[>] 0),
              M.P.toMeasure {ω | ¬ RelaxedStatement { M with nu := ν.1, nu_pos := ν.2 } H
                (b * deriv T b - T b) (deriv T b) η (tolerance η (b * deriv T b - T b) b)
                (latticePt (-(m : ℤ)) y) m ω} ≤ ENNReal.ofReal (CA * Real.exp (-(A * m))) := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = max (2 * q1 + 1) 4 := ⟨_, rfl⟩
  have hP1 : 2 * q1 + 1 ≤ P := hP ▸ le_max_left _ _
  have hP4 : 4 ≤ P := hP ▸ le_max_right _ _
  obtain ⟨Cδ, -, Hf⟩ := exists_measure_iInter_flatFail_le d hd hcstar hκ
  obtain ⟨γf, hγf, Hf⟩ := Hf P
  obtain ⟨Δ₀, γl, hγl, Hl⟩ := exists_lower_tests hd hcstar hκ P (e' := Pi.single 0 1) (by simp [Book.Ch02.vecNorm])
  obtain ⟨γe, hγe, He⟩ := exists_level_exponents d hd hcstar hκ P (s := 1 / (16 * (Δ₀ + 1))) (by positivity)
  obtain ⟨γg, C₁, hγg, hC₁, Hg⟩ := exists_measure_not_globalTests_le d hd hcstar.1
  obtain ⟨γn, C₂, N₂, hγn, hC₂, Hn⟩ := exists_measure_not_near_bound_le d hd hcstar.1
  obtain ⟨γσ, hγσ, Hσ⟩ := exists_sigma_ratios d hd hcstar
  obtain ⟨γh, hγh, -, Hh⟩ := Range.exists_block_length_threshold hκ.1 1 one_pos 1 one_pos
  obtain ⟨K₃, HG⟩ := exists_relaxed_of_tests d hd
  refine ⟨min γf (min γl (min γe (min γg (min γn (min γσ γh))))), by positivity,
    fun γ hγ hle M hM hrot ξe hξe T hT K hK hKD H b hb hdiff hs η hη A hA ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hle
  obtain ⟨ξ, hξ, HA⟩ := He γ hγ g3 M hM hrot
  have hh0 : 0 ≤ blockLength κ γ := Int.ceil_nonneg (mul_nonneg (by linarith [hκ.1]) (abs_nonneg _))
  have hh1 : (1 : ℝ) ≤ blockLength κ γ := by
    have h1 := (Hh γ hγ g7 (blockLength κ γ).toNat (Int.toNat_of_nonneg hh0)).1
    have h2 : (((blockLength κ γ).toNat : ℤ) : ℝ) = blockLength κ γ := by rw [Int.toNat_of_nonneg hh0]
    rw [← h2]
    exact_mod_cast h1
  have hR : (0 : ℝ) < (blockLength κ γ : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hR1 : (blockLength κ γ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hh1
  have hb0 : 0 < b := by linarith [hb.1]
  obtain ⟨δ, hδe⟩ : ∃ δ : ℝ, δ = tolerance η (b * deriv T b - T b) b := ⟨_, rfl⟩
  have hδ : 0 < δ := hδe ▸ tolerance_pos hη hs hb0
  have hbδ : (b + 1) * δ ≤ η / 4 := hδe ▸ add_one_mul_tolerance_le hb0
  -- the orders
  have hIcc {q : ℝ} (hq : q ∈ Set.Ioo q0 q1) : 2 * q ∈ Set.Icc 1 P ∧ T q = d * (q - 1) - (ξ (2 * q) - γ * q) := by
    have h1 : 2 * q ∈ Set.Icc 1 P := ⟨by linarith [hq.1], by linarith [hq.2]⟩
    refine ⟨h1, ?_⟩
    rw [hT q, (hξ _ h1).2.2 _ (hξe _ ⟨by linarith [hq.1], by linarith [hq.2]⟩)]
  have hI4 : (4 : ℝ) ∈ Set.Icc 1 P := ⟨by norm_num, hP4⟩
  obtain ⟨Δ, b₀, cp, hΔ4, hΔle, hcp, Hl⟩ := Hl (2 * b) (hIcc hb).1.1 (hIcc hb).1.2
  have hΔ0 : (0 : ℝ) < Δ := by exact_mod_cast (by omega : 0 < Δ)
  have hs0 : 1 / (16 * ((Δ₀ : ℝ) + 1)) ≤ 1 / (16 * Δ) := by
    have : (Δ : ℝ) ≤ Δ₀ := by exact_mod_cast hΔle
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨ε, θ, hε, hb1, hb2, hθ0, hξθ, hx4, hT1, hT2, t1, t2⟩ := exists_orders (P := P) (by linarith) hP1 hP4 hb hdiff hδ hη hbδ
    (fun p hp ↦ ⟨(hξ p hp).1, (hξ p hp).2.1.trans hs0⟩) hΔ4
  -- the constants
  obtain ⟨A₁, hA₁, HA₁⟩ := HA _ (hIcc hb1).1 θ hθ0
  obtain ⟨A₂, hA₂, HA₂⟩ := HA _ (hIcc hb2).1 θ hθ0
  obtain ⟨A₄, hA₄, HA₄⟩ := HA _ hI4 θ hθ0
  obtain ⟨A₀, hA₀, HA₀⟩ := HA _ (hIcc hb).1 θ hθ0
  obtain ⟨Kk, HG⟩ := HG (b := b) (ε := ε) (cp := cp) (by linarith [hb1.1]) hε hcp
  obtain ⟨β₂, -, Hg⟩ := Hg A hA
  obtain ⟨B₀, hB₀, Hg⟩ := Hg 0 γ hγ g4
  obtain ⟨B, hBt⟩ := exists_tail_le β₂ H
  obtain ⟨W, V, N', J, Hnum⟩ := exists_numbers (d := d) (by omega) hC₁.le (by linarith : 0 ≤ C₂) (by linarith : 0 ≤ A₁ + A₂ + A₄ + A₀) N₂ B K₃ Kk b₀ hΔ4
    hx4 hθ0 hδ
  obtain ⟨m₁, hm₁⟩ := exists_cube_subset hK hKD
  refine ⟨B₀ + 3, by linarith, ?_⟩
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (Hnum.and ((Hf γ hγ g1 3).and ((Hl γ hγ g2).and ((Hn A hA).and
    ((eventually_measure_shellEvent_compl_le d (by omega) A).and ((eventually_joint_le A).and
      ((eventually_childScale_add_le d (by omega) (blockLength κ γ).toNat).and (tendsto_prepDepth.eventually_ge_atTop (blockLength κ γ).toNat))))))))
  refine ⟨max m0 (max (3 * d * B + 2) m₁), fun m hm y hy ↦ ?_⟩
  simp only [max_le_iff] at hm
  obtain ⟨hm1, hm2, hm3⟩ := hm
  obtain ⟨⟨wn, ⟨wc₁, wc₂, wc₃⟩, wv, wo, wk⟩, Hf, Hl, Hn, Hs, HJ, hh, hh'⟩ := hm0 m hm1
  have hcD := hm₁ m hm3 y hy
  have hx1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hW3 : 3 ≤ W m := wn.1
  have hβ : ((m : ℝ) + 1) ^ ((7 * d + 3 + 5 : ℕ) : ℝ) = ((m : ℝ) + 1) ^ (7 * d + 8) := by rw [Real.rpow_natCast]
  have hβ1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ (7 * d + 8) := one_le_pow₀ hx1
  have hWA {a : ℝ} (ha : a ≤ A₁ + A₂ + A₄ + A₀) : ((m : ℝ) + 1) ^ ((7 * d + 3 + 5 : ℕ) : ℝ) * a ≤ W m := by
    rw [hβ, mul_comm]
    exact (mul_le_mul_of_nonneg_right ha (by positivity)).trans wc₃
  have hA₀W : A₀ ≤ W m := (le_mul_of_one_le_left (by linarith) (by rw [hβ]; exact hβ1)).trans (hWA (by linarith))
  filter_upwards [eventually_viscosity (γ := γ) (cstar := cstar) (ξ := ξ) (θ := θ) (p₁ := 2 * (b - ε)) (p₂ := 2 * (b + ε)) (p₀ := 2 * b) (A₁ := A₁) (A₂ := A₂)
    (A₄ := A₄) (A₀ := A₀) hR (fun p a h ↦ by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [HA₁, HA₂, HA₄, HA₀]) (n := childScale m) (n' := boxScale d m - prepDepth m) (v := boxScale d m) (B * m)
    (b := ((m : ℝ) + 1) ^ ((7 * d + 3 + 5 : ℕ) : ℝ)) (by positivity) (hWA (by linarith)) (hWA (by linarith)) (hWA (by linarith)) (by linarith) hA₀W]
    with ν ⟨v1, v2, v3⟩
  have hMν : IsShellModel { M with nu := ν.1, nu_pos := ν.2 } γ cstar := hM
  have hrotν : IsRotationInvariant { M with nu := ν.1, nu_pos := ν.2 } := hrot
  have hmol : molecularRatio ν.1 γ cstar (childScale m + 2) ≤ (blockLength κ γ : ℝ)⁻¹ := (Corollaries.LLN.molecularRatio_anti hγ hcstar.1 (by omega)).trans v1
  obtain ⟨good, HP, Halt⟩ := Hl _ hMν hrotν hmol
  obtain ⟨hσ, hσ'⟩ := Hσ γ hγ g6 _ hMν hrotν
  obtain ⟨hσ₁, hσ₂, hσ₃⟩ := hσ' m (by omega)
  have hcard : ((3 * (d * (B * m)) : ℕ) : ℝ) ≤ ((m : ℝ) + 1) ^ 3 := by
    have : 3 * (d * (B * m)) ≤ (m + 1) ^ 3 := by
      calc 3 * (d * (B * m)) = 3 * d * B * m := by ring
        _ ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ (m + 1) ^ 3 := by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have hF := measure_surfaces_le (P := P) (p₁ := 2 * (b - ε)) (p₂ := 2 * (b + ε)) (N := B * m) (ξ := ξ) (θ := θ) (W := W m) (Cδ := Cδ) hγ hcstar.1 (by linarith)
      (Hf _ hMν hrotν (latticePt (-(m : ℤ)) y)) (HP (latticePt (-(m : ℤ)) y)) HJ hcard (hIcc hb1).1 (hIcc hb2).1 hP4 (by omega) (by omega) v1 v2
  have hT := Hg _ hMν hrotν m (by omega)
  have hN := Hn γ _ hMν hrotν g5 (latticePt (-(m : ℤ)) y)
  have hR (ω : ℤ → ShellField d) (h1 : CoefficientTest { M with nu := ν.1, nu_pos := ν.2 } 0 C₁ m ω ∧ HolderTest { M with nu := ν.1, nu_pos := ν.2 } β₂ m ω)
      (h2 : ω ∈ shellEvent γ (latticePt (-(m : ℤ)) y) m) (h4 : Cutoff.LowerTailGood ω) (j : ℕ) (hj : j ≤ m) := fun h3 h5 h6 ↦
    HG { M with nu := ν.1, nu_pos := ν.2 } ω (Pi.single 0 1) H m j y hj (by omega) hcD Δ b₀ good (by omega) Cδ (W m) (V m) β₂ θ γ C₁ C₂ ξ (B * m) N₂ (N' m) (J m)
      hξθ hθ0.le wn wc₁ wc₂ wv (δ := δ) (η := η) (t := deriv T b) wo wk (hBt m (by omega)) T
      (fun q hq ↦ by rcases hq with rfl | rfl | rfl; exacts [(hIcc hb1).2, (hIcc hb2).2, (hIcc hb).2])
      rfl hT1 hT2 t1 t2 hσ hσ₁ hσ₂ (hσ₃ (hmol.trans hR1)) h1.1 h1.2 h3 h5 h6 v3 (Halt _ ω h2 h4)
  rw [← hδe]
  exact measure_not_le_of_events M.P.toMeasure hA.le hB₀.le hT (Hs M (latticePt (-(m : ℤ)) y)) hN (ae_iff.1 (Cutoff.ae_lowerTailGood M)) hF
    fun ω h1 h2 h3 h4 j hj h5 h6 ↦ hR ω h1 (hM.1 ▸ h2) h4 j hj h3 h5 h6

end ScalarMultifractal.Levels.OneParent
