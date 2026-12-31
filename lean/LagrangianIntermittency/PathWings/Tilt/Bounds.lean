module

public import LagrangianIntermittency.Frozen.lagStructureFn_moments
public import LagrangianIntermittency.Frozen.lagMaxStructureFn_fixed_upper
public import LagrangianIntermittency.Frozen.lagStructureFn_axis_lower
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagStructureFnAvg
public import LagrangianIntermittency.PathWings.Tilt.Arith
import LagrangianIntermittency.PathMoments.Law.Compare
import LagrangianIntermittency.PathMoments.Parameters.Consequences
import IntermittentField.Block.Remainders.Columns
import LagrangianIntermittency.Similarity.WingsGradient.Cube
import IntermittentField.Exponents.Conventions.Real

/-! # The moment bounds of Theorem 3.1(b) and Corollary 3.3(a), (b), side by side
(`sections/04:104-107`)

For `π = σ` (the averaged structure functions) and for `π = δ_ξ`, `ξ ∈ {±e_1, …, ±e_d}`, the three
quantities `3^{-np} S^L_p`, `3^{-np} S^{L,*}_p`, `3^{-np} D^L_p` lie between
`c^p e^{A_d(p)H − E_p}` and `(C p)^p e^{A_d(p)H + E_p}`, with common constants (`min` of the
`c♯`, `c`, `γ_R`; `max` of the `C`), for `2 ≤ p ≤ c♯ (γh)^{-1/2}`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency.PathWings

noncomputable section

variable {d : ℕ}

theorem ljwing_vecNorm_axis {i : Fin d} {ξ : Vec d}
    (hξ : ξ ∈ ({Pi.single i 1, -Pi.single i 1} : Set (Vec d))) : vecNorm ξ = 1 := by
  rcases hξ with rfl | rfl
  · exact bkrem_vecNorm_single i
  · have h : vecNorm (-(Pi.single i 1 : Vec d)) ^ 2 = vecNorm (Pi.single i 1 : Vec d) ^ 2 := by
      rw [vecNorm_sq_eq_vecNormSq, vecNorm_sq_eq_vecNormSq, vecNormSq, vecNormSq, vecDot, vecDot]
      simp
    nlinarith [vecNorm_nonneg (-(Pi.single i 1 : Vec d)), bkrem_vecNorm_single (d := d) i,
      vecNorm_nonneg (Pi.single i 1 : Vec d)]

/-- The original lower bound with its coordinate-slope witnesses grouped in the slope predicate. -/
theorem ljwing_axis_lower_on (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp c C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, (∃ i : Fin d, ξ ∈ ({Pi.single i 1, -Pi.single i 1} : Set (Vec d))) →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height M.nu γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagStructureFn M hd hγ p m n ξ ∧
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagDissipationFn M hd hγ p m n ξ := by
  obtain ⟨cs, c, C, hcs, hcs1, hc, hc1, hC, h⟩ := lagStructureFn_axis_lower d hd cstar hcstar κ hκ
  refine ⟨cs, c, C, hcs, hcs1, hc, hc1, hC, fun R ↦ ?_⟩
  obtain ⟨g, hg, hg1, h⟩ := h R
  exact ⟨g, hg, hg1, fun γ hγ hγR M hM hrot ξ ⟨i, hξ⟩ ↦ h γ hγ hγR M hM hrot i ξ hξ⟩

/-- Uniform moment bounds on any collection of unit slopes with the stated lower bound. -/
theorem ljwing_bounds_of_axis_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1)
    {S : Vec d → Prop} (hunit : ∀ ξ, S ξ → vecNorm ξ = 1)
    (hlower :
    ∃ csharp c C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, S ξ →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height M.nu γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagStructureFn M hd hγ p m n ξ ∧
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagDissipationFn M hd hγ p m n ξ) :
    ∃ csharp c C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height M.nu γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      ljwing_Bnd c C p (growthExponent d p * H) Ep (s * lagStructureFnAvg M hd hγ p m n) ∧
      ljwing_Bnd c C p (growthExponent d p * H) Ep (s * lagMaxStructureFnAvg M hd hγ p m n) ∧
      ljwing_Bnd c C p (growthExponent d p * H) Ep (s * lagDissipationFnAvg M hd hγ p m n) ∧
      ∀ ξ : Vec d, S ξ →
        ljwing_Bnd c C p (growthExponent d p * H) Ep (s * lagStructureFn M hd hγ p m n ξ) ∧
        ljwing_Bnd c C p (growthExponent d p * H) Ep (s * lagMaxStructureFn M hd hγ p m n ξ) ∧
        ljwing_Bnd c C p (growthExponent d p * H) Ep (s * lagDissipationFn M hd hγ p m n ξ) := by
  obtain ⟨cs₁, c₁, C₁, hcs₁, hcs₁1, hc₁, hc₁1, hC₁, h1⟩ :=
    lagStructureFn_moments d hd cstar hcstar κ hκ
  obtain ⟨cs₂, C₂, hcs₂, hcs₂1, hC₂, h2⟩ := lagMaxStructureFn_fixed_upper d hd cstar hcstar κ hκ
  obtain ⟨cs₃, c₃, C₃, hcs₃, hcs₃1, hc₃, hc₃1, hC₃, h3⟩ :=
    hlower
  obtain ⟨γ₀, hγ₀, -, hthr⟩ := exconv_blockLength_threshold hκ.1 1 (c := 1) one_pos
  refine ⟨min (min cs₁ cs₂) cs₃, min c₁ c₃, max (max C₁ C₂) C₃, lt_min (lt_min hcs₁ hcs₂) hcs₃,
    (min_le_right _ _).trans hcs₃1, lt_min hc₁ hc₃, (min_le_left _ _).trans hc₁1,
    hC₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun R ↦ ?_⟩
  obtain ⟨g₁, hg₁, hg₁', h1⟩ := h1 R
  obtain ⟨g₂, hg₂, hg₂', h2⟩ := h2 R
  obtain ⟨g₃, hg₃, hg₃', h3⟩ := h3 R
  refine ⟨min (min (min g₁ g₂) g₃) γ₀, lt_min (lt_min (lt_min hg₁ hg₂) hg₃) hγ₀,
    ((min_le_left _ _).trans (min_le_right _ _)).trans hg₃', ?_⟩
  intro γ hγ hγR M hM hrot n m hnm hρ p hp hpc
  have hγ₁ : γ ≤ g₁ := hγR.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _))
  have hγ₂ : γ ≤ g₂ := hγR.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _))
  have hγ₃ : γ ≤ g₃ := hγR.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hγ₄ : γ ≤ γ₀ := hγR.trans (min_le_right _ _)
  have hh : (1 : ℝ) ≤ blockLength κ γ := (hthr γ hγ.1 hγ₄).1
  have hx : 0 ≤ (γ * (blockLength κ γ : ℝ)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg hγ.1.le (by linarith)) _
  have hp1 : p ≤ cs₁ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    hpc.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hx)
  have hp2 : p ≤ cs₂ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    hpc.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hx)
  have hp3 : p ≤ cs₃ * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    hpc.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hx)
  obtain ⟨-, hH0, -, -, hHB, -⟩ := LagrangianIntermittency.PathMoments.ljmpar_height_consequences
    (h := 1) (Crow := 0) hcstar ⟨hγ.1, hγ.2.trans (by norm_num)⟩ M.nu_pos.le hnm hρ one_pos le_rfl
    (by norm_num [zero_mul, zero_le_one])
  have hB0 : 0 ≤ heightError R (height M.nu γ cstar m n) := hH0.trans hHB
  have hA0 : 0 ≤ growthExponent d p := by
    rw [WingsGradient.growthExponent_eq]; positivity
  have hp0 : 0 ≤ p := by linarith
  have hsq : Real.sqrt p ≤ p := Real.sqrt_le_iff.2 ⟨hp0, by nlinarith⟩
  have hE : ∀ {C' : ℝ}, C' ≤ max (max C₁ C₂) C₃ →
      C' / blockLength κ γ * growthExponent d p * heightError R (height M.nu γ cstar m n) ≤
      max (max C₁ C₂) C₃ / blockLength κ γ * growthExponent d p *
        heightError R (height M.nu γ cstar m n) := fun hC ↦ by gcongr
  have hc : 0 < min c₁ c₃ := lt_min hc₁ hc₃
  have W : ∀ {c' Cl Cu x : ℝ} {Y : ℝ≥0∞}, min c₁ c₃ ≤ c' → 0 ≤ Cu → Cl ≤ max (max C₁ C₂) C₃ →
      Cu ≤ max (max C₁ C₂) C₃ → 0 ≤ x → x ≤ p →
      ENNReal.ofReal (c' ^ p * Real.exp (growthExponent d p * height M.nu γ cstar m n -
        Cl / blockLength κ γ * growthExponent d p * heightError R (height M.nu γ cstar m n))) ≤ Y →
      Y ≤ ENNReal.ofReal ((Cu * x) ^ p * Real.exp (growthExponent d p * height M.nu γ cstar m n +
        Cu / blockLength κ γ * growthExponent d p * heightError R (height M.nu γ cstar m n))) →
      ljwing_Bnd (min c₁ c₃) (max (max C₁ C₂) C₃) p (growthExponent d p * height M.nu γ cstar m n)
        (max (max C₁ C₂) C₃ / blockLength κ γ * growthExponent d p *
          heightError R (height M.nu γ cstar m n)) Y :=
    fun hcc hCu hCl hCu' hx0 hx hlow hup ↦
      ljwing_Bnd_weaken hc hcc hCu hCu' hx0 hx hp0 (hE hCl) (hE hCu') hlow hup
  have hC₂' : C₂ ≤ max (max C₁ C₂) C₃ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₁' : C₁ ≤ max (max C₁ C₂) C₃ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₃' : C₃ ≤ max (max C₁ C₂) C₃ := le_max_right _ _
  have hC₁0 : 0 ≤ C₁ := by linarith
  have hC₂0 : 0 ≤ C₂ := by linarith
  have hC₃0 : 0 ≤ C₃ := by linarith
  have hc1 : min c₁ c₃ ≤ c₁ := min_le_left _ _
  have hc3 : min c₁ c₃ ≤ c₃ := min_le_right _ _
  obtain ⟨a1, a2, a3, a4, a5⟩ := h1 γ hγ hγ₁ M hM hrot n m hnm hρ p hp hp1
  have a2' : ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) * lagStructureFnAvg M hd hγ p m n ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) * lagMaxStructureFnAvg M hd hγ p m n := by gcongr
  refine ⟨W hc1 hC₁0 hC₁' hC₁' (Real.sqrt_nonneg _) hsq a1 (a2'.trans a3),
    W hc1 hC₁0 hC₁' hC₁' (Real.sqrt_nonneg _) hsq (a1.trans a2') a3,
    W hc1 hC₁0 hC₁' hC₁' hp0 le_rfl a4 a5, fun ξ hξ ↦ ?_⟩
  have hξunit := hunit ξ hξ
  obtain ⟨l1, l2⟩ := h3 γ hγ hγ₃ M hM hrot ξ hξ n m hnm hρ p hp hp3
  obtain ⟨u1, u2⟩ := h2 γ hγ hγ₂ M hM hrot ξ hξunit n m hnm hρ p hp hp2
  have hSS : ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) * lagStructureFn M hd hγ p m n ξ ≤
      ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p)) * lagMaxStructureFn M hd hγ p m n ξ := by
    gcongr
    exact PathMoments.ljmom_lagStructureFn_le_max M hd hγ hp0 m n ξ
  exact ⟨W hc3 hC₂0 hC₃' hC₂' (Real.sqrt_nonneg _) hsq l1 (hSS.trans u1),
    W hc3 hC₂0 hC₃' hC₂' (Real.sqrt_nonneg _) hsq (l1.trans hSS) u1, W hc3 hC₂0 hC₃' hC₂' hp0 le_rfl l2 u2⟩

/-- Theorem 3.1(b) and Corollary 3.3(a), (b) with common constants, for `π = σ` and `π = δ_ξ`. -/
theorem ljwing_bounds (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ csharp c C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR → ∀ M : ABKModel d, IsShellModel M γ cstar →
    IsRotationInvariant M → ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let H := height M.nu γ cstar m n
      let Ep := C / blockLength κ γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      ljwing_Bnd c C p (growthExponent d p * H) Ep (s * lagStructureFnAvg M hd hγ p m n) ∧
      ljwing_Bnd c C p (growthExponent d p * H) Ep (s * lagMaxStructureFnAvg M hd hγ p m n) ∧
      ljwing_Bnd c C p (growthExponent d p * H) Ep (s * lagDissipationFnAvg M hd hγ p m n) ∧
      ∀ i : Fin d, ∀ ξ ∈ ({Pi.single i 1, -Pi.single i 1} : Set (Vec d)),
        ljwing_Bnd c C p (growthExponent d p * H) Ep (s * lagStructureFn M hd hγ p m n ξ) ∧
        ljwing_Bnd c C p (growthExponent d p * H) Ep (s * lagMaxStructureFn M hd hγ p m n ξ) ∧
        ljwing_Bnd c C p (growthExponent d p * H) Ep (s * lagDissipationFn M hd hγ p m n ξ) := by
  obtain ⟨cs, c, C, hcs, hcs1, hc, hc1, hC, h⟩ :=
    ljwing_bounds_of_axis_lower d hd cstar hcstar κ hκ
      (S := fun ξ : Vec d ↦ ∃ i : Fin d, ξ ∈ ({Pi.single i 1, -Pi.single i 1} : Set (Vec d)))
      (fun _ ⟨_, hξ⟩ ↦ ljwing_vecNorm_axis hξ) (ljwing_axis_lower_on d hd cstar hcstar κ hκ)
  refine ⟨cs, c, C, hcs, hcs1, hc, hc1, hC, fun R ↦ ?_⟩
  obtain ⟨g, hg, hg1, h⟩ := h R
  refine ⟨g, hg, hg1, fun γ hγ hγR M hM hrot n m hnm hρ p hp hpc ↦ ?_⟩
  obtain ⟨a, b, c, fixed⟩ := h γ hγ hγR M hM hrot n m hnm hρ p hp hpc
  exact ⟨a, b, c, fun i ξ hξ ↦ fixed ξ ⟨i, hξ⟩⟩

end

end LagrangianIntermittency.PathWings
