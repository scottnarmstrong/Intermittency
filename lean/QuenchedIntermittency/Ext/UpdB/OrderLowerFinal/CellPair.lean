module

public import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.Direction
public import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.RootTree
public import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.CellLower

/-!
# The cells of the copy, with the rare factors

Section 11, Step 6h(4), (e.ord6.cell) (`12-order.tex:398`). `exists_pair_cell_le`: the bound of
`exists_good_cell_le` on the good event and the crude bound `rootCellMoment_le` off it give, everywhere on
`𝖠 ∩ 𝖥_o`, the bound of `Z_b(ω, ζ̂(ω'))` by the cells of the solution cube and by the three pure factors of
the root window times `S*_w`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.Prelim AnomalousScaling.Root
open AnomalousScaling.Weighted
open QuenchedIntermittency.OrderBlock QuenchedIntermittency.OrderLowerCopy
open QuenchedIntermittency.Separation
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerFinal

/-- If `𝔈 > e`, then `1 ≤ (𝔈/e)^p`. -/
private theorem crude_le {b c p : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hp : 0 < p) {F S : ℝ≥0∞}
    (h : ENNReal.ofReal c ≤ F) :
    ENNReal.ofReal (b ^ p) * S ≤ ENNReal.ofReal ((b / c) ^ p) * (F ^ p * S) := by
  rw [← mul_assoc]
  refine mul_le_mul' ?_ le_rfl
  have h1 : b ^ p = (b / c) ^ p * c ^ p := by
    rw [← Real.mul_rpow (by positivity) hc.le, div_mul_cancel₀ _ hc.ne']
  rw [h1, ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hc]
  exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h hp.le)

/-- The factors of the three terms of the error in (e.ord6.cell). -/
@[expose] noncomputable def pairFactor (d : ℕ) (e₁ κ γ : ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt d * chiConstant d / e₁, Real.sqrt d * chiConstant d / γ ^ (-(1 / 16) : ℝ), 2 * κ]

/-- **The cells of the copy** (e.ord6.cell) (`12-order.tex:398`). -/
theorem exists_pair_cell_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ} (hcstar : 0 < cstar)
    {ε₀ δcnt CX : ℝ} (hCX : 1 ≤ CX) (hTriple : IsRegularityTriple d cstar ε₀ δcnt CX) {Cδ : ℝ}
    (hCδ : 0 ≤ Cδ) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 128) {jd N : ℕ} (hN : jd + 4 = 2 * N) (hjd1 : 1 ≤ jd)
    (hjd : 1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ jd / 2) {κ : ℝ} (hκ : 0 < κ) :
    ∃ H δ₀ : ℝ, 0 < δ₀ ∧ ∀ T : ℝ, 1 ≤ T → ∀ C : ℝ, ∃ e₁ γ₀ : ℝ, 0 < e₁ ∧ 0 < γ₀ ∧
      ∀ (M : ABKModel d) (γ : ℝ), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ h : ℕ, H ≤ (h : ℝ) → ∀ Tm : Finset ℤ, IsMarkedScales h Tm → ∀ n l : ℤ, n + 2 ≤ l →
      l + jd + 4 ≤ 0 → ∀ rs : ℝ, 0 ≤ rs → ∀ p : ℝ, 0 < p →
      ∀ ω ω' : ℤ → ShellField d, Cutoff.LowerTailGood ω → Cutoff.LowerTailGood ω' →
      (∀ k, l < k → ω' k = ω k) → (∀ k ≤ l, ∀ x ∈ (cube (0 : Vec d) (l + jd))ᶜ, ω' k x = ω k x) →
      (∀ k ≤ 0, countShellSup M.gamma k (cube 0 (l + jd + 4)) (ω' k) ≤
        ENNReal.ofReal (qibZetaBound T (l + jd + 4) k)) →
      homogErrorS (1 / 128) 1 0 (l + jd + 4) (qibTilde M.nu ω' 0 (l + jd + 4))
        (sigmaBar M (l + jd + 4)) ≤ C * Real.sqrt M.gamma →
      ω ∉ farEvent M jd l e₁ →
      ∀ y : Vec d, cube 0 (l + jd + 4) ⊆ cube y 0 → ∀ a : ℝ, 0 < a →
      (∀ ψ : H10Function (cube y 0),
        IsDivFormWeakSolutionOn (coeffField M.nu 0 ω') (cube y 0) (affineSolution (basisVec 0) ψ) 0 →
        a ≤ vecNorm (cubeSlope 0 (l + jd + 4) (affineSolution (basisVec 0) ψ).toFun) ∧
        cubeExcess 0 (l + jd + 4) (affineSolution (basisVec 0) ψ).toFun ≤
          δ₀ * vecNorm (cubeSlope 0 (l + jd + 4) (affineSolution (basisVec 0) ψ).toFun)) →
      ENNReal.ofReal (lowCellMoment M.nu_pos l 0 n p (cube 0 (l - 2)) ω
          (growthDirection M y (l + jd + 4) ω')) ≤
        ENNReal.ofReal ((2 / a) ^ p) *
          ENNReal.ofReal (lowCellMoment M.nu_pos 0 y n p (cube 0 (l - 2)) ω (basisVec 0)) +
        ∑ i, ENNReal.ofReal (pairFactor d e₁ κ γ i ^ p) *
          ((rootIndex i).eval (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h Tm (baseWindow d l) l)
            (rootError M.nu M.gamma (sigmaBar M) (baseWindow d l) l s rs) ω ^ p *
              rootMaximal M Cδ n p l ω) := by
  obtain ⟨H, δ₀, hδ₀, hgood⟩ :=
    exists_good_cell_le d hd hcstar hCX hTriple hCδ hs hs' hN hjd1 hjd hκ
  refine ⟨H, δ₀, hδ₀, fun T hT C ↦ ?_⟩
  obtain ⟨e₁, γ₀, he₁, hγ₀, hgood⟩ := hgood T hT C
  refine ⟨e₁, γ₀, he₁, hγ₀, ?_⟩
  intro M γ hM hγ h hh Tm hTm n l hn hl rs hrs p hp ω ω' hω hω' hup hlow hzeta herr hfar y hy a ha hgrow
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  have hχ : 0 ≤ Real.sqrt d * chiConstant d := by unfold chiConstant; positivity
  have hg16 : 0 < γ ^ (-(1 / 16) : ℝ) := by positivity
  have herr0 : rootError M.nu M.gamma (sigmaBar M) (baseWindow d l) l s rs ((.plus, true), 0) ω =
      canonicalError M.nu M.gamma (sigmaBar M) (baseWindow d l) l .plus s rs ω := by
    simp [rootError]
  rw [Fin.sum_univ_three, rootIndex_eval_zero, rootIndex_eval_one, rootIndex_eval_two, herr0]
  have hcrude := rootCellMoment_le hd M Cδ hn hp ω (vecNorm_growthDirection M y (l + jd + 4) ω')
  rcases lt_or_ge (ENNReal.ofReal e₁)
    (canonicalError M.nu M.gamma (sigmaBar M) (baseWindow d l) l .plus s rs ω) with hc | hc
  · refine (hcrude.trans (crude_le hχ he₁ hp hc.le)).trans (le_trans ?_ le_add_self)
    exact (le_add_right le_rfl).trans le_self_add
  rcases lt_or_ge (ENNReal.ofReal (γ ^ (-(1 / 16) : ℝ)))
    (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h Tm (baseWindow d l) l ω) with hx | hx
  · refine (hcrude.trans (crude_le hχ hg16 hp hx.le)).trans (le_trans ?_ le_add_self)
    exact (le_add_self).trans le_self_add
  obtain ⟨ψ, hu, -, hread⟩ := exists_affineSolution M.nu_pos 0 ω y 0 (basisVec 0)
  obtain ⟨ψ', hu', hsol, -⟩ := exists_affineSolution M.nu_pos 0 ω' y 0 (basisVec 0)
  have hslope : growthSlope M y (l + jd + 4) ω' =
      cubeSlope 0 (l + jd + 4) (affineSolution (basisVec 0) ψ').toFun :=
    (cubeSlope_congr (ae_restrict_of_ae_restrict_of_subset hy hsol)).symm
  obtain ⟨h1, h2⟩ := hgrow ψ' hu'
  have key := hgood M γ hM hγ h hh Tm hTm n l hn hl rs hrs p hp ω ω' hω hω' hup hlow hzeta herr hc hfar hx
    y hy (basisVec 0) ψ ψ' hu hu' (hread rfl) a ha h1 h2
  have hdir : growthDirection M y (l + jd + 4) ω' =
      (vecNorm (cubeSlope 0 (l + jd + 4) (affineSolution (basisVec 0) ψ').toFun))⁻¹ •
        cubeSlope 0 (l + jd + 4) (affineSolution (basisVec 0) ψ').toFun := by
    have h0 : ¬ vecNorm (growthSlope M y (l + jd + 4) ω') = 0 := by
      rw [hslope]; exact (ha.trans_le h1).ne'
    rw [growthDirection, ite_eq_right h0, hslope]
  rw [hdir]
  refine key.trans ?_
  have h2a : ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (a⁻¹ ^ p) = ENNReal.ofReal ((2 / a) ^ p) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by norm_num) (by positivity),
      ← div_eq_mul_inv]
  have h2κ : ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (κ ^ p) = ENNReal.ofReal ((2 * κ) ^ p) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by norm_num) hκ.le]
  rw [mul_add, ← mul_assoc, ← mul_assoc, h2a, h2κ]
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) le_add_self)
  simp [pairFactor]

end QuenchedIntermittency.OrderLowerFinal
