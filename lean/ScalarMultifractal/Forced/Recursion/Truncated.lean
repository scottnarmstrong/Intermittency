module

public import ScalarMultifractal.Forced.Recursion.Contraction
import AnomalousScaling.Model.CellPartition.Basic
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Exponents.Quenched.Cells
import ScalarMultifractal.Forced.Recursion.Leaves
import ScalarMultifractal.WeightedRecursion.Main

/-! # The recursion with a source, for finitely many large shells (Proposition 13.6(c))

Source: `sections/14-forced.tex:243-253`. Let `I₀ = z + □_{-2}`, `N = K M_b + 2`, and let `E_good`
be the good leaves of Section 5.4 for the cell `I₀`. For the energies `y_P = ⨍_P ν|∇θ^ν|²` of the
viscous resolvent, `⨍_{P ∈ C_{-N}(I₀)} 1_{E_good}(P) y_P^q ≤ 2 (2ρ^{1-δ_b})^{K-2} e^{C_Ξ κ̄^{2q}}
(y_{I₀}^q + A₀ (1 + κ̄^{2q}))`. Here this is proved for the field with the shells up to a scale
`K₁`, with constants which do not depend on `K₁`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted IntermittentField LagrangianIntermittency
open ScalarMultifractal.WeightedRecursion
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- The gain `3^{q l_j}` of the source beats the weight: `R^j 3^{q l_j} ≤ 2^{-j}` for `R ≤ e^ϖ`,
`2 e^ϖ ≤ 3^{qM}`. -/
private theorem source_decay {q w R : ℝ} {Mdep b ι : ℕ} (hq : 0 < q) (hR0 : 0 ≤ R)
    (hR : R ≤ Real.exp w)
    (h : 2 * Real.exp w ≤ (3 : ℝ) ^ (q * Mdep)) (j : ℕ) :
    R ^ j * (3 : ℝ) ^ (q * (outerScale 2 (Mdep + b + 2) ι j : ℝ)) ≤ (1 / 2) ^ j := by
  have hP : 0 < (3 : ℝ) ^ (q * Mdep) := by positivity
  have h₁ : (3 : ℝ) ^ (q * (outerScale 2 (Mdep + b + 2) ι j : ℝ)) ≤
    ((3 : ℝ) ^ (q * Mdep))⁻¹ ^ j := by
    rw [← Real.rpow_neg three_pos.le, ← Real.rpow_mul_natCast three_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hs : (outerScale 2 (Mdep + b + 2) ι j : ℝ) ≤ -(Mdep * j) := by
      rw [outerScale]
      push_cast
      have : (0 : ℝ) ≤ j * (b + 2) := by positivity
      linarith only [this, (ι.cast_nonneg : (0 : ℝ) ≤ ι)]
    exact (mul_le_mul_of_nonneg_left hs hq.le).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ j
  rw [← div_eq_mul_inv, div_le_iff₀ hP]
  linarith only [hR, h]

private theorem sum_half_le_one (n : ℕ) : ∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ j ≤ 1 := by
  have h : ∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ j = 1 - (1 / 2) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by lia), ih, pow_succ]
      ring
  rw [h]
  exact sub_le_self _ (by positivity)

open Classical in
/-- **(e.fo.rec) for the shells up to `K₁`**, with constants which do not depend on `K₁`. -/
theorem forced_recursion_truncateShells (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hcstar : 0 < cstar) :
    ∃ (k : ℕ) (εs Cexc Ccmp S γ₀ : ℝ), 4 ≤ k ∧ εs ∈ Set.Ioc 0 1 ∧ 1 ≤ Cexc ∧ 1 ≤ Ccmp ∧
      0 ≤ S ∧ 0 < γ₀ ∧
    ∀ {γ : ℝ} (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
    ∀ (b : ℕ) (ε ε₂ q Λ : ℝ), ε ∈ Set.Ioo 0 (1 / 4) → k + 4 ≤ b → ε₂ ∈ Set.Ioc 0 εs →
      Cexc * b * ε₂ ≤ 1 →
      q ∈ Set.Ioo 0 1 → 0 ≤ Λ → Real.log (2 * (6 * 3 ^ d * Ccmp * (2 * d))) ≤
        ε / 10 * decayExponent d Λ q →
      (3 : ℝ) ^ (-((b : ℝ) * q / 2)) ≤ Real.exp (-decayExponent d Λ q) →
      ε₂ ^ (2 * q) ≤ Real.exp (-decayExponent d Λ q) →
      4 * ((3 : ℝ) ^ (d * ((b : ℝ) + 2) * q) * γ ^ (q / 4)) ≤ Real.exp (-decayExponent d Λ q) →
    ∀ Mdep : ℕ, 2 * Real.exp (decayExponent d Λ q) ≤ (3 : ℝ) ^ (q * Mdep) →
    ∀ (hγ : 0 < γ ∧ γ ≤ 1 / 32) {ω : ShellSequence d} (hω : ω ∈ OmegaReg d γ)
      {lam c : ℝ}, 0 < lam → 0 ≤ c →
    ∀ (K₁ : ℤ), 0 ≤ K₁ → ∀ (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
      (u : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
        Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))),
    isWholeSpaceWeakResolvent hγ ⟨truncateShells K₁ ω, truncateShells_mem_omegaReg K₁ hω⟩ ⟨M.nu,
      M.nu_pos⟩ lam f u →
    (∀ᵐ x, |f x| ≤ c) → ∀ (z : Fin d → ℤ) (K : ℕ), 4 ≤ K →
    let N : ℤ := 2 + K * (Mdep + b + 2 : ℕ)
    molecularRatio M.nu γ cstar (2 - N) ≤ 1 → ∀ X : ℝ, windowShellSum γ K₁ (rootWindow z) ω ≤ X →
    (cellAvg (cellIndex d (-N) (-2)) fun y ↦
      if IsGoodLeaf M γ q Λ ε₂ (ε / 10) b Mdep 2 z K (latticePt (-2) z + latticePt (-N) y) ω then
        cellDissipation M.nu u.2 (cube (latticePt (-2) z + latticePt (-N) y) (-N)) ^ q else 0) ≤
      2 * (2 * recursionRate d Ccmp Λ q ^ (1 - ε / 10)) ^ (K - 2) *
        Real.exp (shellConstant d b Λ q * X ^ (2 * q)) *
        (cellDissipation M.nu u.2 (cube (latticePt (-2) z) (-2)) ^ q +
          sourceConstant d Ccmp ε₂ q S c * (1 + X ^ (2 * q))) := by
  obtain ⟨k, εs, Cexc, Ccmp, S, γ₀, hk, hεs, hCexc, hCcmp, hS, hγ₀, H⟩ :=
    goodCell_source_contraction d hd hcstar
  refine ⟨k, εs, Cexc, Ccmp, S, γ₀, hk, hεs, hCexc, hCcmp, hS, hγ₀, ?_⟩
  intro γ M hM hγ0 b ε ε₂ q Λ hε hb hε₂ hsmall hq hΛ hP2 hP3 hP4 hP7 Mdep hdepth hγ ω hω lam c hlam
    hc K₁ hK₁ f u hu hf
    z K hK N hmol X hX
  have H := H M hM hγ0 b ε₂ q Λ hb hε₂ hsmall hq hΛ hP3 hP4 hP7 hγ hω hlam hc K₁ hK₁ f u hu hf z
  obtain ⟨hρ1, -⟩ := recursionRate_bounds (by lia : 1 ≤ d) hCcmp hΛ hq hε hP2
  have hCΞ := shellConstant_nonneg d b Λ q
  have hA₀ := sourceConstant_nonneg d (q := q) (c := c) (zero_le_one.trans hCcmp) hε₂.1.le hS
  have hX₁ := windowShellSum_nonneg γ K₁ (rootWindow z) ω
  have hx : windowShellSum γ K₁ (rootWindow z) ω ^ (2 * q) ≤ X ^ (2 * q) :=
    Real.rpow_le_rpow hX₁ hX (by linarith only [hq.1])
  have hx0 := Real.rpow_nonneg hX₁ (2 * q)
  generalize windowShellSum γ K₁ (rootWindow z) ω ^ (2 * q) = x at *
  set ρ' := 6 * Ccmp * (2 * d) * Real.exp (-decayExponent d Λ q) with hρ'def
  have hd0 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (by lia)
  have hρ' : 0 < ρ' := by positivity
  have hρ : 3 ^ d * ρ' = recursionRate d Ccmp Λ q := by
    rw [recursionRate, hρ'def]
    ring
  have hρ0 : 0 < recursionRate d Ccmp Λ q := hρ ▸ by positivity
  have hRe : (recursionRate d Ccmp Λ q)⁻¹ ≤ Real.exp (decayExponent d Λ q) := by
    rw [recursionRate, mul_inv, ← Real.exp_neg, neg_neg]
    refine mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ ?_)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))) hCcmp) (by
        linarith only [hd0])
  have hMdep : 1 ≤ Mdep := by
    by_contra h
    obtain rfl : Mdep = 0 := by lia
    rw [Nat.cast_zero, mul_zero, Real.rpow_zero] at hdepth
    linarith only [hdepth, Real.one_le_exp (decayExponent_nonneg d hΛ hq)]
  have hR1 : 1 ≤ (recursionRate d Ccmp Λ q)⁻¹ := (one_le_inv₀ hρ0).2 hρ1.le
  -- one shift
  have hshift (ι : ℕ) (hι : ι < Mdep + b + 2) :
      (cellAvg (cellIndex d (-N) (-2)) fun y ↦ (recursionRate d Ccmp Λ q)⁻¹ ^
        goodCount M γ q Λ ε₂ b Mdep 2 z K ι (latticePt (-2) z + latticePt (-N) y) ω *
        cellDissipation M.nu u.2 (cube (latticePt (-2) z + latticePt (-N) y) (-N)) ^ q) ≤
      2 ^ (K - 2) * Real.exp (shellConstant d b Λ q * X ^ (2 * q)) *
        (cellDissipation M.nu u.2 (cube (latticePt (-2) z) (-2)) ^ q +
          sourceConstant d Ccmp ε₂ q S c * (1 + X ^ (2 * q))) := by
    let t (j : ℕ) : ℝ := (3 : ℝ) ^ (q * (outerScale 2 (Mdep + b + 2) ι j : ℝ))
    have ht0 (j : ℕ) : 0 ≤ t j := by positivity
    have ht (j : ℕ) : (recursionRate d Ccmp Λ q)⁻¹ ^ j * t j ≤ (1 / 2) ^ j :=
      source_decay hq.1 (zero_le_one.trans hR1) hRe hdepth j
    have hNmul : (N : ℤ) = 2 + K * (Mdep + b + 2 : ℕ) := rfl
    have h := average_leaves_source_le (n0 := 2) (z := z) (b := b) (Mdep := Mdep) (ι := ι) (K := K)
      (G := fun j v ↦ IsGood M γ q Λ ε₂ b Mdep 2 z ι j v ω)
      (f := fun p ↦ M.nu * vecNormSq (WithLp.ofLp (u.2 p))) (q := q) (ρ' := ρ')
      (A := sourceConstant d Ccmp ε₂ q S c * (1 + x)) (u := fun j ↦ shellConstant d b Λ q * t j * x)
      (a := fun j ↦ sourceConstant d Ccmp ε₂ q S c * (1 + x) * t j) (n := -N)
      (fun _ ↦ mul_nonneg M.nu_pos.le (vecNormSq_nonneg _))
        (integrable_dissipationDensity M.nu u.2).integrableOn hq hρ'
      (hρ.trans_le hρ1.le) (by lia) (fun j ↦ by have := ht0 j; positivity)
        (fun j ↦ by have := ht0 j; positivity)
      (by positivity) (fun j _ ↦ ?_) (fun j hj v hv hg ↦ ⟨hg.1, ?_⟩) ?_
    · refine le_trans ?_ (h.trans ?_)
      · rw [hρ]
        exact le_of_eq rfl
      · have hsum : ∑ j ∈ Finset.Icc 1 (K - 2), shellConstant d b Λ q * t j * x ≤
            shellConstant d b Λ q * X ^ (2 * q) := by
          have h₁ : ∑ j ∈ Finset.Icc 1 (K - 2), t j ≤ 1 := (Finset.sum_le_sum fun j _ ↦
            (le_mul_of_one_le_left (ht0 j) (one_le_pow₀ hR1)).trans (ht j)).trans
              (sum_half_le_one _)
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          exact mul_le_mul (mul_le_of_le_one_right hCΞ h₁) hx hx0 hCΞ
        refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hsum) (by positivity))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hx) hA₀)) ?_
            (by positivity)
        exact add_nonneg (Real.rpow_nonneg (cellDissipation_nonneg M.nu_pos _ _) q) (by positivity)
    · rw [hρ]
      have := mul_le_mul_of_nonneg_left (ht j)
        (by positivity : 0 ≤ sourceConstant d Ccmp ε₂ q S c * (1 + x))
      linarith only [this]
    · obtain ⟨-, herr, hsh, hbot⟩ := hg
      have hj' := Finset.mem_Icc.1 hj
      have hl := innerScale_add 2 b (Mdep + b + 2) ι j
      have htop := outerScale_le 2 (Mdep + b + 2) ι j
      have hn : 2 - N ≤ innerScale 2 b (Mdep + b + 2) ι j := by
        rw [innerScale, outerScale, hNmul]
        have h₁ : (j : ℤ) * (Mdep + b + 2 : ℕ) ≤ (K - 2) * (Mdep + b + 2 : ℕ) :=
          mul_le_mul_of_nonneg_right (by lia) (by positivity)
        have h₂ : ((K : ℤ) - 2) * (Mdep + b + 2 : ℕ) = K * (Mdep + b + 2 : ℕ) - 2 *
          (Mdep + b + 2 : ℕ) := by ring
        push_cast at h₁ h₂ ⊢
        lia
      have h := H v Mdep (by lia) hn hmol hv herr hsh hbot
      rw [innerScale_sub, hl] at h
      exact h
    · rw [outerScale, hNmul]
      have h₁ : ((K - 1 : ℕ) : ℤ) * (Mdep + b + 2 : ℕ) = K * (Mdep + b + 2 : ℕ) -
        (Mdep + b + 2 : ℕ) := by
        rw [Nat.cast_sub (by lia)]
        ring
      lia
  have h := average_goodLeaf_source_le (M := M) (γ := γ) (q := q) (Λ := Λ) (ε₂ := ε₂)
    (δ := ε / 10) (b := b)
    (Mdep := Mdep) (n0 := 2) (z := z) (K := K) (ω := ω) (n := -N)
    (Y := fun x ↦ cellDissipation M.nu u.2 (cube x (-N)) ^ q) hρ0 hρ1.le (by lia)
    (fun _ ↦ Real.rpow_nonneg (cellDissipation_nonneg M.nu_pos _ _) q) hshift
  refine h.trans_eq ?_
  rw [mul_pow]
  ring

end ScalarMultifractal.Forced
