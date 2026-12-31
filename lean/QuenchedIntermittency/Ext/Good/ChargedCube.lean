module

public import QuenchedIntermittency.Ext.Good.Moment
public import QuenchedIntermittency.Lower.Bad.Path
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.structureFn
import QuenchedIntermittency.Ext.Good.Ceiling
import QuenchedIntermittency.Lower.Main.GoodScale
import QuenchedIntermittency.Lower.Main.Interior
import QuenchedIntermittency.Lower.Main.ScaleMoment
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import IntermittentField.Corollaries.DissPair.Energy

/-! # The subquadratic comparison on a charged cube

Step 4, `05-lower.tex:36–42`, with the moment calculation of *The multifractal structure*,
`06-pressure.tex:161`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- On the energy and bad-volume event of Step 4, the cell readouts and the
normalized Lemma 5.5 scale comparison give the subquadratic lower bound.
The readouts are needed only at good interior cells at the tested scales. -/
theorem qgood_charged_cube_of_cell_readouts_of_one_le {d : ℕ} [NeZero d]
    (M : ABKModel d) (ω : ℤ → ShellField d) (e' ξ : Vec d) {p γ h : ℝ}
    (hp : 1 ≤ p) (hp₂ : p < 2) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hh : 1 ≤ h)
    {n m m' k : ℤ} (hmn : n + 2 ≤ m) (hnk : n + 5 ≤ m' - k)
    (y : Fin d → ℤ) {Δ b : ℕ} (hΔ : 4 ≤ Δ)
    (hkΔ : 25 * (Δ : ℤ) ≤ k) (hkb : 2 * (b : ℤ) + 20 ≤ k)
    {B Cc ε cw Cα C₁ K Cσ cσ Cexp Cs η : ℝ}
    (hB : 0 < B) (hCc : 0 < Cc) (hε : 16 * Cc * B * ε ^ 2 ≤ 1 / 25) (hcw : 0 < cw)
    (hα : 0 ≤ Cα) (hK : 0 < K) (hcσ : 0 < cσ) (hexp : 0 ≤ Cexp)
    (hCs : 0 < Cs) (hη : 0 < η)
    (good : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d)) :
    let U := cube (latticePt m' y) m'
    U ⊆ cube (0 : Vec d) (m - 2) →
    η ≤ vecDot ξ (matVecMul (energyTensor M m U ω) ξ) →
    C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
      ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
        (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 →
    let L := m' - k
    let T := lowT Δ k
    let I := lowInteriorRegion U (m' - lowS k)
    let V := lowBadRegion L I (lowBadCellEvent L Δ T good) ω
    let g := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
    let f (x : Vec d) := M.nu * vecNormSq (g x)
    let F (z : Fin d → ℤ) :=
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p
    (∫ x in U \ I, f x) + (∫ x in V, f x) ≤
      C₁ * ((k : ℝ) + 3) ^ 12 * (sigmaBar M m * volume.real U) *
        (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
        ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
          (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) →
    (∀ x ∈ U, ∀ s : ℤ, lowS k ≤ m - s →
      (∫ z in cube x s, f z) ≤ K * ((k : ℝ) + 3) ^ 12 * sigmaBar M m *
        (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - s : ℤ) : ℝ)) * volume.real (cube x s)) →
    (∀ l : ℤ, ∀ hLl : L ≤ l, l + 2 + b ≤ m' - lowS k →
      let S := structureFn M e' p (l + 2) n (by dsimp only [L] at hLl; omega)
      cσ * (3 : ℝ) ^ (γ * ((m - l : ℤ) : ℝ)) ≤ sigmaBar M m / sigmaBar M (l + 2) ∧
      sigmaBar M m / sigmaBar M (l + 2) ≤ Cσ * (3 : ℝ) ^ (γ * ((m - l : ℤ) : ℝ)) ∧
      ENNReal.ofReal (Cs * (3 : ℝ) ^ (-(γ * growthExponent d p * (1 + Cexp / h) * ((m - l : ℤ) : ℝ)))) *
        structureFn M e' p m n hmn ≤ S) →
    (∀ l : ℤ, ∀ hLl : L ≤ l, l + 2 + b ≤ m' - lowS k →
      ∀ j, latticePt l j ∈ I → ω ∈ good l j →
      ∃ r Mq : ℝ, 0 ≤ r ∧ 0 ≤ Mq ∧
        r ^ 2 ≤ 192 * (3 : ℝ) ^ ((2 + (d : ℝ)) * (b : ℝ)) * Mq ^ 2 ∧
        (∫ x in cube (latticePt l j) l, f x) ≤
          16 * Cc * (sigmaBar M (l + 2) * ((3 : ℝ) ^ l) ^ d * (1 / 12 * r ^ 2 + ε ^ 2 * Mq ^ 2)) ∧
        sigmaBar M (l + 2) * Mq ^ 2 ≤ B * ((∫ x in cube (latticePt l j) (l + 2 + b), f x) /
          ((3 : ℝ) ^ (l + 2 + b)) ^ d) ∧
        (Mq ^ 2 ≤ B / (3 / (200 * Cc)) * r ^ 2 →
          ENNReal.ofReal (4 / 5 * (cw * r / 2) ^ p) * structureFn M e' p (l + 2) n (by dsimp only [L] at hLl; omega) ≤
            ENNReal.ofReal (cellAvg (lowCellsOf n l j) fun z ↦ F z.1))) →
    let H := max 1 (192 * (3 : ℝ) ^ ((2 + (d : ℝ)) * (b : ℝ)) * B * K * Cσ)
    ENNReal.ofReal (4 / 5 * (cw / 2) ^ p * (3 / (200 * Cc) * cσ) * Cs / H * η *
      ((k : ℝ) + 3)⁻¹ ^ 6 *
      (3 : ℝ) ^ (-((Cα + Cexp) * Real.sqrt γ * ((m - m' + k : ℤ) : ℝ)))) * structureFn M e' p m n hmn ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n m' y) fun z ↦ F z.1) := by
  classical
  intro U hU hcharge hthreshold L T I V g f F hdiscard hsmall hscales hread H
  have hUm : U ⊆ cube 0 m := hU.trans (TwoLevel.chainA_cube_subset _ (by omega))
  have htop : m' ≤ m := FirstOrder.foGood_scale_le hUm
  let s := m' - lowS k
  have hs₀ : 0 ≤ lowS k := Int.ediv_nonneg (by omega) (by norm_num)
  have hLs : L ≤ s := by dsimp [L, s, lowS]; omega
  have hsm : s ≤ m' := by dsimp only [s]; omega
  have hT : 0 < T := by
    have H := le_mul_lowT hΔ hkΔ
    by_contra! h
    have hzero : lowT Δ k = 0 := Nat.eq_zero_of_le_zero h
    simp only [hzero, Nat.cast_zero] at H
    omega
  have hlmax (t : Fin T) : lowScale L 0 Δ (t.val + 1) + 2 + b ≤ s := by
    have ht := lowScale_top_le (show 0 < Δ by omega) (m' := m') hkb
    have hmul := mul_le_mul_of_nonneg_right
      (show (t.val : ℤ) + 1 ≤ (T : ℤ) by exact_mod_cast t.isLt) (Nat.cast_nonneg (α := ℤ) Δ)
    simp only [lowScale, sub_zero, Nat.cast_add, Nat.cast_one, L, T, s] at ht hmul ⊢
    linarith only [ht, hmul]
  have hnon (x : Vec d) : 0 ≤ f x := mul_nonneg M.nu_pos.le (vecNormSq_nonneg _)
  have hf : f = fun x ↦ sigmaBar M m * dpairF M m ξ ω x := by
    funext x
    change M.nu * vecNormSq (g x) = _
    have hs : sigmaBar M m ≠ 0 := (Annealed.sigmaBar M m).2.ne'
    rw [dpairF, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have hfI : IntegrableOn f U := hf.symm ▸ ((dpairF_integrableOn M m ξ ω).mono_set hUm).const_mul _
  have hvol : volume.real U = ((3 : ℝ) ^ m') ^ d := TwoLevel.chain_volume_cube _ _
  have hY : η * (sigmaBar M m * ((3 : ℝ) ^ m') ^ d) ≤ ∫ x in U, f x := by
    rw [hf, integral_const_mul, dpairF_setIntegral M m ξ ω hUm, ← hvol]
    have hσ := (Annealed.sigmaBar M m).2.le
    have hv : 0 ≤ volume.real U := ENNReal.toReal_nonneg
    calc
      _ = sigmaBar M m * (volume.real U * η) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcharge hv) hσ
  have hdisc : (∫ x in U \ I, f x) + (∫ x in V, f x) ≤ 1 / 5 * ∫ x in U, f x := by
    apply hdiscard.trans
    let a := (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ))
    let b' := (3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
      (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))
    change C₁ * ((k : ℝ) + 3) ^ 12 * (sigmaBar M m * volume.real U) * a * b' ≤ _
    rw [hvol]
    have hh := mul_le_mul_of_nonneg_left hthreshold
      (mul_nonneg (Annealed.sigmaBar M m).2.le (show 0 ≤ ((3 : ℝ) ^ m') ^ d by positivity))
    change (sigmaBar M m * ((3 : ℝ) ^ m') ^ d) * (C₁ * ((k : ℝ) + 3) ^ 12 * a * b') ≤
      (sigmaBar M m * ((3 : ℝ) ^ m') ^ d) * (η / 5) at hh
    calc
      _ = (sigmaBar M m * ((3 : ℝ) ^ m') ^ d) * (C₁ * ((k : ℝ) + 3) ^ 12 * a * b') := by ring
      _ ≤ _ := hh
      _ = 1 / 5 * (η * (sigmaBar M m * ((3 : ℝ) ^ m') ^ d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hY (by norm_num)
  have hlmax₀ (t : Fin T) : lowScale L 0 Δ (t.val + 1) ≤ s := by
    have := hlmax t
    omega
  obtain ⟨t, P, hP, hE⟩ :=
    qilowC_select_energy_scale ω y hT hLs hsm hlmax₀
      good f hnon hfI hdisc
  let l := lowScale L 0 Δ (t.val + 1)
  have hlL : L ≤ l := by
    simp only [l, lowScale, sub_zero, le_add_iff_nonneg_right]
    positivity
  have hlmax' : l + 2 + b ≤ s := hlmax t
  have hlm' : l ≤ m' := by omega
  have hUne : U ≠ Set.univ := by
    intro he
    have hcompact := (cube_isDomain (latticePt m' y) m').2.1.isCompact_closure
    change IsCompact (closure U) at hcompact
    rw [he, closure_univ] at hcompact
    exact hcompact.ne_univ rfl
  have hPsub j (hj : j ∈ P) : cube (latticePt l j) (l + 2 + b) ⊆ U :=
    subset_closure.trans (qilowC_closure_cube_subset_of_mem_interior hUne hlmax' (hP j hj).1)
  have hlocal j (hj : j ∈ P) := hread l hlL hlmax' j (hP j hj).1 (hP j hj).2
  choose! r Mq hr _ hfit hEn hO hMom using hlocal
  let c₁ := 3 / (200 * Cc)
  let G := P.filter (fun j ↦ Mq j ^ 2 ≤ B / c₁ * r j ^ 2)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hσl : 0 < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
  have hdepth : l + (↑(b + 2) : ℤ) = l + 2 + b := by push_cast; ring
  obtain ⟨hsub, hmass⟩ := qilowC_retained_cell_slope_mass (k := b + 2) hlm' y hnon hfI hB hCc hε
    hσl P r Mq (by simpa only [hdepth] using hPsub) hE hY hEn (by simpa only [hdepth] using hO)
  obtain ⟨hσlo, hσhi, hscale⟩ := hscales l hlL hlmax'
  let r' (q : Fin d → ℤ) := if q ∈ P then r q else 0
  have hr' q : 0 ≤ r' q := by by_cases hq : q ∈ P <;> simp [r', hq, hr]
  have hEq q (hq : q ∈ G) : r' q = r q := ite_eq_left (Finset.mem_filter.1 hq).1
  have hmass' : (c₁ * cσ) * η * (3 : ℝ) ^ (γ * ((m - l : ℤ) : ℝ)) ≤
      (∑ q ∈ G, r' q ^ 2) / ((lowCellsOf l m' y).ncard : ℝ) := by
    change c₁ * η * _ ≤ (∑ q ∈ G, r q ^ 2) / _ at hmass
    rw [Finset.sum_congr rfl fun q hq ↦ congrArg (· ^ (2 : ℕ)) (hEq q hq)]
    calc
      _ = c₁ * η * (cσ * (3 : ℝ) ^ (γ * ((m - l : ℤ) : ℝ))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hσlo (by positivity)).trans hmass
  have hln : n + 2 ≤ l + 2 := by dsimp only [L] at hlL; omega
  have hcell q (hq : q ∈ G) :
      ENNReal.ofReal (4 / 5 * (cw / 2) ^ p * r' q ^ p) * structureFn M e' p (l + 2) n hln ≤
        ENNReal.ofReal (cellAvg (lowCellsOf n l q) fun z ↦ F z.1) := by
    obtain ⟨hPq, hosc⟩ := Finset.mem_filter.1 hq
    have key := hMom q hPq hosc
    rwa [show cw * r q / 2 = cw / 2 * r q by ring, Real.mul_rpow (by positivity) (hr q hPq),
      ← mul_assoc, ← hEq q hq] at key
  have hceil q (hq : q ∈ G) :
      r' q ^ 2 ≤ H * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ ((γ + 2 * Cα * Real.sqrt γ) * ((m - l : ℤ) : ℝ)) := by
    have hPq := (Finset.mem_filter.1 hq).1
    have hx : latticePt l q ∈ U := hPsub q hPq (TwoLevel.twoRem_centre_mem_cube _ _)
    have hsmall' := hsmall _ hx (l + 2 + b) (by omega)
    rw [hEq q hq]
    have Hq := qgood_slope_sq_le_of_small_cube_energy M (latticePt l q) m l k b
      (γ := γ) (Cσ := Cσ) hK.le hα hB.le f (hfit q hPq)
    exact (Hq (by rw [measureReal_def, TwoLevel.chain_volume_cube]; exact hO q hPq) hσhi hsmall').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (by positivity))
  have hresult := qgood_interior_moment_of_retained_cells_of_one_le (D := ((m - m' + k : ℤ) : ℝ))
    (show n ≤ l by dsimp only [L] at hlL; omega) hlm' y G hsub r' F hr'
    (fun z ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) hp hp₂ (by positivity) (mul_nonneg hc₁.le hcσ.le)
    hη.le (le_max_left ..) (by exact_mod_cast (show 0 ≤ k by omega)) hγ hγ₁ hα hexp hh
    (by exact_mod_cast (show 0 ≤ m - l by omega))
    (by exact_mod_cast (show m - l ≤ m - m' + k by dsimp [L] at hlL; omega)) hCs.le
    _ _ hmass' hceil hcell hscale
  simpa only [c₁, inv_pow] using hresult

/-- On the energy and bad-volume event of Step 4, the cell readouts and the
normalized Lemma 5.5 scale comparison give the subquadratic lower bound.
The readouts are needed only at good interior cells at the tested scales. -/
theorem qgood_charged_cube_of_cell_readouts {d : ℕ} [NeZero d]
    (M : ABKModel d) (ω : ℤ → ShellField d) (e' ξ : Vec d) {p γ h : ℝ}
    (hp : 1 < p) (hp₂ : p < 2) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hh : 1 ≤ h)
    {n m m' k : ℤ} (hmn : n + 2 ≤ m) (hnk : n + 5 ≤ m' - k)
    (y : Fin d → ℤ) {Δ b : ℕ} (hΔ : 4 ≤ Δ)
    (hkΔ : 25 * (Δ : ℤ) ≤ k) (hkb : 2 * (b : ℤ) + 20 ≤ k)
    {B Cc ε cw Cα C₁ K Cσ cσ Cexp Cs η : ℝ}
    (hB : 0 < B) (hCc : 0 < Cc) (hε : 16 * Cc * B * ε ^ 2 ≤ 1 / 25) (hcw : 0 < cw)
    (hα : 0 ≤ Cα) (hK : 0 < K) (hcσ : 0 < cσ) (hexp : 0 ≤ Cexp)
    (hCs : 0 < Cs) (hη : 0 < η)
    (good : ℤ → (Fin d → ℤ) → Set (ℤ → ShellField d)) :
    let U := cube (latticePt m' y) m'
    U ⊆ cube (0 : Vec d) (m - 2) →
    η ≤ vecDot ξ (matVecMul (energyTensor M m U ω) ξ) →
    C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
      ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
        (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 →
    let L := m' - k
    let T := lowT Δ k
    let I := lowInteriorRegion U (m' - lowS k)
    let V := lowBadRegion L I (lowBadCellEvent L Δ T good) ω
    let g := solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) ξ 0
    let f (x : Vec d) := M.nu * vecNormSq (g x)
    let F (z : Fin d → ℤ) :=
      vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p
    (∫ x in U \ I, f x) + (∫ x in V, f x) ≤
      C₁ * ((k : ℝ) + 3) ^ 12 * (sigmaBar M m * volume.real U) *
        (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
        ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
          (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) →
    (∀ x ∈ U, ∀ s : ℤ, lowS k ≤ m - s →
      (∫ z in cube x s, f z) ≤ K * ((k : ℝ) + 3) ^ 12 * sigmaBar M m *
        (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - s : ℤ) : ℝ)) * volume.real (cube x s)) →
    (∀ l : ℤ, ∀ hLl : L ≤ l, l + 2 + b ≤ m' - lowS k →
      let S := structureFn M e' p (l + 2) n (by dsimp only [L] at hLl; omega)
      cσ * (3 : ℝ) ^ (γ * ((m - l : ℤ) : ℝ)) ≤ sigmaBar M m / sigmaBar M (l + 2) ∧
      sigmaBar M m / sigmaBar M (l + 2) ≤ Cσ * (3 : ℝ) ^ (γ * ((m - l : ℤ) : ℝ)) ∧
      ENNReal.ofReal (Cs * (3 : ℝ) ^ (-(γ * growthExponent d p * (1 + Cexp / h) * ((m - l : ℤ) : ℝ)))) *
        structureFn M e' p m n hmn ≤ S) →
    (∀ l : ℤ, ∀ hLl : L ≤ l, l + 2 + b ≤ m' - lowS k →
      ∀ j, latticePt l j ∈ I → ω ∈ good l j →
      ∃ r Mq : ℝ, 0 ≤ r ∧ 0 ≤ Mq ∧
        r ^ 2 ≤ 192 * (3 : ℝ) ^ ((2 + (d : ℝ)) * (b : ℝ)) * Mq ^ 2 ∧
        (∫ x in cube (latticePt l j) l, f x) ≤
          16 * Cc * (sigmaBar M (l + 2) * ((3 : ℝ) ^ l) ^ d * (1 / 12 * r ^ 2 + ε ^ 2 * Mq ^ 2)) ∧
        sigmaBar M (l + 2) * Mq ^ 2 ≤ B * ((∫ x in cube (latticePt l j) (l + 2 + b), f x) /
          ((3 : ℝ) ^ (l + 2 + b)) ^ d) ∧
        (Mq ^ 2 ≤ B / (3 / (200 * Cc)) * r ^ 2 →
          ENNReal.ofReal (4 / 5 * (cw * r / 2) ^ p) * structureFn M e' p (l + 2) n (by dsimp only [L] at hLl; omega) ≤
            ENNReal.ofReal (cellAvg (lowCellsOf n l j) fun z ↦ F z.1))) →
    let H := max 1 (192 * (3 : ℝ) ^ ((2 + (d : ℝ)) * (b : ℝ)) * B * K * Cσ)
    ENNReal.ofReal (4 / 5 * (cw / 2) ^ p * (3 / (200 * Cc) * cσ) * Cs / H * η *
      ((k : ℝ) + 3)⁻¹ ^ 6 *
      (3 : ℝ) ^ (-((Cα + Cexp) * Real.sqrt γ * ((m - m' + k : ℤ) : ℝ)))) * structureFn M e' p m n hmn ≤
      ENNReal.ofReal (cellAvg (lowCellsOf n m' y) fun z ↦ F z.1) :=
  qgood_charged_cube_of_cell_readouts_of_one_le M ω e' ξ hp.le hp₂ hγ hγ₁ hh hmn hnk y hΔ hkΔ hkb hB hCc hε hcw
    hα hK hcσ hexp hCs hη good

end QuenchedIntermittency
