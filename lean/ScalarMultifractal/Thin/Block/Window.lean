module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.cube_isDomain
public import ScalarMultifractal.Thin.Block.Selection
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.LinearSlope
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Variance.Main.Child
import MatrixChaos.Common.Euler.MomentsQ.Increment
import ScalarMultifractal.Thin.Block.Geometry

/-! # The energies of the selected cells (Lemma 9.6)

Source: `sections/09-thin.tex:80`: the bounds `¼ P w ≤ D_Q ≤ 4 P w` and `D_{V_Q} ≤ 16·3^d D_Q` for the
cells selected on the event of the block, common to the cases (a) and (b). -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- The comparison of the energies of a cell and of its tile with `P w`. -/
private theorem energy_bounds {P w wm DQ DC vQ fQ fC : ℝ} (hP : 0 < P) (hw : wm ≤ w)
    (hvQ : |vQ - P * w| ≤ P * (w / 8)) (h₁ : DQ ≤ 2 * vQ + 2 * fQ) (h₂ : vQ ≤ 2 * DQ + 2 * fQ)
    (h₃ : DC ≤ 2 * (P * w) + 2 * fC) (h₄ : fQ ≤ P * wm / 64) (h₅ : fC ≤ P * wm / 64)
    (hwm : 0 < wm) : P * w / 4 ≤ DQ ∧ DQ ≤ 4 * (P * w) ∧ DC ≤ 4 * (P * w) := by
  have h := mul_le_mul_of_nonneg_left hw hP.le
  have h0 : 0 < P * w := mul_pos hP (hwm.trans_le hw)
  obtain ⟨h₆, h₇⟩ := abs_le.1 hvQ
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h, h0, h₆, h₇, h₁, h₂, h₃, h₄, h₅]

/-- The cells on which the remainder is large, or large on their tile, are few. -/
private theorem card_large_le {s k r : ℤ} (hsk : s ≤ k) (hkr : k ≤ r) (x : Vec d) {ν : ℝ}
    (hν : 0 ≤ ν) {R : ι → Vec d → Vec d} (hR : ∀ a, MemVectorL2 (cube x r) (R a)) {τ β : ℝ}
    (hτ : 0 < τ) (hf : energyOn ν (cube x r) R ≤ β * τ) :
    ∃ F : Finset (Fin d → ℤ), (F.card : ℝ) ≤ 2 * β * (cellFin d s r).card ∧
      ∀ c ∈ cellIndex d k r, ∀ a ∈ cellIndex d s k, crvar2Fine s k c a ∉ F →
        energyOn ν (cube (x + latticePt s (crvar2Fine s k c a)) s) R ≤ τ ∧
        energyOn ν (cube (x + latticePt k c) k) R ≤ τ := by
  classical
  let F₁ := (cellFin d s r).filter fun y ↦ τ < energyOn ν (cube (x + latticePt s y) s) R
  let T := (cellFin d k r).filter fun c ↦ τ < energyOn ν (cube (x + latticePt k c) k) R
  let F₂ := (T ×ˢ cellFin d s k).image fun p ↦ crvar2Fine s k p.1 p.2
  have h₁ : (F₁.card : ℝ) ≤ β * (cellFin d s r).card :=
    card_filter_lt_le _ (fun y _ ↦ energyOn_nonneg hν _ _) hτ
      (sum_energyOn_cells (hsk.trans hkr) x ν hR) hf
  have h₂ : (T.card : ℝ) ≤ β * (cellFin d k r).card :=
    card_filter_lt_le _ (fun y _ ↦ energyOn_nonneg hν _ _) hτ (sum_energyOn_cells hkr x ν hR) hf
  have h₃ : (F₂.card : ℝ) ≤ β * (cellFin d s r).card := by
    rw [card_image_fine hsk hkr le_rfl (Finset.filter_subset _ _), Nat.cast_mul,
      ← card_cells_mul d hsk hkr, Nat.cast_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)
  refine ⟨F₁ ∪ F₂, ?_, fun c hc a ha hF ↦ ?_⟩
  · have h : ((F₁ ∪ F₂).card : ℝ) ≤ F₁.card + F₂.card := by exact_mod_cast Finset.card_union_le F₁ F₂
    linarith only [h, h₁, h₃]
  · rw [Finset.mem_union, not_or] at hF
    refine ⟨not_lt.1 fun h ↦ hF.1 (Finset.mem_filter.2
      ⟨mem_cellFin.2 (fine_mem hsk hkr hc ha), h⟩), not_lt.1 fun h ↦ hF.2 ?_⟩
    exact Finset.mem_image.2 ⟨(c, a), Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨mem_cellFin.2 hc, h⟩, mem_cellFin.2 ha⟩, rfl⟩

/-- A multiple of a nonzero slope family is a unit family. -/
private theorem exists_unit_slope {S : ι → Vec d} (hS : 0 < slopeSq S) :
    ∃ S₁ : ι → Vec d, slopeSq S₁ = 1 ∧ ∀ Y : Mat d, quadForm S Y = slopeSq S * quadForm S₁ Y := by
  have h : (√(slopeSq S))⁻¹ ^ 2 = (slopeSq S)⁻¹ := by rw [inv_pow, Real.sq_sqrt hS.le]
  refine ⟨fun a ↦ (√(slopeSq S))⁻¹ • S a, ?_, fun Y ↦ ?_⟩
  · rw [slopeSq_smul, h, inv_mul_cancel₀ hS.ne']
  · rw [quadForm_smul_left, h, mul_inv_cancel_left₀ hS.ne']

/-- **The selected cells.** On the event of the block `I = x + □_r`, let `U` be a family of fields on
`I` close to the gradients of the affine solutions with the slopes `S` on `W_I`. Then for each of
the exponents `σ` at least `8βn'` cells `Q` have `V_Q ⊆ I`, pass the tests (iii), are balanced with the
constant `16·3^d`, and have energy comparable with `P w`, `w ∈ (e^{(σ-θ)L}, e^{(σ+θ)L})`. -/
theorem exists_selected_cells [NeZero d] {M : ABKModel d} {γ : ℝ} {b : ℕ} {t θ L B wm β η σ : ℝ}
    {X : Finset ℝ} {N : Finset (ι → Vec d)} {x : Vec d} {r s : ℤ} (hs : s + (b + 3 : ℕ) ≤ r)
    (hβ : 0 < β) {ω : ℤ → ShellField d}
    (hω : ω ∈ blockEvent M γ b t θ L B (50 * 3 ^ d * β) (wm / 8) β X N x r s)
    (hN : ∀ S ∈ N, slopeSq S = 1)
    (hnet : ∀ S : ι → Vec d, slopeSq S = 1 → ∃ S' ∈ N, ∑ a, vecNorm (S a - S' a) ≤ η)
    (hη : 0 ≤ η) (hB : 0 < B) (hθL : 0 < θ * L) (hσ : σ ∈ X) (hwm : 0 < wm)
    (hwσ : wm ≤ Real.exp ((σ - θ) * L))
    (hsmall : 4 * B * η ≤ (1 - Real.exp (-(θ * L / 4))) * Real.exp ((σ - 3 * θ / 4) * L))
    {S : ι → Vec d} (hS : 0 < slopeSq S) {U : ι → Vec d → Vec d}
    (hU : ∀ a, MemVectorL2 (cube x r) (U a))
    (hf : energyOn M.nu (cube x r) (fun a y ↦ U a y - solutionGrad (cube x (r + 2))
        (cube_isDomain x (r + 2)) (coeffField M.nu (r + 2) ω) (coeffField_isUniformlyElliptic
          M.nu_pos (r + 2) ω (cube_isDomain x (r + 2)).2.1) (S a) 0 y) ≤
      wm * β / 256 * (sigmaBar M (r + 2) * slopeSq S)) :
    ∃ A ⊆ cellFin d s r, 8 * β * (cellFin d s r).card ≤ (A.card : ℝ) ∧ ∀ y ∈ A,
      cube (x + latticePt s y) (s + 2 + b) ⊆ cube x r ∧
      CellTests γ M b t (x + latticePt s y) s (r + 2) ω ∧
      0 < energyOn M.nu (cube (x + latticePt s y) s) U ∧
      energyOn M.nu (cube (x + latticePt s y) (s + 2 + b)) U ≤
        16 * 3 ^ d * energyOn M.nu (cube (x + latticePt s y) s) U ∧
      ∃ w : ℝ, Real.exp ((σ - θ) * L) < w ∧ w < Real.exp ((σ + θ) * L) ∧
        sigmaBar M (r + 2) * slopeSq S * w / 4 ≤ energyOn M.nu (cube (x + latticePt s y) s) U ∧
        energyOn M.nu (cube (x + latticePt s y) s) U ≤ 4 * (sigmaBar M (r + 2) * slopeSq S * w) := by
  classical
  have hσ0 : 0 < sigmaBar M (r + 2) := (Annealed.sigmaBar M (r + 2)).2
  have hν := M.nu_pos.le
  set P := sigmaBar M (r + 2) * slopeSq S with hPdef
  have hP : 0 < P := mul_pos hσ0 hS
  set V : ι → Vec d → Vec d := fun a ↦ solutionGrad (cube x (r + 2)) (cube_isDomain x (r + 2))
    (coeffField M.nu (r + 2) ω) (coeffField_isUniformlyElliptic M.nu_pos (r + 2) ω
      (cube_isDomain x (r + 2)).2.1) (S a) 0 with hV
  have hIW : cube x r ⊆ cube x (r + 2) := TwoLevel.chainA_cube_subset x (by omega)
  have hVI (a : ι) : MemVectorL2 (cube x r) (V a) :=
    (TwoLevel.memLp_slope_add_grad x (r + 2) (S a) _).mono_measure (Measure.restrict_mono hIW le_rfl)
  obtain ⟨S₁, hS₁, hS₁S⟩ := exists_unit_slope hS
  obtain ⟨S', hS'N, hS'⟩ := hnet S₁ hS₁
  have hvT {T : Set (Vec d)} (hT : T ⊆ cube x r) :
      energyOn M.nu T V = P * quadForm S₁ (windowEnergyTensor M x (r + 2) T ω) := by
    rw [hV, energyOn_solutionGrad M x (r + 2) (hT.trans hIW) ω S, hS₁S, hPdef, mul_assoc]
  obtain ⟨A, hA, hAcard, hAy⟩ := exists_good_cells hs hω hS'N hσ
  have hsk : s ≤ s + (b + 3 : ℕ) := by omega
  have hmk : s + (b + 2 : ℕ) ≤ s + (b + 3 : ℕ) := by omega
  have hVk : s + 2 + b + 1 = s + (b + 3 : ℕ) := by push_cast; ring
  obtain ⟨F, hF, hFy⟩ := card_large_le hsk hs x hν (fun a ↦ (hU a).sub (hVI a))
    (by positivity : 0 < P * wm / 64) (β := β / 4) (hf.trans_eq (by ring))
  refine ⟨A \ F, Finset.sdiff_subset.trans hA, ?_, fun y hy ↦ ?_⟩
  · have c : (A.card : ℝ) ≤ (A \ F).card + F.card := by
      have := Finset.le_card_sdiff F A
      exact_mod_cast (by omega : A.card ≤ (A \ F).card + F.card)
    have : 0 ≤ β * (cellFin d s r).card := by positivity
    linarith only [c, hF, hAcard, this]
  · obtain ⟨hyA, hyF⟩ := Finset.mem_sdiff.1 hy
    obtain ⟨htest, c, hc, a, ha, rfl, hcut, hfrob⟩ := hAy y hyA
    have ha' := IntermittentField.quenched_cellIndex_mono hmk ha
    obtain ⟨f₁, f₂⟩ := hFy c hc a ha' hyF
    have hCI : cube (x + latticePt (s + (b + 3 : ℕ)) c) (s + (b + 3 : ℕ)) ⊆ cube x r :=
      cube_cell_subset x hs hc
    have hQI := cube_cell_subset x (hsk.trans hs) (fine_mem hsk hs hc ha')
    have hVC : cube (x + latticePt s (crvar2Fine s (s + (b + 3 : ℕ)) c a)) (s + 2 + b) ⊆
        cube (x + latticePt (s + (b + 3 : ℕ)) c) (s + (b + 3 : ℕ)) := by
      rw [crvar2_latticePt_fine _ _ _ _ hsk, ← add_assoc]
      exact cube_middle_subset _ (by omega) (by omega) ha
    obtain ⟨w₁, w₂⟩ := band_of_net hS₁ (hN S' hS'N) hη hS' hB hθL hsmall hcut
    have hsub {T : Set (Vec d)} (hT : T ⊆ cube x r) {G : ι → Vec d → Vec d}
        (hG : ∀ a, MemVectorL2 (cube x r) (G a)) (a : ι) : MemVectorL2 T (G a) :=
      (hG a).mono_measure (Measure.restrict_mono hT le_rfl)
    have g₁ := energyOn_le_two_add hν (hsub hQI hU) (hsub hQI hVI)
    have g₂ := energyOn_le_two_add hν (hsub hQI hVI) (hsub hQI hU)
    have g₃ := energyOn_le_two_add hν (hsub hCI hU) (hsub hCI hVI)
    rw [energyOn_sub_comm] at g₂
    rw [hvT hCI] at g₃
    set w := quadForm S₁ (windowEnergyTensor M x (r + 2)
      (cube (x + latticePt (s + (b + 3 : ℕ)) c) (s + (b + 3 : ℕ))) ω)
    have hvQ : |energyOn M.nu (cube (x + latticePt s (crvar2Fine s (s + (b + 3 : ℕ)) c a)) s) V -
        P * w| ≤ P * (w / 8) := by
      rw [hvT hQI, ← mul_sub, abs_mul, abs_of_pos hP]
      refine mul_le_mul_of_nonneg_left ?_ hP.le
      rw [← quadForm_sub]
      refine (abs_quadForm_le _ _).trans ?_
      rw [hS₁, mul_one]
      exact hfrob.trans (div_le_div_of_nonneg_right (hwσ.trans w₁.le) (by norm_num))
    obtain ⟨k₁, k₂, k₃⟩ := energy_bounds hP (hwσ.trans w₁.le) hvQ g₁ g₂ g₃ f₁ f₂ hwm
    have hPw : 0 < P * w := mul_pos hP ((Real.exp_pos _).trans w₁)
    refine ⟨hVC.trans hCI, htest, lt_of_lt_of_le (by positivity) k₁, ?_, w, w₁, w₂, k₁, k₂⟩
    have hV3 := energyOn_le_three_pow hν (k := s + 2 + b) (hVk ▸ hVC) (hVk ▸ hsub hCI hU)
    rw [hVk] at hV3
    refine hV3.trans ?_
    have h3 : (0 : ℝ) < 3 ^ d := by positivity
    refine (mul_le_mul_of_nonneg_left k₃ h3.le).trans ?_
    have k₄ := mul_le_mul_of_nonneg_left k₁ h3.le
    linarith only [k₄]

end ScalarMultifractal.Thin.Block
