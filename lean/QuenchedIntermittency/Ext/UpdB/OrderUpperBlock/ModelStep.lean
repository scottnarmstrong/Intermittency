module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockColumns
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockFields
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockStep
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.InnerBound
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.LocalStability.Defs.Field
import AnomalousScaling.TwoLevel.Defs.ShellBand
import AnomalousScaling.Weighted.TransferB.Fields

/-! # One block for the shells of the model

Step 5d of Section 11 (`sections/12-order.tex:187–218`) for a fixed environment: the block
step with the fields `a_{r_j}`, `∑_{r_j < k ≤ m} j_k` and the centring matrices `(k_m - k_r)_{T_r}`.
The smallness of the errors is still a hypothesis; it is removed on the good event later.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.TwoLevel
open DivergenceFormProcess.Decay
open scoped ENNReal

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- The centring matrices are skew. -/
private theorem centring_isSkew (ν : ℝ) (m r : ℤ) (ω : ℤ → ShellField d) (x : Vec d) :
    let H := volumeAverageMat (cube x r) (fun z ↦ coeffField ν m ω z - coeffField ν r ω z)
    matTranspose H = -H := by
  refine Weighted.matTranspose_volumeAverageMat_of_skew (cube_isDomain x r).1.measurableSet
    fun y _ ↦ ?_
  have h := matTranspose_shellBand ω r m y
  have e : coeffField ν m ω y - coeffField ν r ω y = shellBand ω r m y := by
    rw [coeffField_eq_add_shellBand ν ω r m y, add_sub_cancel_left]
  simpa only [e] using h

open scoped Matrix.Norms.Elementwise in
private theorem contDiff_shell_entry (j : ShellField d) (a b : Fin d) :
    ContDiff ℝ 2 fun y ↦ j y a b :=
  (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap.contDiff.comp j.contDiff_two

private theorem sum_entry_contDiff (I : Finset ℤ) (ω : ℤ → ShellField d) (i j : Fin d) :
    ContDiff ℝ 2 fun y ↦ (∑ k ∈ I, ω k y) i j := by
  simp only [Matrix.sum_apply]
  exact ContDiff.sum fun k _ ↦ contDiff_shell_entry (ω k) i j

private theorem sum_isSkew (I : Finset ℤ) (ω : ℤ → ShellField d) (y : Vec d) :
    matTranspose (∑ k ∈ I, ω k y) = -∑ k ∈ I, ω k y := by
  ext i j
  change (∑ k ∈ I, ω k y) j i = -(∑ k ∈ I, ω k y) i j
  rw [Matrix.sum_apply, Matrix.sum_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ (ω k).skew_entry y j i

/-- The shells above the cutoff of the block, split into active, buffer and outer shells. -/
private theorem sum_split {A : Type*} [AddCommMonoid A] (f : ℤ → A) {r a l m : ℤ} (h₁ : r ≤ a)
    (h₂ : a ≤ l) (h₃ : l ≤ m) : ∑ k ∈ Finset.Ioc r m, f k =
      ∑ k ∈ Finset.Ioc r a, f k + ∑ k ∈ Finset.Ioc a l, f k + ∑ k ∈ Finset.Ioc l m, f k := by
  have h {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
      ∑ k ∈ Finset.Ioc a c, f k = ∑ k ∈ Finset.Ioc a b, f k + ∑ k ∈ Finset.Ioc b c, f k := by
    rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]
  rw [h (h₁.trans h₂) h₃, h h₁ h₂]

private theorem smallness {C₅ C₃ B e R o : ℝ} (hC₅ : 0 ≤ C₅) (hC₃ : 0 ≤ C₃) (hB : 0 ≤ B)
    (he : 0 ≤ e) (hR : 0 ≤ R) (hA : (1 + (C₅ + C₃) * B + 18 * e) * R ≤ 1) (ho : o ≤ 6 * R) :
    C₅ * (B * R) ≤ 1 ∧ C₃ * (B * R) ≤ 1 ∧ 3 * e * o ≤ 1 := by
  have h₁ : 0 ≤ C₅ * (B * R) := by positivity
  have h₂ : 0 ≤ C₃ * (B * R) := by positivity
  have h₃ : 0 ≤ e * R := by positivity
  have h₄ := mul_le_mul_of_nonneg_left ho he
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h₁, h₂, h₃, h₄, hA, hR]

private theorem rate_compare {δ i o Sa Ss q e a βo h : ℝ} (hδ : 0 ≤ δ) (hi : 0 ≤ i) (ho : 0 ≤ o)
    (hSa : 0 ≤ Sa) (hSs : 0 ≤ Ss) (hq : 0 ≤ q) (he : 0 ≤ e) (ha : 0 ≤ a) (hβo : βo = e * o)
    (hh : h = a * q) :
    δ + i + βo + h + Sa + Ss ≤ (1 + e) * (δ + i + o + (1 + a) * q + Sa + Ss) := by
  subst hβo hh
  have h₁ : 0 ≤ e * (δ + i + (1 + a) * q + Sa + Ss) := by positivity
  linarith only [h₁, hδ, hi, ho, hq]

/-- **One block of the model**, with the smallness of the errors as a hypothesis. The gap `g`, the
weight `K` and the constant `C₇` do not depend on the length `L` of the block. -/
theorem exists_block_shells (d : ℕ) [NeZero d] (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) :
    ∃ (g : ℕ) (ε K C₇ : ℝ), 1 ≤ g ∧ 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ K ∧ 1 ≤ C₇ ∧
      ∀ L : ℕ, ∃ C₅ A : ℝ, 1 ≤ C₅ ∧ 1 ≤ A ∧
      ∀ (M : ABKModel d), M.gamma ≤ 1 / 1024 → M.gamma * (L + 4 : ℕ) ≤ 1 →
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω → ∀ (x : Vec d) (l m b : ℤ),
      l + 2 ≤ m → l + 2 ≤ b →
      (sigmaBar M (l - (L + 4)))⁻¹ * (3 : ℝ) ^ (M.gamma * ((l - (L + 4) : ℤ) : ℝ)) ≤
        c * Real.sqrt M.gamma →
      sigmaBar M (l + 2) ≤ 2 * sigmaBar M l →
      blockPi M.gamma x ω l ≠ ∞ → A * Real.sqrt (blockPi M.gamma x ω l).toReal ≤ 1 →
      fullFieldError M m x ω l ≤ 1 → fullFieldError M m x ω (l + 2) ≤ 1 →
      ∑ r ∈ Finset.Icc (l - (L + 5)) l, blockFieldError M L x l ω r ≤ ε →
      ∑ r ∈ Finset.Icc (l - (L + 5) - g) (l - (L + 5)), fullFieldError M m x ω r ≤ ε →
      1 ≤ matrixOperatorNorm (1 + activeMatrix M L x l ω) →
      matrixOperatorNorm (activeMatrix M L x l ω) ≤ 1 → blockDefect M L x l ω ≤ 1 →
      ∀ u : H1Function (cube x b),
      IsDivFormWeakSolutionOn (fun y ↦ coeffField M.nu m ω y) (cube x b) u 0 →
      cubeFit K x (l - (L + 5) - g) u.toFun ≤ matrixOperatorNorm (1 + activeMatrix M L x l ω) *
        Real.exp (C₇ * blockRate M m L g C₅ x l ω) * cubeFit K x (l + 2) u.toFun := by
  obtain ⟨g, ε, K, C₇, hg, hε, hε₁, hK, hC₇, hstep⟩ := exists_block_step d hd
  obtain ⟨C₃, hC₃, hinner⟩ := exists_blockInner_le d
  let D := driftFactor d
  have hD : 1 ≤ D := one_le_driftFactor d
  have hD₀ := zero_le_one.trans hD
  let E := 1 + D * (3 * c)
  have hE : 1 ≤ E := le_add_of_nonneg_right (by positivity)
  refine ⟨g, ε, K, C₇ * E, hg, hε, hε₁, hK, one_le_mul_of_one_le_of_one_le hC₇ hE, fun L ↦ ?_⟩
  obtain ⟨C₅, hC₅, hstep⟩ := hstep (L + 5)
  have hC₅₀ := zero_le_one.trans hC₅
  let B := D * (378 * 27 ^ (L + 4) * c)
  have hB : 0 ≤ B := by positivity
  refine ⟨1 + C₅ * B, 1 + (C₅ + C₃) * B + D * (18 * c), le_add_of_nonneg_right (by positivity),
    ?_, ?_⟩
  · have h₁ : 0 ≤ (C₅ + C₃) * B := by positivity
    have h₂ : 0 ≤ D * (18 * c) := by positivity
    linarith only [h₁, h₂]
  intro M hγs hγL ω hω x l m b hlm hlb hσγ hσ₂ htop hA hel hel' hSa hSs hT hT₁ hdef u hu
  let r : ℤ := l - (L + 4)
  let R := Real.sqrt (blockPi M.gamma x ω l).toReal
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  let o := (outerColumn M.gamma ω x l).toReal
  have ho : 0 ≤ o := ENNReal.toReal_nonneg
  have hγ : 0 < M.gamma := M.shellPrefix.gamma_pos
  have ho₁ : o ≤ 6 * R := ENNReal.toReal_le_of_le_ofReal (by positivity)
    (outerColumn_le hγ (by norm_num) (hγs.trans (by norm_num)) ω x l htop)
  obtain ⟨hβ₁, hinn₁, hβo₁⟩ := smallness hC₅₀ hC₃ hB (show 0 ≤ D * c by positivity) hR
    (by linarith only [hA]) ho₁
  obtain ⟨hf₁, hf₂, hf₃, hf₄⟩ := blockFields_le hγ (by norm_num) hγs (Annealed.sigmaBar M r).2 hc.le hσγ ω x
    (L + 4) (by omega) hγL m (l := l) (by push_cast; ring) htop
  let F : Vec d → Mat d := fun y ↦ ∑ k ∈ Finset.Ioc r m, ω k y
  have hfield (y : Vec d) : coeffField M.nu r ω y + F y = coeffField M.nu m ω y := by
    change _ + ∑ k ∈ Finset.Ioc r m, ω k y = _
    rw [← LocalStability.coeffField_sub_coeffField hω (by omega : r ≤ m), add_sub_cancel]
  let H (q : ℤ) := volumeAverageMat (cube x q)
    (fun z ↦ coeffField M.nu m ω z - coeffField M.nu q ω z)
  have he (q : ℤ) : homogErrorS (1 / 64) 1 x q (fun y ↦ coeffField M.nu r ω y + F y - H q)
      (sigmaBar M q) = fullFieldError M m x ω q := by
    simp only [hfield]
    rfl
  have heS : ∑ q ∈ Finset.Icc (l - (L + 5) - g) (l - (L + 5)),
      homogErrorS (1 / 64) 1 x q (fun y ↦ coeffField M.nu r ω y + F y - H q) (sigmaBar M q) =
      ∑ q ∈ Finset.Icc (l - (L + 5) - g) (l - (L + 5)), fullFieldError M m x ω q :=
    Finset.sum_congr rfl fun q _ ↦ he q
  have hell (q p : ℤ) : IsUniformlyElliptic (cube x p) fun y ↦ coeffField M.nu q ω y :=
    coeffField_isUniformlyElliptic M.nu_pos q ω (cube_isDomain x p).2.1
  have hsymm (q : ℤ) (y : Vec d) := FirstOrder.osa_symmPart_coeffField M.nu q ω y
  have hβ₁' : C₅ * (B * R) = C₅ * (D * (378 * 27 ^ (L + 4) * c * R)) := by dsimp only [B]; ring
  have hβ₁'' : C₃ * (B * R) = C₃ * (D * (378 * 27 ^ (L + 4) * c * R)) := by dsimp only [B]; ring
  have hβo₁' : 3 * (D * c) * o = D * (3 * c * o) := by ring
  have h := hstep x (l - (L + 5) - g) (l - (L + 5)) l b (by ring) (by push_cast; ring) hlb
    (fun y ↦ coeffField M.nu r ω y) F
    (fun y ↦ ∑ k ∈ Finset.Ioc r (r + (L : ℤ)), ω k y) (fun y ↦ ∑ k ∈ Finset.Ioc (r + (L : ℤ)) l, ω k y)
    (fun y ↦ ∑ k ∈ Finset.Ioc l m, ω k y) (sum_entry_contDiff _ ω) (sum_entry_contDiff _ ω)
    (sum_entry_contDiff _ ω) (sum_entry_contDiff _ ω) (sum_isSkew _ ω)
    (fun y ↦ sum_split (fun k ↦ ω k y) (by omega) (by omega) (by omega)) (hell r l)
    (by simpa only [hfield] using hell m b) M.nu M.nu_pos
    (Filter.Eventually.of_forall (hsymm r))
    (Filter.Eventually.of_forall fun y ↦ by simpa only [hfield] using hsymm m y)
    (sigmaBar M r) (sigmaBar M) H (Annealed.sigmaBar M r).2 (fun q ↦ (Annealed.sigmaBar M q).2)
    hσ₂ (fun q ↦ centring_isSkew M.nu m q ω x) ((he l).trans_le hel) ((he (l + 2)).trans_le hel')
    hSa (heS.trans_le hSs) (D * (378 * 27 ^ (L + 4) * c * R)) (D * (3 * c * o)) (by positivity)
    (by positivity) (hβ₁' ▸ hβ₁) (hβo₁' ▸ hβo₁) hf₁ hf₂ hf₃ (activeResponse M L x l ω)
    (bufferResponse M L x l ω) (isWeakSolution_shellResponse _ x l _ ω)
    (isWeakSolution_shellResponse _ x l _ ω) (activeMatrix M L x l ω) hT hT₁ hdef
    ((hinner M L x l ω _ (by positivity) hf₄).trans (hβ₁'' ▸ hinn₁)) u
    (by simpa only [hfield] using hu)
  simp only [heS] at h
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    (matrixOperatorNorm_nonneg _)) (cubeFit_nonneg (zero_le_one.trans hK) _ _ _))
  rw [mul_assoc C₇]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC₇)
  have hh : C₅ * (blockFieldError M L x l ω l * (D * (378 * 27 ^ (L + 4) * c * R))) =
      C₅ * B * (blockFieldError M L x l ω l * R) := by dsimp only [B]; ring
  exact rate_compare (blockDefect_nonneg M L x l ω) (blockInner_nonneg M L x l ω) ho
    (Finset.sum_nonneg fun q _ ↦ blockFieldError_nonneg M L x l ω q)
    (Finset.sum_nonneg fun q _ ↦ fullFieldError_nonneg M m x ω q)
    (mul_nonneg (blockFieldError_nonneg M L x l ω l) hR)
    (show 0 ≤ D * (3 * c) by positivity) (mul_nonneg hC₅₀ hB) (mul_assoc _ _ _).symm hh

end QuenchedIntermittency.OrderBlock
