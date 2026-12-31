module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cellMatrix
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import MatrixChaos.Frozen.Defs.frobNorm
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Corollaries.Moments.Tree
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import MatrixChaos.Frozen.exists_isSlBrownian
import QuenchedIntermittency.Window.Lower.Net.Slopes
import ScalarMultifractal.BrownianTree.HeightLaw
import ScalarMultifractal.BrownianTree.SmallBall
import ScalarMultifractal.BrownianTree.Transport

/-! # Cells of height one (Lemma 11.3)

Source: `sections/11-increments.tex:59-75`. The cells of depth `⌊1/(γ log 3)⌋` follow the law of the Brownian
motion at time one, for which `|F₁|_F ≤ C₂/2` and `|f · F₁ζ| ≥ 4δ₀` have probability at least `0.98`. The vectors
`f` are replaced by those of a finite net, so that one threshold `γ_cone` serves all of them. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal NNReal Matrix

namespace ScalarMultifractal.BrownianTree

variable {d : ℕ}

private theorem dotProduct_self_eq_one {f : Vec d} (hf : Book.Ch02.vecNorm f = 1) :
    f ⬝ᵥ f = 1 := by
  rwa [Corollaries.Moments.vecNorm_eq, euclidNorm, Real.sqrt_eq_one] at hf

/-- If `g ≤ 1` vanishes off the cells with the property `p`, its average bounds their fraction. -/
private theorem mul_card_le_of_cellAvg {s : Set (Fin d → ℤ)} (hs : s.Finite) {g : s → ℝ}
    (h1 : ∀ y, g y ≤ 1) {p : s → Prop} (hp : ∀ y, g y ≠ 0 → p y) {c : ℝ} (h : c ≤ cellAvg s g) :
    c * Nat.card s ≤ Nat.card {y : s | p y} := by
  classical
  have : Fintype s := hs.fintype
  rcases (Nat.cast_nonneg (α := ℝ) (Nat.card s)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact Nat.cast_nonneg _
  · rw [cellAvg, le_div_iff₀ h0, finsum_eq_sum_of_fintype] at h
    refine h.trans ?_
    rw [Set.coe_ofPred, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun y _ ↦ ?_
    split_ifs with hy
    · exact h1 y
    · exact (not_imp_comm.1 (hp y) hy).le

/-- The cell matrices of `□_m` over the cells of `□_{m-2}`, as cube matrices. -/
private theorem cellMatrix_eq_cubeMatrix [NeZero d] {ν : ℝ} (hν : 0 < ν) {m n : ℤ}
    (hl : n + 2 ≤ m - 2 + 2) {y : Fin d → ℤ} (hy : y - 0 ∈ cellIndex d n (m - 2 + 2 - 2))
    (ω : ℤ → ShellField d) :
    cellMatrix hν hl hy ω = cubeMatrix hν m 0 (cube (latticePt n y) n) ω := by
  have h0 : latticePt n (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
  rw [← cubeMatrix_eq_cellMatrix hν hl hy ω, h0, sub_add_cancel]

/-- Lemma 11.3 (cells of height one, `11-increments.tex:63–74`), `t_γ = ⌊1/(γ log 3)⌋`. `δ₀ ∈ (0, 1/8]` and `C₂ ≥ 10`
depend only on `d`; for every finite `𝔐 ⊆ 𝕊^{d−1}` there is `γ_cone > 0` (data, `𝔐`; at most `γ_q`)
such that for `γ ≤ γ_cone`, every law, unit `f`, `l ∈ ℤ` and `ν > 0` with `ϱ_{l−t_γ+2} ≤ 1/h`: with
probability at least `1 − 1/500`, for every `ζ₀ ∈ 𝔐`, at least the fraction `0.95` of the cells
`P ∈ 𝒞_{l−t_γ}(□_l)` satisfy (`t_γ ≥ 0` is derived) `|𝔹_{□_{l+2},P}|_F ≤ C₂` and `|f·𝔹_{□_{l+2},P} ζ₀| ≥ 3δ₀`. -/
theorem height_one_cells (d : ℕ) (hd : 2 ≤ d) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ δ0 C2 : ℝ, 0 < δ0 ∧ δ0 ≤ 1 / 8 ∧ 10 ≤ C2 ∧
    ∀ (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1),
    ∀ 𝔐 : Finset (Vec d), (∀ ζ ∈ 𝔐, Book.Ch02.vecNorm ζ = 1) →
    ∃ γcone : ℝ, 0 < γcone ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γcone →
      let h : ℤ := blockLength κ γ
      let tγ : ℤ := ⌊(γ * Real.log 3)⁻¹⌋
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ f : Vec d, Book.Ch02.vecNorm f = 1 → ∀ l : ℤ,
      molecularRatio M.nu γ cstar (l - tγ + 2) ≤ 1 / (h : ℝ) →
      have htγ : 0 ≤ tγ :=
        Int.floor_nonneg.mpr (inv_nonneg.mpr (mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))))
      ∃ G : Set (ℤ → ShellField d), MeasurableSet G ∧
        ENNReal.ofReal (1 - 1 / 500) ≤ M.P.toMeasure G ∧
        ∀ ω ∈ G, ∀ ζ0 ∈ 𝔐,
          (95 / 100 : ℝ) * Nat.card (cellIndex d (l - tγ) l) ≤
            Nat.card {y : cellIndex d (l - tγ) l |
              frobNorm (cellMatrix M.nu_pos (by omega : l - tγ + 2 ≤ l + 2) (z := 0)
                (z' := (y : Fin d → ℤ)) (by simp) ω) ≤ C2 ∧
              3 * δ0 ≤ |vecDot f (matVecMul (cellMatrix M.nu_pos (by omega : l - tγ + 2 ≤ l + 2)
                (z := 0) (z' := (y : Fin d → ℤ)) (by simp) ω) ζ0)|} := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨Ω₀, _, P₀, G₀, _, hG₀⟩ := MatrixChaos.exists_isSlBrownian hd
    (σS2 := 1 / 2) (σΩ2 := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨δ, C, hδ, hδ8, hC, Hlaw⟩ := exists_integral_heightTest_ge hd hG₀
  have hC0 : 0 < C := by linarith
  refine ⟨δ, C, hδ, hδ8, hC, fun cstar hcstar κ hκ 𝔐 h𝔐 ↦ ?_⟩
  obtain ⟨N, hN1, hN⟩ := qiwinlowA_exists_net d (δ := δ / (2 * C)) (by positivity)
  let η : ℝ := 1 / (500 * (𝔐.card + 1))
  have hη : 0 < η := by positivity
  have hstep (i : Vec d × Vec d) := exists_measure_cellAvg_sub_le hd hcstar hκ.1 zero_le_one hG₀
    ((continuous_heightTest δ C i.1 i.2).comp continuous_fst)
    ⟨1, 0, fun x ↦ by
      rw [Function.comp_apply, abs_of_nonneg (heightTest_mem _ _ _ _ _).1, Real.rpow_zero]
      linarith [(heightTest_mem δ C i.1 i.2 x.1).2]⟩
    (a := 2 / 100) (by norm_num) hη
  choose γ₀ hγ₀ Hγ using hstep
  obtain ⟨γc, hγc, Hc⟩ : ∃ γc : ℝ, 0 < γc ∧ ∀ i ∈ N ×ˢ 𝔐, γc ≤ γ₀ i := by
    rcases (N ×ˢ 𝔐).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun i hi ↦ by simp [he] at hi⟩
    · exact ⟨(N ×ˢ 𝔐).inf' hne γ₀, (Finset.lt_inf'_iff _).2 fun i _ ↦ hγ₀ i,
        fun i hi ↦ Finset.inf'_le _ hi⟩
  refine ⟨γc, hγc, ?_⟩
  intro γ hγ hle h tγ M hM hR f hf l hρ htγ
  obtain ⟨m, rfl⟩ : ∃ m, l = m - 2 := ⟨l + 2, by ring⟩
  have hlog : 0 < γ * Real.log 3 := mul_pos hγ (Real.log_pos (by norm_num))
  obtain ⟨f₀, hf₀N, hf₀⟩ := hN f hf
  let F (ζ : Vec d) (ω : ℤ → ShellField d) : ℝ :=
    cellAvg (cellIndex d (m - 2 - tγ) (m - 2)) fun y ↦
      heightTest δ C f₀ ζ (cubeMatrix M.nu_pos m 0 (cube (latticePt (m - 2 - tγ) y) (m - 2 - tγ)) ω)
  let B (ζ : Vec d) : Set (ℤ → ShellField d) := {ω | 2 / 100 ≤ |F ζ ω -
    ∫ ω₀, heightTest δ C f₀ ζ (brownianSL hG₀ 1 ω₀) ∂P₀|}
  have hB : ∀ ζ ∈ 𝔐, M.P.toMeasure (B ζ) ≤ ENNReal.ofReal η := fun ζ hζ ↦ by
    have hi : (f₀, ζ) ∈ N ×ˢ 𝔐 := Finset.mem_product.2 ⟨hf₀N, hζ⟩
    have hb1 := (le_div_iff₀ hlog).1 ((Int.floor_le _).trans_eq (one_div _).symm)
    have hb2 := (div_lt_iff₀ hlog).1 ((one_div _).trans_lt (Int.lt_floor_add_one _))
    have H := Hγ (f₀, ζ) γ M m (m - 2 - tγ) hγ (hle.trans (Hc _ hi)) hM hR (by omega) hρ
      (by push_cast; linarith) (by push_cast; linarith)
    rw [Real.toNNReal_one] at H
    exact H
  let U : Set (ℤ → ShellField d) := toMeasurable M.P.toMeasure (⋃ ζ ∈ 𝔐, B ζ)
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  have hUm : M.P.toMeasure U ≤ ENNReal.ofReal (1 / 500) := by
    rw [measure_toMeasurable]
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hB).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [η]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine ⟨Uᶜ, hU.compl, ?_, fun ω hω ζ hζ ↦ ?_⟩
  · rw [prob_compl_eq_one_sub hU, ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one]
    exact tsub_le_tsub_left hUm _
  · have hωB : ω ∉ B ζ := fun h' ↦ hω (subset_toMeasurable _ _ (Set.mem_biUnion hζ h'))
    have h0 : |F ζ ω - ∫ ω₀, heightTest δ C f₀ ζ (brownianSL hG₀ 1 ω₀) ∂P₀| < 2 / 100 :=
      not_le.1 hωB
    have h1 := (abs_lt.1 h0).1
    have h2 := Hlaw f₀ ζ (dotProduct_self_eq_one (hN1 f₀ hf₀N)) (dotProduct_self_eq_one (h𝔐 ζ hζ))
    refine mul_card_le_of_cellAvg (finite_cellIndex d _ _)
      (g := fun y ↦ heightTest δ C f₀ ζ
        (cubeMatrix M.nu_pos m 0 (cube (latticePt (m - 2 - tγ) y) (m - 2 - tγ)) ω))
      (fun y ↦ (heightTest_mem _ _ _ _ _).2) (fun y hy ↦ ?_) (by
        change _ ≤ F ζ ω
        linarith)
    rw [cellMatrix_eq_cubeMatrix]
    obtain ⟨h3, h4⟩ := of_heightTest_ne_zero hδ hC0 hy
    refine ⟨h3, ?_⟩
    set A := cubeMatrix M.nu_pos m 0 (cube (latticePt (m - 2 - tγ) y) (m - 2 - tγ)) ω
    have h5 := abs_dotProduct_mulVec_le (f - f₀) A (dotProduct_self_eq_one (h𝔐 ζ hζ))
    have h6 : euclidNorm (f - f₀) * frobNorm A ≤ δ / 2 := by
      rw [← Corollaries.Moments.vecNorm_eq]
      refine (mul_le_mul hf₀ h3 (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
      field_simp
    rw [sub_dotProduct] at h5
    change 3 * δ ≤ |f ⬝ᵥ (A *ᵥ ζ)|
    have h7 := abs_sub_abs_le_abs_sub (f₀ ⬝ᵥ (A *ᵥ ζ)) (f ⬝ᵥ (A *ᵥ ζ))
    rw [abs_sub_comm] at h7
    linarith

end ScalarMultifractal.BrownianTree
