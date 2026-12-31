module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.brownianSL
public import IntermittentField.Frozen.Defs.cellOf
public import MatrixChaos.Frozen.Defs.IsEdgeFamily
public import MatrixChaos.Frozen.Defs.IsTreeData
public import MatrixChaos.Frozen.Defs.RootedMetricTree_branchHeight
public import MatrixChaos.Frozen.Defs.RootedMetricTree_edgeProduct
public import MatrixChaos.Frozen.Defs.RootedMetricTree_height
import IntermittentField.Frozen.tendsto_cells_translated
public import IntermittentField.Corollaries.Separations.Integrand
public import IntermittentField.Corollaries.Separations.Mass
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Split.Basic

/-! # Corollary 3.11 for one fixed value of the Gaussian vectors (from Theorem 3.6(a))

Conditioning (`crsepn_identity`): for fixed `G`, the integral over the uniform point `x₁` and the shells of
`1_𝒢 ψ(𝔹_{Q_i})` is `|A_r| / |□_{m-2}|` times the integral over the uniform point of `A_r`.

For `G` fixed, the points `x₁ + r_j` with `x₁` uniform in `A_r` are the points of Theorem 3.6(a) with `μ` the
uniform law on `A_r` (density at most `2/|□_{m-2}|` once `|A_r| ≥ |□_{m-2}|/2`) and the offsets `r_j`. The
conclusion of `tendsto_cells_translated` for the shifted sequence `N ↦ N + N₀` gives the limit
(`06-genealogy.tex:148`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d r : ℕ}

/-- The set `A_r = {x ∈ □_{m-2} | x + r_j ∈ □_{m-2} ∀ j}`. -/
@[expose] def crsepnA (m : ℤ) (s : Fin (r - 1) → ℤ) (G : Fin (r - 1) → Vec d) : Set (Vec d) :=
  {x | ∀ j : Fin r, x + crsepnOff s G j ∈ cube (0 : Vec d) (m - 2)}

theorem measurableSet_crsepnA (m : ℤ) (s : Fin (r - 1) → ℤ) (G : Fin (r - 1) → Vec d) :
    MeasurableSet (crsepnA m s G) := by
  have : ∀ j : Fin r, Measurable fun x : Vec d ↦ x + crsepnOff s G j := fun j ↦ measurable_id.add_const _
  unfold crsepnA
  simp_rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j ↦ this j (gnsplit_measurableSet_cube _ _)

/-- **Conditioning on the Gaussian vectors.** With `μ` the uniform probability measure on `A_r`,
`∫ ∫ 1_𝒢 ψ(𝔹_{Q_i}) = (|A_r|/|□_{m-2}|) ∫ ψ(𝔹_{Q_i}) dμ dP`. -/
private theorem crsepn_identity [NeZero d] (M : ABKModel d) {Φ : Fin r → ℝ → ℝ} {CΦ : ℝ}
    (hΦb : ∀ i x, |Φ i x| ≤ CΦ) (hΦc : ∀ i, Continuous (Φ i)) (ξ : Vec d) {m n : ℤ}
    (hn : n ≤ m - 2) (s : Fin (r - 1) → ℤ) (G : Fin (r - 1) → Vec d)
    (h0 : crsepnUnif d (m - 2) (crsepnA m s G) ≠ 0) (htop : crsepnUnif d (m - 2) (crsepnA m s G) ≠ ⊤) :
    ∫ x₁, ∫ ω, crsepnF M Φ ξ m n s ω x₁ G ∂M.P.toMeasure ∂crsepnUnif d (m - 2) =
      (crsepnUnif d (m - 2) (crsepnA m s G)).toReal *
        ∫ p, crsepnPsi Φ ξ (fun i ↦ cubeMatrix M.nu_pos m 0
          (cube (latticePt n (cellOf n (p.1 + crsepnOff s G i))) n) p.2)
          ∂(((crsepnUnif d (m - 2) (crsepnA m s G))⁻¹ •
            (crsepnUnif d (m - 2)).restrict (crsepnA m s G)).prod M.P.toMeasure) := by
  set U := crsepnUnif d (m - 2) with hUdef
  set A := crsepnA m s G with hAdef
  set a := U A with hadef
  set μ : Measure (Vec d) := a⁻¹ • U.restrict A with hμdef
  set P := M.P.toMeasure with hPdef
  have hAm : MeasurableSet A := measurableSet_crsepnA m s G
  have hμ : IsProbabilityMeasure μ :=
    ⟨by simpa [hμdef, Measure.restrict_apply_univ] using ENNReal.inv_mul_cancel h0 htop⟩
  have hU : U.restrict A = a • μ := by
    rw [hμdef, smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]
  have hFmeas : Measurable fun q : Vec d × (ℤ → ShellField d) ↦ crsepnF M Φ ξ m n s q.2 q.1 G :=
    (measurable_crsepnF hΦb hΦc ξ m n s).comp (measurable_snd.prodMk (measurable_fst.prodMk
      measurable_const))
  have hFint : Integrable (fun q : Vec d × (ℤ → ShellField d) ↦ crsepnF M Φ ξ m n s q.2 q.1 G)
      (μ.prod P) :=
    Integrable.of_bound hFmeas.aestronglyMeasurable (|CΦ| ^ r) (Filter.Eventually.of_forall fun q ↦ by
      simpa using crsepnF_abs_le hΦb ξ m n s q.2 q.1 G)
  have hh : ∀ x₁, x₁ ∉ A → ∫ ω, crsepnF M Φ ξ m n s ω x₁ G ∂P = 0 := fun x hx ↦ by
    have : ∀ ω, crsepnF M Φ ξ m n s ω x G = 0 := fun ω ↦ by
      have hx' : ¬ ∀ j : Fin r, x + crsepnOff s G j ∈ cube (0 : Vec d) (m - 2) := hx
      simp [crsepnF, hx']
    simp [this]
  have hI : ∫ x₁, ∫ ω, crsepnF M Φ ξ m n s ω x₁ G ∂P ∂U =
      ∫ x₁, ∫ ω, crsepnF M Φ ξ m n s ω x₁ G ∂P ∂(U.restrict A) := by
    rw [← integral_indicator hAm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx, hh x hx]
  rw [hI, hU, integral_smul_measure, smul_eq_mul]
  congr 1
  rw [← integral_prod _ hFint]
  have hA1 : ∀ᵐ x ∂μ, x ∈ A :=
    Measure.ae_smul_measure (ae_restrict_mem hAm) _
  have hA2 := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := P)).ae hA1
  have hA3 := (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := P)).ae (crsepnC_ae M hn)
  refine integral_congr_ae ?_
  filter_upwards [hA2, hA3] with p hp1 hp2
  have hp1' : ∀ j : Fin r, p.1 + crsepnOff s G j ∈ cube (0 : Vec d) (m - 2) := hp1
  simp only [crsepnF, hp1', implies_true, ite_true]
  congr 1
  funext i
  exact hp2 _ (hp1' i)

theorem crsepn_fixedG (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (r : ℕ) (hr : 2 ≤ r) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (s : ℕ → Fin (r - 1) → ℤ)
    (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R)
    (lamb : ℝ) (lam₂ : Fin r → Fin r → ℝ) (hlam : ∀ i, lam₂ i i = lamb)
    (G : Fin (r - 1) → Vec d)
    (hpair : ∀ i j, Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N)
      (pairScale (m N) (crsepnOff (s N) G i) (crsepnOff (s N) G j) (n N) (n N))) atTop
      (𝓝 (lam₂ i j)))
    (hmass : Tendsto (fun N ↦ (crsepnUnif d (m N - 2) (crsepnA (m N) (s N) G)).toReal) atTop (𝓝 1))
    (ξ : Vec d) (Φ : Fin r → ℝ → ℝ) (CΦ : ℝ) (hΦb : ∀ i x, |Φ i x| ≤ CΦ)
    (hΦc : ∀ i, Continuous (Φ i)) :
    haveI : NeZero d := ⟨by omega⟩
    MatrixChaos.IsTreeData (fun _ ↦ lamb) lam₂ ∧
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (T : MatrixChaos.RootedMetricTree r), T.height = (fun _ ↦ lamb) → T.branchHeight = lam₂ →
    ∀ (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Ξ : Sym2 T.V → Ω₁ → Mat d),
      MatrixChaos.IsEdgeFamily T P₁ Ξ P₀ (MatrixChaos.brownianSL hG₀) →
      Tendsto (fun N ↦ ∫ x₁, ∫ ω, crsepnF (M N) Φ ξ (m N) (n N) (s N) ω x₁ G ∂(M N).P.toMeasure
          ∂crsepnUnif d (m N - 2)) atTop
        (𝓝 (∫ ω, crsepnPsi Φ ξ (fun i ↦ T.edgeProduct (fun E ↦ Ξ E ω) (T.mark i)) ∂P₁)) := by
  have : NeZero d := ⟨by omega⟩
  have hk : 1 ≤ r := by omega
  obtain ⟨N₀, hN₀⟩ : ∃ N₀, ∀ N ≥ N₀,
      ENNReal.ofReal (1 / 2) ≤ crsepnUnif d (m N - 2) (crsepnA (m N) (s N) G) := by
    obtain ⟨N₀, h⟩ := eventually_atTop.1 (hmass.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    refine ⟨N₀, fun N hN ↦ ?_⟩
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).2 (h N hN).le
  set A : ℕ → Set (Vec d) := fun N ↦ crsepnA (m (N + N₀)) (s (N + N₀)) G with hA
  set U : ℕ → Measure (Vec d) := fun N ↦ crsepnUnif d (m (N + N₀) - 2) with hU
  set a : ℕ → ℝ≥0∞ := fun N ↦ U N (A N) with ha
  have ha1 : ∀ N, ENNReal.ofReal (1 / 2) ≤ a N := fun N ↦ hN₀ _ (Nat.le_add_left _ _)
  have ha0 : ∀ N, a N ≠ 0 := fun N ↦ (lt_of_lt_of_le (by simp) (ha1 N)).ne'
  have haT : ∀ N, a N ≠ ⊤ := fun N ↦ measure_ne_top _ _
  set μ : ℕ → Measure (Vec d) := fun N ↦ (a N)⁻¹ • (U N).restrict (A N) with hμdef
  have hμ : ∀ N, IsProbabilityMeasure (μ N) := fun N ↦
    ⟨by simpa [hμdef, Measure.restrict_apply_univ] using ENNReal.inv_mul_cancel (ha0 N) (haT N)⟩
  have hdens : ∀ N, μ N ≤ ENNReal.ofReal (2 * (3 : ℝ) ^ (-((d : ℤ) * (m (N + N₀) - 2)))) •
      volume.restrict (cube (0 : Vec d) (m (N + N₀) - 2)) := fun N ↦ by
    refine Measure.le_iff'.2 fun S ↦ ?_
    have h1 : (a N)⁻¹ ≤ ENNReal.ofReal 2 := by
      refine (ENNReal.inv_le_inv.2 (ha1 N)).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    calc μ N S = (a N)⁻¹ * (U N).restrict (A N) S := by simp [hμdef]
      _ ≤ ENNReal.ofReal 2 * U N S := mul_le_mul' h1 (Measure.restrict_le_self S)
      _ = _ := by
        simp only [hU, crsepnUnif, Measure.smul_apply, smul_eq_mul]
        rw [ENNReal.ofReal_mul (by norm_num), mul_assoc]
  have hr0 : ∀ N, (fun i : Fin r ↦ crsepnOff (s (N + N₀)) G i) ⟨0, hk⟩ = 0 := fun N ↦ by
    simp [crsepnOff]
  have hrr : ∀ N i, ∀ᵐ u ∂μ N, u + crsepnOff (s (N + N₀)) G i ∈ cube (0 : Vec d) (m (N + N₀) - 2) :=
    fun N i ↦ by
    have : ∀ᵐ x ∂μ N, x ∈ A N := Measure.ae_smul_measure (ae_restrict_mem
      (measurableSet_crsepnA _ _ G)) _
    filter_upwards [this] with x hx using hx i
  obtain ⟨hTree, hLim⟩ := IntermittentField.tendsto_cells_translated d hd cstar hcstar r hk 2 R (fun N ↦ γ (N +
      N₀)) (fun N ↦ hγ _)
    (hγ0.comp (tendsto_add_atTop_nat N₀)) (fun N ↦ M (N + N₀)) (fun N ↦ hM _) (fun N ↦ hRot _)
    (fun N ↦ m (N + N₀)) (fun N _ ↦ n (N + N₀)) (fun N _ ↦ hn _) (fun N _ ↦ hϱ _) μ hμ hdens
    (fun N i ↦ crsepnOff (s (N + N₀)) G i) hr0 hrr lam₂
    (fun i j ↦ (hpair i j).comp (tendsto_add_atTop_nat N₀))
  refine ⟨by rwa [show (fun i ↦ lam₂ i i) = fun _ ↦ lamb from funext hlam] at hTree, ?_⟩
  intro Ω₀ _ P₀ _ G₀ hG₀ T h1 h2 Ω₁ _ P₁ _ Ξ hΞ
  obtain ⟨-, hbc, -, -⟩ := hLim Ω₀ P₀ G₀ hG₀ T
    (by rw [h1]; exact funext fun i ↦ (hlam i).symm) h2 Ω₁ P₁ Ξ hΞ
  let g : (Fin r → Mat d × Mat d) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun B ↦ crsepnPsi Φ ξ (fun i ↦ (B i).1))
    ((continuous_crsepnPsi hΦb hΦc ξ).comp (continuous_pi fun i ↦ continuous_fst.comp
      (continuous_apply i))) (|CΦ| ^ r) fun B ↦ by
    simpa using crsepnPsi_abs_le hΦb ξ _
  have hl := hbc g
  rw [← tendsto_add_atTop_iff_nat N₀]
  have hm := (hmass.comp (tendsto_add_atTop_nat N₀)).mul hl
  rw [one_mul] at hm
  refine hm.congr fun N ↦ ?_
  exact (crsepn_identity (M (N + N₀)) hΦb hΦc ξ (hn _) (s _) G (ha0 N) (haT N)).symm

end

end IntermittentField
