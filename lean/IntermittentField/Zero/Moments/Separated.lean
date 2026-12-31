module

public import IntermittentField.Zero.Cells.Seq
import IntermittentField.Frozen.tendsto_cells_separated
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.latticePt
public import MatrixChaos.Frozen.Defs.brownianSL
import IntermittentField.Zero.Moments.Slice
import IntermittentField.Zero.Moments.Uniform
import IntermittentField.Zero.Moments.Nest
import IntermittentField.Zero.Transfer.CellAvg
import IntermittentField.Frozen.exists_isEnergyMeasure
import IntermittentField.Frozen.isEnergyMeasure_properties
import IntermittentField.Corollaries.Separated.Weights
import IntermittentField.Genealogy.Hierarchical.Mom
import IntermittentField.Genealogy.Translated.Cell
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # Separated pairs of cells at `ν = 0` from `ν > 0` (09:4–6)

`zmom_separated` shows from `tendsto_cells_separated` (Corollary 3.7(c)) that the pairs `(𝔹_Q, 𝔹_{Q'})` of inviscid cell matrices, averaged over
`p ∈ 𝒞_{n₁}(□_{m-2})` and `(Q,Q') ∈ Pairs N p`, have the same limits (for continuous functions of
polynomial growth) as the viscous ones.  The averaging is the probability measure
`Corollaries.Separated.sepBeta` on triples, and the transfer is `zlim_tendsto_of_moment_close`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField.Corollaries.Separated
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

private instance zmomBorel (d : ℕ) : BorelSpace (Mat d × Mat d) :=
  inferInstanceAs (BorelSpace ((Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ)))

theorem zmom_separated (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (α : ℝ) (hα : 0 < α ∧ α < 1 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n₁ n₂ : ℕ → ℤ)
    (hn : ∀ N, n₂ N < n₁ N ∧ n₁ N ≤ m N - 2) (lam₁ lam₂ : ℝ) (hlam : 0 ≤ lam₁ ∧ lam₁ < lam₂)
    (hlim₁ : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n₁ N)) atTop (𝓝 lam₁))
    (hlim₂ : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n₂ N)) atTop (𝓝 lam₂)) :
    haveI : NeZero d := ⟨by omega⟩
    let Pairs : ℕ → (Fin d → ℤ) → Set ((Fin d → ℤ) × (Fin d → ℤ)) := fun N p ↦
      {c | c.1 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cellIndex d (n₂ N) (n₁ N) ∧
        c.2 - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cellIndex d (n₂ N) (n₁ N) ∧
        α * (3 : ℝ) ^ n₁ N ≤ ‖latticePt (n₂ N) c.1 - latticePt (n₂ N) c.2‖}
    let X₀ : ℕ → (Fin d → ℤ) × (Fin d → ℤ) → (ℤ → ShellField d) → Mat d × Mat d := fun N c ω ↦
      (inviscidCellMatrix (m N) (latticePt (n₂ N) c.1) (n₂ N) ω,
        inviscidCellMatrix (m N) (latticePt (n₂ N) c.2) (n₂ N) ω)
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
      (Ω₁ : Type) [MeasurableSpace Ω₁] (P₁ : Measure Ω₁) [IsProbabilityMeasure P₁]
      (Xl : Fin 3 → Ω₁ → Mat d), iIndepFun Xl P₁ →
      IdentDistrib (Xl 0) (MatrixChaos.brownianSL hG₀ lam₁.toNNReal) P₁ P₀ →
      IdentDistrib (Xl 1) (MatrixChaos.brownianSL hG₀ (lam₂ - lam₁).toNNReal) P₁ P₀ →
      IdentDistrib (Xl 2) (MatrixChaos.brownianSL hG₀ (lam₂ - lam₁).toNNReal) P₁ P₀ →
      ∀ g : Mat d × Mat d → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
        (∀ᶠ N in atTop, ∀ p ∈ cellIndex d (n₁ N) (m N - 2), ∀ c ∈ Pairs N p,
          Integrable (fun ω ↦ g (X₀ N c ω)) (M N).P.toMeasure) ∧
        Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n₁ N) (m N - 2)) (fun p ↦
          (∑ᶠ c : Pairs N p, g (X₀ N c ω)) / Nat.card (Pairs N p)) ∂(M N).P.toMeasure) atTop
          (𝓝 (∫ ω, g (Xl 1 ω * Xl 0 ω, Xl 2 ω * Xl 0 ω) ∂P₁)) := by
  have hNZ : NeZero d := ⟨by omega⟩
  intro Pairs X₀ Ω₀ _ P₀ _ G₀ hG₀ Ω₁ _ P₁ _ Xl hind h0 h1 h2
  obtain ⟨γA, hγA, HX⟩ := IntermittentField.exists_isEnergyMeasure d hd cstar hcstar
  classical
  have hex : ∀ N, ∃ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
      γ N ≤ γA → IsEnergyMeasure (M N) (m N) μ := fun N ↦ by
    by_cases h : γ N ≤ γA
    · obtain ⟨μ, hμ⟩ := (HX (γ N) (hγ N) h (M N) (hM N) (hRot N)).1 (m N)
      exact ⟨μ, fun _ ↦ hμ⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose Mγ hMγ using hex
  have hMγ' : ∀ᶠ N in atTop, IsEnergyMeasure (M N) (m N) (Mγ N) := by
    filter_upwards [hγ0.eventually (Iic_mem_nhds hγA)] with N hN using hMγ N hN
  have hn2 : ∀ N, n₂ N ≤ m N - 2 := fun N ↦ (hn N).1.le.trans (hn N).2
  have hsub : ∀ N y, y ∈ cellIndex d (n₂ N) (m N - 2) → cube (latticePt (n₂ N) y) (n₂ N) ⊆ cube 0 (m N) :=
    fun N y hy ↦ (gncells_cube_sub (hn2 N) hy).trans (gnsplit_cube_mono (by omega))
  let C : ℕ → Finset (ℤ × (Fin d → ℤ)) := fun N ↦
    (finite_cellIndex d (n₂ N) (m N - 2)).toFinset.image fun y ↦ (n₂ N, y)
  have hmemC : ∀ N y, y ∈ cellIndex d (n₂ N) (m N - 2) → (n₂ N, y) ∈ C N := fun N y hy ↦
    Finset.mem_image.2 ⟨y, by simpa using hy, rfl⟩
  obtain ⟨ν, hν⟩ := zcells_sequence d hd cstar hcstar γ M m n₂ Mγ C hγ hγ0 hM hRot hMγ'
    fun N s hs ↦ by
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hs
      exact hsub N y (by simpa using hy)
  let Mν : ℕ → ABKModel d := fun N ↦ { M N with nu := (ν N).1, nu_pos := (ν N).2 }
  obtain ⟨R, hR⟩ := zcells_exists_bound (g := fun N ↦ molecularRatio (ν N).1 (γ N) cstar (n₂ N + 2))
    ((hν.and (eventually_ge_atTop 1)).mono fun N ⟨h, h1⟩ ↦ h.1.trans (by
      rw [div_le_one (by exact_mod_cast h1)]; exact_mod_cast h1))
  have hlim₁' : Tendsto (fun N ↦ height (Mν N).nu (γ N) cstar (m N) (n₁ N)) atTop (𝓝 lam₁) :=
    zcells_tendsto_of_close hlim₁ (hν.mono fun N hN ↦ hN.2.1 _ (hn N).1.le (hn N).2)
  have hlim₂' : Tendsto (fun N ↦ height (Mν N).nu (γ N) cstar (m N) (n₂ N)) atTop (𝓝 lam₂) :=
    zcells_tendsto_of_close hlim₂ (hν.mono fun N hN ↦ hN.2.1 _ le_rfl (hn2 N))
  have H := IntermittentField.tendsto_cells_separated d hd cstar hcstar R α hα γ hγ hγ0 Mν
    (fun N ↦ (zcomp_isShellModel (M N) (ν N).2 _ _).2 (hM N))
    (fun N ↦ (zcomp_isRotationInvariant (M N) (ν N).2).2 (hRot N)) m n₁ n₂ hn (fun N ↦ hR N)
    lam₁ lam₂ hlam hlim₁' hlim₂'
  dsimp only at H
  obtain ⟨hmeas, -, hpoly⟩ := H Ω₀ P₀ G₀ hG₀ Ω₁ P₁ Xl hind h0 h1 h2
  -- the averaging measures
  let I : ℕ → Set (Fin d → ℤ) := fun N ↦ cellIndex d (n₁ N) (m N - 2)
  have hI : ∀ N, (I N).Finite := fun N ↦ finite_cellIndex d _ _
  let β : ℕ → Measure (Fin 3 → Fin d → ℤ) := fun N ↦ sepBeta d (hn N).1.le (hn N).2 α
  have hβp : ∀ N, IsProbabilityMeasure (β N) := fun N ↦ sepBeta_isProb (hn N).1 (hn N).2 hα.2
  let μ : ∀ N, Measure ((Fin 3 → Fin d → ℤ) × (ℤ → ShellField d)) := fun N ↦
    (β N).prod (M N).P.toMeasure
  have hμ : ∀ N, IsProbabilityMeasure (μ N) := fun N ↦ by
    have := hβp N; infer_instance
  have hat : ∀ N q, β N {q} ≠ 0 → q 0 ∈ I N ∧ (q 1, q 2) ∈ Pairs N (q 0) := fun N q h ↦ by
    by_contra hc
    refine h ?_
    show sepBeta d (hn N).1.le (hn N).2 α {q} = 0
    rw [sepBeta_singleton (hn N).1 (hn N).2]
    exact ite_eq_right_iff.2 fun h ↦ absurd h hc
  have hat' : ∀ N, ∀ p ∈ I N, ∀ c ∈ Pairs N p, β N {sepQ p c} ≠ 0 := fun N p hp c hc ↦ by
    show sepBeta d (hn N).1.le (hn N).2 α {sepQ p c} ≠ 0
    rw [sepBeta_singleton (hn N).1 (hn N).2]
    have hx : sepQ p c 0 ∈ cellIndex d (n₁ N) (m N - 2) ∧
        (sepQ p c 1, sepQ p c 2) ∈ sepPairs d (n₁ N) (n₂ N) α (sepQ p c 0) := ⟨hp, hc⟩
    simp only [hx, and_self, ↓reduceIte]
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
      (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
  have hfin : ∀ N, {q : Fin 3 → Fin d → ℤ | β N {q} ≠ 0}.Finite := fun N ↦ by
    refine ((hI N).biUnion fun p _ ↦ (sepPairs_finite (hn N).1.le α p).image (sepQ p)).subset ?_
    intro q hq
    obtain ⟨h1, h2⟩ := hat N q hq
    refine Set.mem_biUnion h1 ⟨(q 1, q 2), h2, ?_⟩
    funext i; fin_cases i <;> rfl
  have hae : ∀ N, ∀ᵐ q ∂β N, q 0 ∈ I N ∧ (q 1, q 2) ∈ Pairs N (q 0) := fun N ↦
    zmom_ae_atom (hat N)
  -- the viscous and inviscid pair matrices
  let Z : ∀ N, (Fin 3 → Fin d → ℤ) × (ℤ → ShellField d) → Mat d × Mat d := fun N z ↦
    (cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n₂ N) (z.1 1)) (n₂ N)) z.2,
      cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n₂ N) (z.1 2)) (n₂ N)) z.2)
  let Z₀ : ∀ N, (Fin 3 → Fin d → ℤ) × (ℤ → ShellField d) → Mat d × Mat d := fun N z ↦
    (inviscidCellMatrix (m N) (latticePt (n₂ N) (z.1 1)) (n₂ N) z.2,
      inviscidCellMatrix (m N) (latticePt (n₂ N) (z.1 2)) (n₂ N) z.2)
  have hcell : ∀ N p, p ∈ I N → ∀ c ∈ Pairs N p, c.1 ∈ cellIndex d (n₂ N) (m N - 2) ∧
      c.2 ∈ cellIndex d (n₂ N) (m N - 2) := fun N p hp c hc ↦ by
    have key : ∀ x, x - (3 : ℤ) ^ (n₁ N - n₂ N).toNat • p ∈ cellIndex d (n₂ N) (n₁ N) →
        x ∈ cellIndex d (n₂ N) (m N - 2) := fun x hx ↦ by
      simpa using zmom_cell_mem (hn N).1.le (hn N).2 hp hx
    exact ⟨key _ hc.1, key _ hc.2.1⟩
  have hmeas' : ∀ N, ∀ p ∈ I N, ∀ c ∈ Pairs N p, AEMeasurable (fun ω ↦ Z N (sepQ p c, ω))
      (M N).P.toMeasure := fun N p hp c hc ↦ by
    have h : AEMeasurable (fun ω ↦ ((cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n₂ N) c.1) (n₂ N)) ω,
        energyTensor (Mν N) (m N) (cube (latticePt (n₂ N) c.1) (n₂ N)) ω),
        (cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n₂ N) c.2) (n₂ N)) ω,
          energyTensor (Mν N) (m N) (cube (latticePt (n₂ N) c.2) (n₂ N)) ω)))
        (M N).P.toMeasure := hmeas N p hp c hc
    exact ((measurable_fst.comp measurable_fst).prodMk
      (measurable_fst.comp measurable_snd)).comp_aemeasurable h
  have hZ : ∀ N, AEMeasurable (Z N) (μ N) := fun N ↦ by
    have := hβp N
    exact gnhier_aemeasurable_countable (β N) (M N).P.toMeasure (fun q ω ↦ Z N (q, ω)) fun q hq ↦ by
      have h := hat N q hq
      have e : sepQ (q 0) (q 1, q 2) = q := by funext i; fin_cases i <;> rfl
      simpa only [e] using hmeas' N _ h.1 _ h.2
  obtain ⟨γ₃, hγ₃, H₃⟩ := zcells_aemeasurable_inviscidCellMatrix d hd cstar hcstar
  have hZ₀ : ∀ᶠ N in atTop, AEMeasurable (Z₀ N) (μ N) := by
    filter_upwards [hγ0.eventually (Iic_mem_nhds hγ₃)] with N hN
    have := hβp N
    refine gnhier_aemeasurable_countable (β N) (M N).P.toMeasure (fun q ω ↦ Z₀ N (q, ω)) fun q hq ↦ ?_
    obtain ⟨h1, h2⟩ := hat N q hq
    have hc := hcell N _ h1 _ h2
    exact ((H₃ (γ N) (hγ N) hN (M N) (hM N) (hRot N) (m N) (n₂ N) _ (hsub N _ hc.1)).prodMk
      (H₃ (γ N) (hγ N) hN (M N) (hM N) (hRot N) (m N) (n₂ N) _ (hsub N _ hc.2)))
  -- the averages as integrals over `μ N`
  have hconv : ∀ (N : ℕ) (F : (Fin d → ℤ) × (Fin d → ℤ) → (ℤ → ShellField d) → ℝ),
      Integrable (fun z ↦ F (z.1 1, z.1 2) z.2) (μ N) →
      ∫ ω, cellAvg (I N) (fun p ↦ (∑ᶠ c : Pairs N p, F c ω) / Nat.card (Pairs N p))
        ∂(M N).P.toMeasure = ∫ z, F (z.1 1, z.1 2) z.2 ∂μ N := fun N F hF ↦ by
    rw [integral_prod_symm _ hF]
    exact integral_congr_ae (ae_of_all _ fun ω ↦
      (sepBeta_integral (hn N).1 (hn N).2 hα.2 (fun c ↦ F c ω)).symm)
  have hfib : ∀ q : Fin 3 → Fin d → ℤ, sepQ (q 0) (q 1, q 2) = q := fun q ↦ by
    funext i; fin_cases i <;> rfl
  -- closeness
  let δ : ∀ N, (ℤ → ShellField d) → ℝ := fun N ↦ zcomp_delta (M N) (m N) (Mγ N) (C N) (ν N)
  have hpt : ∀ N, ∀ᵐ z ∂μ N, ‖Z N z - Z₀ N z‖ ≤ δ N z.2 := fun N ↦ by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hae N)] with z hz
    have bd : ∀ y ∈ cellIndex d (n₂ N) (m N - 2),
        ‖cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n₂ N) y) (n₂ N)) z.2 -
          inviscidCellMatrix (m N) (latticePt (n₂ N) y) (n₂ N) z.2‖ ≤ δ N z.2 := fun y hy ↦
      (zmom_norm_le_opNorm _).trans ((le_add_of_nonneg_right
        (zcomp_errY_nonneg (M N) (m N) (Mγ N) (n₂ N, y) (ν N) z.2)).trans
        (zcomp_err_le_delta (M N) (m N) (Mγ N) (C N) (hmemC N y hy) (ν N) z.2))
    have hc := hcell N _ hz.1 _ hz.2
    show ‖(_, _) - (_, _)‖ ≤ _
    rw [Prod.mk_sub_mk, Prod.norm_def]
    exact max_le (bd _ hc.1) (bd _ hc.2)
  have hnorm : ∀ q : ℝ, 1 ≤ q → ∀ᶠ N : ℕ in atTop,
      eLpNorm (δ N) (ENNReal.ofReal q) (M N).P.toMeasure ≤ ENNReal.ofReal (1 / N) := fun q hq ↦ by
    filter_upwards [hν, eventually_ge_atTop ⌈q⌉₊] with N hN hqN
    exact hN.2.2.2 q hq (Nat.ceil_le.1 hqN)
  have hclose := fun q (hq : 1 ≤ q) ↦ zcells_tendsto_lintegral β (fun N ↦ (M N).P.toMeasure) Z Z₀ δ
    (hν.mono fun N hN ↦ hN.2.2.1) (Eventually.of_forall hpt) hnorm hq
  let L : (Mat d × Mat d → ℝ) → ℝ := fun g ↦ ∫ ω, g (Xl 1 ω * Xl 0 ω, Xl 2 ω * Xl 0 ω) ∂P₁
  have hnx : ∀ x : (Mat d × Mat d) × (Mat d × Mat d), ‖(x.1.1, x.2.1)‖ ≤ ‖x‖ := fun x ↦ by
    rw [Prod.norm_def]
    exact max_le ((norm_fst_le x.1).trans (norm_fst_le x)) ((norm_fst_le x.2).trans (norm_snd_le x))
  have h3 : ∀ g : Mat d × Mat d → ℝ, Continuous g → (∃ Cg q : ℝ, ∀ x, |g x| ≤ Cg * (1 + ‖x‖ ^ q)) →
      (∀ᶠ N in atTop, Integrable (fun z ↦ g (Z N z)) (μ N)) ∧
        Tendsto (fun N ↦ ∫ z, g (Z N z) ∂μ N) atTop (𝓝 (L g)) := fun g hg hgr ↦ by
    obtain ⟨C0, q, hC0, hq1, hb⟩ := zlim_exists_growth hg hgr
    obtain ⟨hev, -, ht⟩ := hpoly (fun x ↦ g (x.1.1, x.2.1)) (hg.comp (by fun_prop))
      ⟨C0, q, fun x ↦ (hb _).trans (mul_le_mul_of_nonneg_left (add_le_add_right
        (Real.rpow_le_rpow (norm_nonneg _) (hnx x) (by linarith)) _) hC0)⟩
    have hsl : ∀ᶠ N in atTop, ∀ p ∈ I N, ∀ c ∈ Pairs N p,
        Integrable (fun ω ↦ g (Z N (sepQ p c, ω))) (M N).P.toMeasure := hev
    have hint : ∀ᶠ N in atTop, Integrable (fun z ↦ g (Z N z)) (μ N) := hsl.mono fun N h ↦ by
      have := hβp N
      refine zmom_integrable_prod (β N) (M N).P.toMeasure (hfin N) (fun q hq ↦ hq)
        (hg.measurable.comp_aemeasurable (hZ N)).aestronglyMeasurable fun q hq ↦ ?_
      obtain ⟨h1, h2⟩ := hat N q hq
      simpa only [hfib] using h _ h1 _ h2
    refine ⟨hint, ht.congr' ?_⟩
    filter_upwards [hint] with N h
    exact hconv N (fun c ω ↦ g (cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n₂ N) c.1) (n₂ N)) ω,
      cubeMatrix (ν N).2 (m N) 0 (cube (latticePt (n₂ N) c.2) (n₂ N)) ω)) h
  have hZe : ∀ᶠ N in atTop, AEMeasurable (Z N) (μ N) := Eventually.of_forall hZ
  have R3 := zlim_tendsto_of_moment_close μ Z Z₀ hZe hZ₀ hclose L h3
  intro g hg hgr
  obtain ⟨hi, ht⟩ := R3 g hg hgr
  have hsl : ∀ᶠ N in atTop, ∀ p ∈ I N, ∀ c ∈ Pairs N p,
      Integrable (fun ω ↦ g (Z₀ N (sepQ p c, ω))) (M N).P.toMeasure :=
    hi.mono fun N h p hp c hc ↦ zmom_integrable_slice (β N) (M N).P.toMeasure
      (F := fun z ↦ g (Z₀ N z)) h (hat' N p hp c hc)
  refine ⟨hsl, ht.congr' (hi.mono fun N h ↦ ?_)⟩
  exact (hconv N (fun c ω ↦ g (X₀ N c ω)) h).symm

end

end IntermittentField
