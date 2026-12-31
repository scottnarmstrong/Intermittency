module

public import IntermittentField.Propagation.Step.OneStep
public import IntermittentField.Propagation.Step.Cells
import IntermittentField.Propagation.Step.Taylor
public import IntermittentField.Propagation.Step.Stationary
import IntermittentField.Propagation.Step.Rows
import IntermittentField.Propagation.Step.Step3
import IntermittentField.Propagation.Step.Concrete
import IntermittentField.Propagation.Step.Sizes
import IntermittentField.Propagation.Semigroup.Regularity
import MatrixChaos.Common.Euler.MomentsQ.Increment
import IntermittentField.Genealogy.Descent.Stationary
import IntermittentField.Genealogy.Descent.Tile
import IntermittentField.Block.Decoupling.Reindex
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Proof.Recurrence.Observations
import AnomalousScaling.Proof.Recurrence.LinearIdentity
import AnomalousScaling.Prelim.CountGeo.Whitney
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Frozen.neZero_of_model
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.Basic

/-! # Step 3b: the stationarity identity `hstat` of `pgstep_assemble`

`04:127`–`04:129`. For `f` with `‖f‖* < ∞`, the number `Ψ_i(A) = E ⨍_{x,T} Df(𝐔_{i,x,T})[𝐔_{i,x,T}·A]` (the same
matrix `A` in every copy) is linear in `A` and does not depend on the pair `i`, by translation invariance of the cube
matrices (`gndesc_identDistrib_translate`) and the independence of the copies; hence `⨍_i Ψ_i(a_i) = Ψ(⨍_i a_i)`,
which is `μ Ψ(Id)` when `⨍_i a_i = μ Id`.

* `pgstep_copies_integral_eq`: independent copies of identically distributed variables (a function of the
  `N` copies has the same mean for either).
* `pgstep_stat_hyp`: `⟨⟨Df(𝐔)[𝐔·a_i]⟩⟩ = μ ⟨⟨Df(𝐔)[𝐔]⟩⟩` for `⨍_i a_i = μ Id`, in the form `∫ pgstepAvg`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling AnomalousScaling.Proof
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d N r : ℕ}

/-- `N` independent copies of a law: a function of the copies has the same mean for `F₁(copy)` and `F₂(copy)`
when `F₁`, `F₂` are identically distributed. -/
theorem pgstep_copies_integral_eq {Ω S E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
    [MeasurableSpace E] {ωc : Fin N → Ω → S} (hωm : ∀ ι, Measurable (ωc ι))
    (hωl : ∀ ι, μ.map (ωc ι) = P) (hωi : iIndepFun ωc μ) {F₁ F₂ : S → E}
    (hid : IdentDistrib F₁ F₂ P P) {G : (Fin N → E) → ℝ} (hG : Measurable G) :
    ∫ ω, G (fun ι ↦ F₁ (ωc ι ω)) ∂μ = ∫ ω, G (fun ι ↦ F₂ (ωc ι ω)) ∂μ := by
  have hW : μ.map (fun ω ι ↦ ωc ι ω) = Measure.pi (fun _ ↦ P) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun ι ↦ (hωm ι).aemeasurable)).1 hωi]
    simp only [hωl]
  have hWm : Measurable (fun ω ι ↦ ωc ι ω) := measurable_pi_iff.2 hωm
  have key : ∀ {F : S → E}, AEMeasurable F P →
      μ.map (fun ω ι ↦ F (ωc ι ω)) = Measure.pi (fun _ ↦ P.map F) := fun {F} hF ↦ by
    have h1 : (fun ω ι ↦ F (ωc ι ω)) = (fun (w : Fin N → S) ι ↦ F (w ι)) ∘ (fun ω ι ↦ ωc ι ω) := rfl
    have h2 : AEMeasurable (fun (w : Fin N → S) ι ↦ F (w ι)) (μ.map (fun ω ι ↦ ωc ι ω)) := by
      rw [hW]
      exact aemeasurable_pi_iff.2 fun ι ↦
        hF.comp_quasiMeasurePreserving (measurePreserving_eval (fun _ : Fin N ↦ P) ι).quasiMeasurePreserving
    rw [h1, ← AEMeasurable.map_map_of_aemeasurable h2 hWm.aemeasurable, hW]
    exact Measure.pi_map_pi fun _ ↦ hF
  have hm : ∀ {F : S → E}, AEMeasurable F P → AEMeasurable (fun ω ι ↦ F (ωc ι ω)) μ := fun {F} hF ↦
    aemeasurable_pi_iff.2 fun ι ↦ (show AEMeasurable F (μ.map (ωc ι)) by rwa [hωl ι]).comp_aemeasurable
      (hωm ι).aemeasurable
  rw [← integral_map (hm hid.aemeasurable_fst) hG.aestronglyMeasurable,
    ← integral_map (hm hid.aemeasurable_snd) hG.aestronglyMeasurable, key hid.aemeasurable_fst,
    key hid.aemeasurable_snd, hid.map_eq]

/-- Translation by the centre `z'` of the pair: for a cell `x` of the pair with `x − z' ∈ 𝒞_{n_*}(□_{L'−2})`, the
tuple of the cells `x + Q_j` in `V'_i = z' + □_{L'}` has the law of the tuple of the cells `(x − z') + Q_j` in `□_{L'}`. -/
theorem pgstep_tuple_identDistrib (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (D : Design d r)
    {L' : ℤ} (hL' : D.ambient + 2 ≤ L') (b : ℝ) (z : Fin d → ℤ) (x : Fin d → ℤ)
    (hx : x - z ∈ cellIndex d D.ambient (L' - 2))
    (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) :
    IdentDistrib (fun ω ↦ pgstepTuple M D L' (latticePt D.ambient z) b x T ω)
      (fun ω ↦ pgstepTuple M D L' 0 b (x - z) T ω) M.P.toMeasure M.P.toMeasure := by
  have := neZero_of_model M
  have hsub : ∀ j, cube (latticePt D.ambient (x - z) + latticePt (D.slot j) (T j : Fin d → ℤ)) (D.slot j) ⊆
      cube 0 L' := fun j ↦ by
    refine (cube_add_cell_subset (latticePt D.ambient (x - z)) (D.slot_le j) (T j).2).trans ?_
    have h0 : latticePt D.ambient (0 : Fin d → ℤ) = 0 := by ext i; simp [latticePt]
    have := gndesc_cube_subset_cell (x := 0) (by omega : D.ambient ≤ L' - 2) (by simpa using hx)
    rw [h0] at this
    exact this.trans (gndesc_cube_mono (by omega))
  have hid := gndesc_identDistrib_translate d hd cstar γ hcstar M hM hRot (latticePt D.ambient z)
  have hΨ : Measurable fun F : CubePair d → Mat d ↦ fun j : Fin r ↦ b⁻¹ • F
      ⟨((0, L'), (latticePt D.ambient (x - z) + latticePt (D.slot j) (T j : Fin d → ℤ), D.slot j)), hsub j⟩ :=
    measurable_pi_iff.2 fun j ↦ (measurable_pi_apply _).const_smul b⁻¹
  convert hid.comp hΨ using 2 with ω
  · funext j
    have hx' : x = z + (x - z) := (add_sub_cancel z x).symm
    simp only [pgstepTuple, Function.comp_apply, add_zero]
    rw [hx', latticePt_add, add_sub_cancel_left, add_assoc]
  · rfl

/-- A term of weight `0` is integrable whatever `g` is. -/
private theorem pgstep_wmul_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : ℝ}
    (hc : 0 ≤ c) {g : Ω → ℝ} (h : 0 < c → Integrable g μ) : Integrable (fun ω ↦ c * g ω) μ := by
  rcases hc.eq_or_lt with h0 | h0
  · simp [← h0]
  · exact (h h0).const_mul _

/-- The mean of `⟨⟨G⟩⟩` is the average over the pairs of the means of the averages over the cells of the pair. -/
theorem pgstep_integral_avg (D : Design d r) {L' L m : ℤ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {G : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) →
      ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → Ω → ℝ}
    (hI : ∀ (i : pairIndex d D.ambient L' L m) (x : pairCells d D.ambient L' i.1) T,
      0 < (D.law T).toReal → Integrable (G i.1 x T) μ) :
    ∫ ω, pgstepAvg D L' L m (fun i x T ↦ G i x T ω) ∂μ =
      (∑ᶠ i : pairIndex d D.ambient L' L m, ∫ ω, cellAvg (pairCells d D.ambient L' i.1) (fun x ↦
        ∑ T, (D.law T).toReal * G i.1 x T ω) ∂μ) / Nat.card (pairIndex d D.ambient L' L m) := by
  classical
  have := finite_pairIndex d D.ambient L' L m
  have := Fintype.ofFinite (pairIndex d D.ambient L' L m)
  have hfin (i : pairIndex d D.ambient L' L m) : Finite (pairCells d D.ambient L' i.1) :=
    finite_pairCells i.1
  have hint (i : pairIndex d D.ambient L' L m) : Integrable (fun ω ↦ cellAvg (pairCells d D.ambient L' i.1)
      fun x ↦ ∑ T, (D.law T).toReal * G i.1 x T ω) μ :=
    recurrence_integrable_cellAvg fun x ↦ integrable_finsetSum _ fun T _ ↦
      pgstep_wmul_integrable ENNReal.toReal_nonneg (hI i x T)
  simp only [pgstepAvg, pairCellAvg_eq_pairAvg, finsum_eq_sum_of_fintype]
  rw [integral_div, integral_finsetSum _ fun i _ ↦ hint i]

theorem pgstep_continuous_deriv_right {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) (A : Mat d) :
    Continuous fun V : Fin N → Fin r → Mat d ↦ fderiv ℝ f V (pgstepRight V fun _ ↦ A) :=
  (hf.continuous_fderiv (by norm_num)).clm_apply (continuous_pi fun k ↦ continuous_pi fun j ↦
    ((continuous_apply j).comp (continuous_apply k)).matrix_mul continuous_const)

/-- `Df(U)[U·A]` is integrable when `|U|_F` is. -/
theorem pgstep_deriv_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) (hfn : pgsemiNorm f ≠ ⊤)
    {U : Ω → Fin N → Fin r → Mat d} (hU : AEMeasurable U μ)
    (hU1 : Integrable (fun ω ↦ pgsemiFrob (U ω)) μ) (A : Mat d) :
    Integrable (fun ω ↦ fderiv ℝ f (U ω) (pgstepRight (U ω) fun _ ↦ A)) μ := by
  exact ((hU1.const_mul ((pgsemiNorm f).toReal * MatrixChaos.frobNorm A)).mono'
    ((pgstep_continuous_deriv_right hf A).measurable.comp_aemeasurable hU).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      refine (pgstep_fderiv_le hfn _ _).trans ?_
      exact (mul_le_mul_of_nonneg_left (pgsemi_frob_mul_right_le _ (fun _ ↦ A)
        (MatrixChaos.frobNorm_nonneg _) fun _ ↦ le_rfl) ENNReal.toReal_nonneg).trans_eq (by ring)))

/-- **Step 3b, stationarity** (`04:127`–`04:129`): if the average of the matrices `a_i` over the pairs is `μ' Id`,
then `⟨⟨Df(𝐔)[𝐔·a_i]⟩⟩ = μ' ⟨⟨Df(𝐔)[𝐔]⟩⟩`, where `𝐔 = 𝐔_{i,x,T}` is the tuple of the `N` independent copies of
the cell matrices of the cube `V'_i`, and `·a_i` acts in every copy. -/
theorem pgstep_stat_hyp (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (M : ABKModel d) (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (D : Design d r)
    {L' L m : ℤ} (hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (b : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ωc : Fin N → Ω → ℤ → ShellField d}
    (hωm : ∀ ι, Measurable (ωc ι)) (hωl : ∀ ι, μ.map (ωc ι) = M.P.toMeasure) (hωi : iIndepFun ωc μ)
    {U : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) → ((j : Fin r) → cellIndex d (D.slot j) D.ambient) →
      Ω → Fin N → Fin r → Mat d}
    (hU : ∀ i x T ω ι, U i x T ω ι = pgstepTuple M D L' (latticePt D.ambient i.2) b x T (ωc ι ω))
    {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) (hfn : pgsemiNorm f ≠ ⊤)
    (hU1 : ∀ (i : pairIndex d D.ambient L' L m) (x : pairCells d D.ambient L' i.1) T,
      0 < (D.law T).toReal → Integrable (fun ω ↦ pgsemiFrob (U i.1 x T ω)) μ)
    (a : (Fin d → ℤ) × (Fin d → ℤ) → Mat d) {μ' : ℝ}
    (hmean : (Nat.card (pairIndex d D.ambient L' L m) : ℝ)⁻¹ • ∑ᶠ i : pairIndex d D.ambient L' L m, a i.1 =
      μ' • (1 : Mat d)) :
    ∫ ω, pgstepAvg D L' L m (fun i x T ↦
        fderiv ℝ f (U i x T ω) (pgstepRight (U i x T ω) fun _ ↦ a i)) ∂μ =
      μ' * ∫ ω, pgstepAvg D L' L m (fun i x T ↦ fderiv ℝ f (U i x T ω) (U i x T ω)) ∂μ := by
  classical
  have := neZero_of_model M
  have : BorelSpace (Fin N → Fin r → Mat d) := inferInstance
  have hfI := finite_pairIndex d D.ambient L' L m
  have := Fintype.ofFinite (pairIndex d D.ambient L' L m)
  set B := (pgsemiNorm f).toReal with hB
  let g (A : Mat d) (V : Fin N → Fin r → Mat d) : ℝ := fderiv ℝ f V (pgstepRight V fun _ ↦ A)
  have hgc (A : Mat d) : Continuous (g A) := pgstep_continuous_deriv_right hf A
  have hUe (i : pairIndex d D.ambient L' L m) (x : pairCells d D.ambient L' i.1) T :
      U i.1 x T = fun ω ι ↦ pgstepTuple M D L' (latticePt D.ambient i.1.2) b x T (ωc ι ω) :=
    funext fun ω ↦ funext fun ι ↦ hU _ _ _ _ _
  have hUae (i : pairIndex d D.ambient L' L m) (x : pairCells d D.ambient L' i.1) T :
      AEMeasurable (U i.1 x T) μ := by
    rw [hUe]
    exact aemeasurable_pi_iff.2 fun ι ↦ (show AEMeasurable (fun ω' ↦ pgstepTuple M D L'
      (latticePt D.ambient i.1.2) b x T ω') (μ.map (ωc ι)) by
        rw [hωl ι]; exact pgstep_aemeasurable_tuple M D b (pgstep_pair_cell_sub hs i x).2.1 T).comp_aemeasurable
      (hωm ι).aemeasurable
  have hI (A : Mat d) (i : pairIndex d D.ambient L' L m) (x : pairCells d D.ambient L' i.1) T
      (hT : 0 < (D.law T).toReal) : Integrable (fun ω ↦ g A (U i.1 x T ω)) μ :=
    pgstep_deriv_integrable hf hfn (hUae i x T) (hU1 i x T hT) A
  let Kf (A : Mat d) (y : Fin d → ℤ) (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) : ℝ :=
    ∫ ω, g A (fun ι ↦ pgstepTuple M D L' 0 b y T (ωc ι ω)) ∂μ
  have hJK (A : Mat d) (i : pairIndex d D.ambient L' L m) (x : pairCells d D.ambient L' i.1) T :
      ∫ ω, g A (U i.1 x T ω) ∂μ = Kf A (x - i.1.2) T := by
    simp only [hUe]
    exact pgstep_copies_integral_eq hωm hωl hωi (pgstep_tuple_identDistrib d hd cstar γ hcstar M hM hRot D
      hs.1 b i.1.2 x (show (x : Fin d → ℤ) - i.1.2 ∈ cellIndex d D.ambient (L' - 2) from x.2) T)
      (hgc A).measurable
  have hfin2 := (finite_cellIndex d D.ambient (L' - 2)).to_subtype
  have := Fintype.ofFinite (cellIndex d D.ambient (L' - 2))
  have hS (i : pairIndex d D.ambient L' L m) (A : Mat d) :
      ∫ ω, cellAvg (pairCells d D.ambient L' i.1) (fun x ↦ ∑ T, (D.law T).toReal * g A (U i.1 x T ω)) ∂μ =
      cellAvg (cellIndex d D.ambient (L' - 2)) (fun y ↦ ∑ T, (D.law T).toReal * Kf A y T) := by
    have := finite_pairCells (n := D.ambient) (L' := L') i.1
    have := Fintype.ofFinite (pairCells d D.ambient L' i.1)
    rw [recurrence_integral_cellAvg fun x ↦ integrable_finsetSum _ fun T _ ↦
      pgstep_wmul_integrable ENNReal.toReal_nonneg (hI A i x T)]
    let e := pairCellOffsetEquiv (d := d) (n := D.ambient) (L' := L') i.1
    simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_congr e]
    congr 1
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [integral_finsetSum _ fun T _ ↦ pgstep_wmul_integrable ENNReal.toReal_nonneg (hI A i x T)]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [integral_const_mul, hJK]
    rfl
  have hgadd (A A' : Mat d) (V : Fin N → Fin r → Mat d) : g (A + A') V = g A V + g A' V := by
    simp only [g, ← map_add]
    congr 1
    funext ι j
    simp [mul_add]
  have hgsmul (c : ℝ) (A : Mat d) (V : Fin N → Fin r → Mat d) : g (c • A) V = c * g A V := by
    simp only [g, ← smul_eq_mul, ← map_smul]
    congr 1
    funext ι j
    simp
  obtain ⟨i₀⟩ := recurrence_nonempty_pairIndex d D.ambient L' L m
  have hKadd (A A' : Mat d) (y : Fin d → ℤ) (hy : y ∈ cellIndex d D.ambient (L' - 2)) T
      (hT : 0 < (D.law T).toReal) :
      Kf (A + A') y T = Kf A y T + Kf A' y T := by
    have hx : i₀.1.2 + y - i₀.1.2 = y := add_sub_cancel_left _ _
    let x : pairCells d D.ambient L' i₀.1 := ⟨i₀.1.2 + y, by
      change i₀.1.2 + y - i₀.1.2 ∈ cellIndex d D.ambient (L' - 2); rwa [hx]⟩
    have h := fun B ↦ hJK B i₀ x T
    have hx' : (x : Fin d → ℤ) - i₀.1.2 = y := hx
    rw [hx'] at h
    rw [← h, ← h, ← h]
    simp only [hgadd]
    exact integral_add (hI A i₀ x T hT) (hI A' i₀ x T hT)
  let HL : Mat d →ₗ[ℝ] ℝ :=
    { toFun := fun A ↦ cellAvg (cellIndex d D.ambient (L' - 2)) (fun y ↦ ∑ T, (D.law T).toReal * Kf A y T)
      map_add' := fun A A' ↦ by
        simp only [cellAvg, finsum_eq_sum_of_fintype, ← add_div, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        rcases (ENNReal.toReal_nonneg (a := D.law T)).eq_or_lt with h0 | h0
        · rw [← h0]; ring
        · rw [hKadd A A' y y.2 T h0, mul_add]
      map_smul' := fun c A ↦ by
        simp only [cellAvg, finsum_eq_sum_of_fintype, RingHom.id_apply, smul_eq_mul]
        rw [← mul_div_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        simp only [Kf, hgsmul, integral_const_mul]
        ring }
  have : Nonempty (pairIndex d D.ambient L' L m) := ⟨i₀⟩
  have hcard : (Fintype.card (pairIndex d D.ambient L' L m) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hg1 (V : Fin N → Fin r → Mat d) : g 1 V = fderiv ℝ f V V := by
    simp only [g]; congr 1; funext ι j; simp
  refine (pgstep_integral_avg D (G := fun i x T ω ↦ g (a i) (U i x T ω)) fun i x T ↦ hI (a i.1) i x T).trans ?_
  rw [show (∫ ω, pgstepAvg D L' L m (fun i x T ↦ fderiv ℝ f (U i x T ω) (U i x T ω)) ∂μ) =
    ∫ ω, pgstepAvg D L' L m (fun i x T ↦ g 1 (U i x T ω)) ∂μ by simp only [hg1],
    pgstep_integral_avg D (G := fun i x T ω ↦ g 1 (U i x T ω)) fun i x T ↦ hI 1 i x T]
  simp only [hS, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at hmean ⊢
  have e1 : (∑ i : pairIndex d D.ambient L' L m, HL (a i.1)) / Fintype.card (pairIndex d D.ambient L' L m) =
      HL (μ' • (1 : Mat d)) := by
    rw [div_eq_inv_mul, ← smul_eq_mul, ← map_sum, ← map_smul, hmean]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hcard]
  rw [map_smul, smul_eq_mul] at e1
  exact e1

/-- Positive weight of the index `t = (i, x, T)` is `0 < π(T)`. -/
theorem pgstepWeight_pos_iff (D : Design d r) {L' L m : ℤ} (hs : D.ambient + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (t : PgIdx D L' L m) : 0 < pgstepWeight D L' L m t ↔ 0 < (D.law t.2).toReal := by
  have := pgstep_nonempty_cells D hs
  have : (0 : ℝ) < Fintype.card (Σ i : pairIndex d D.ambient L' L m, pairCells d D.ambient L' i.1) :=
    Nat.cast_pos.2 Fintype.card_pos
  exact div_pos_iff_of_pos_right this

/-- The mean of a design average is the weighted sum of the means over the indices of positive weight. -/
theorem pgstep_avg_integral_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (D : Design d r)
    (L' L m : ℤ) {g : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) →
      ((j : Fin r) → cellIndex d (D.slot j) D.ambient) → Ω → ℝ}
    (hg : ∀ t : PgIdx D L' L m, 0 < pgstepWeight D L' L m t → Integrable (g t.1.1.1 t.1.2.1 t.2) μ) :
    ∫ ω, pgstepAvg D L' L m (fun i x T ↦ g i x T ω) ∂μ =
      ∑ t : {t : PgIdx D L' L m // 0 < pgstepWeight D L' L m t}, pgstepWeight D L' L m t.1 *
        ∫ ω, g t.1.1.1.1 t.1.1.2.1 t.1.2 ω ∂μ := by
  rw [pgstepAvg_integral D L' L m g hg, pgstepAvg_eq_sum]
  exact (pgstep_sum_pos D L' L m fun t ↦ ∫ ω, g t.1.1.1 t.1.2.1 t.2 ω ∂μ).symm

/-- **Sizes as Bochner bounds** (single copy): a lintegral bound for the design average of nonnegative
`g` gives each `g` (of positive weight) integrable and the bound for the weighted sum of the means. -/
theorem pgstep_bochner_avg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (D : Design d r) {L' L m : ℤ}
    {g : (Fin d → ℤ) × (Fin d → ℤ) → (Fin d → ℤ) → ((j : Fin r) → cellIndex d (D.slot j) D.ambient) →
      Ω → ℝ} (hg0 : ∀ i x T ω, 0 ≤ g i x T ω)
    (hgm : ∀ t : PgIdx D L' L m, AEMeasurable (g t.1.1.1 t.1.2.1 t.2) P) {a a' : ℝ} (ha : a ≤ a')
    (ha' : 0 ≤ a') {S : ℝ≥0∞} (hS : S ≠ ⊤)
    (h : ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ g i x T ω) ∂P ≤ ENNReal.ofReal a * S) :
    (∀ t : PgIdx D L' L m, 0 < pgstepWeight D L' L m t → Integrable (g t.1.1.1 t.1.2.1 t.2) P) ∧
    ∑ t : {t : PgIdx D L' L m // 0 < pgstepWeight D L' L m t}, pgstepWeight D L' L m t.1 *
      ∫ ω, g t.1.1.1.1 t.1.1.2.1 t.1.2 ω ∂P ≤ a' * S.toReal := by
  have hS0 : 0 ≤ a' * S.toReal := mul_nonneg ha' ENNReal.toReal_nonneg
  have hS' : ∫⁻ ω, ENNReal.ofReal (pgstepAvg D L' L m fun i x T ↦ g i x T ω) ∂P ≤
      ENNReal.ofReal (a' * S.toReal) := by
    rw [ENNReal.ofReal_mul ha', ENNReal.ofReal_toReal hS]
    exact h.trans (by gcongr)
  have e (ω : Ω) : pgstepAvg D L' L m (fun i x T ↦ g i x T ω) =
      ∑ t : {t : PgIdx D L' L m // 0 < pgstepWeight D L' L m t},
        pgstepWeight D L' L m t.1 * g t.1.1.1.1 t.1.1.2.1 t.1.2 ω := by
    rw [pgstepAvg_eq_sum, pgstep_sum_pos D L' L m fun t ↦ g t.1.1.1 t.1.2.1 t.2 ω]
  simp only [e] at hS'
  obtain ⟨h1, h2⟩ := pgstep_wsum_bochner (c := fun t : {t : PgIdx D L' L m // 0 < pgstepWeight D L' L m t} ↦
    pgstepWeight D L' L m t.1) (fun t ↦ t.2) (fun t ω ↦ hg0 _ _ _ ω) (fun t ↦ hgm t.1) hS0 hS'
  exact ⟨fun t ht ↦ h1 ⟨t, ht⟩, h2⟩

/-- `N` independent copies: `E ∑_ι g(ω_ι) = N E g`, and the sum is integrable. -/
theorem pgstep_copy_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Ω → ℝ} (hg : Integrable g P) (N : ℕ) :
    Integrable (fun ω : Fin N → Ω ↦ ∑ ι, g (ω ι)) (Measure.pi fun _ ↦ P) ∧
      ∫ ω, ∑ ι, g (ω ι) ∂(Measure.pi fun _ : Fin N ↦ P) = N * ∫ ω, g ω ∂P := by
  have hi (ι : Fin N) := (pgcopy_integrable hg.aestronglyMeasurable ι).2 hg
  refine ⟨integrable_finsetSum _ fun ι _ ↦ hi ι, ?_⟩
  rw [integral_finsetSum _ fun ι _ ↦ hi ι]
  simp [pgcopy_integral hg.aestronglyMeasurable]

/-- `𝓛f` is continuous for `f ∈ C⁴`. -/
theorem pgsemiL_continuous {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) :
    Continuous (pgsemiL f) := by
  have h2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (by norm_num : ((1 : ℕ) : WithTop ℕ∞) + 1 ≤ 4)).continuous_fderiv (by norm_num)
  refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun a _ ↦
    continuous_finsetSum _ fun b _ ↦ continuous_finsetSum _ fun c _ ↦
    continuous_finsetSum _ fun e _ ↦ continuous_const.mul ?_)
  refine (h2.clm_apply (continuous_pi fun k ↦ continuous_pi fun j ↦ ?_)).clm_apply
    (continuous_pi fun k ↦ continuous_pi fun j ↦ ?_)
  all_goals
    by_cases hk : k = i
    · subst hk
      simp only [ite_true]
      exact ((continuous_apply j).comp (continuous_apply k)).matrix_mul continuous_const
    · simp only [hk, ite_false]; exact continuous_const

/-- Lifting a family of single-copy bounds to `N` copies: if `G_t(ω) = ∑_ι g_t(ω_ι)` then each `G_t` is
integrable and `∑_t c_t E G_t ≤ N a` whenever `∑_t c_t E g_t ≤ a`. -/
theorem pgstep_lift_sum {Z : Type*} [Fintype Z] {c : Z → ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {g : Z → Ω → ℝ} {G : Z → (Fin N → Ω) → ℝ}
    (hG : ∀ t ω, G t ω = ∑ ι, g t (ω ι)) (hI : ∀ t, Integrable (g t) P) {a : ℝ}
    (ha : ∑ t, c t * ∫ ω, g t ω ∂P ≤ a) :
    (∀ t, Integrable (G t) (Measure.pi fun _ : Fin N ↦ P)) ∧
      ∑ t, c t * ∫ ω, G t ω ∂(Measure.pi fun _ : Fin N ↦ P) ≤ N * a := by
  have hG' : G = fun t ω ↦ ∑ ι, g t (ω ι) := funext₂ hG
  subst hG'
  refine ⟨fun t ↦ (pgstep_copy_integral (hI t) N).1, ?_⟩
  calc ∑ t, c t * ∫ ω, ∑ ι, g t (ω ι) ∂(Measure.pi fun _ : Fin N ↦ P)
      = ∑ t, c t * (N * ∫ ω, g t ω ∂P) :=
        Finset.sum_congr rfl fun t _ ↦ by rw [(pgstep_copy_integral (hI t) N).2]
    _ = N * ∑ t, c t * ∫ ω, g t ω ∂P := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    _ ≤ N * a := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)

/-- `g` is integrable when `g²` is and `g` is a.e. measurable (probability measure). -/
theorem pgstep_integrable_of_sq_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : AEMeasurable g μ) (hg2 : Integrable (fun ω ↦ g ω ^ 2) μ) : Integrable g μ :=
  (hg2.add (integrable_const (1 : ℝ))).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs, Pi.add_apply]
      nlinarith [sq_nonneg (|g ω| - 1), sq_abs (g ω), abs_nonneg (g ω)])

/-- `∑_j |F_j|_F²` is a.e. measurable when the tuple `F` is. -/
theorem pgstep_aem_sumsq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Fin r → Mat d}
    (hF : AEMeasurable F P) : AEMeasurable (fun ω ↦ ∑ j, matInner (F ω j) (F ω j)) P := by
  simp only [pgstep_matInner_self]
  exact Finset.aemeasurable_fun_sum _ fun j _ ↦
    (pgstep_measurable_frobNorm.comp_aemeasurable ((measurable_pi_apply j).comp_aemeasurable hF)).pow_const 2

end IntermittentField
