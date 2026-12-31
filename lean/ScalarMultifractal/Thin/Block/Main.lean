module

public import ScalarMultifractal.Thin.Block.CellTests
public import ScalarMultifractal.Thin.Block.Tiles
public import MatrixChaos.Frozen.Defs.IsSlBrownian
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainA.Boxes
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.Defs.LinearSlope
import IntermittentField.Exponents.Second.Sol
import MatrixChaos.Common.Euler.MomentsQ.Increment
import ScalarMultifractal.Thin.Block.Event
import ScalarMultifractal.Thin.Block.Window

/-! # One block (Lemma 9.6)

Source: `sections/09-thin.tex:71-81`. The normalized energy of the family of solutions with the
slopes `S₀` is `y_T = S₀·𝕐_T S₀`. On an event `𝖡(I)` of the shells of the scales at most `r + 2` on
the closure of `W_I`, of probability at least `1 - u₁`: if `I` passes the tests and is balanced, then
for each exponent `σ` at least `8βn'` cells of scale `r - M'` pass the tests, are balanced and
satisfy `|log(y_Q/y_I) - σL| ≤ 2θL`; and for the cell `I = A_* = □_{-2}` the same holds with `y_Q/|S₀|²`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField ScalarMultifractal.Dimension.Local
open scoped ENNReal NNReal

namespace ScalarMultifractal.Thin.Block

variable {d : ℕ} {ι : Type} [Fintype ι]

/-- `y_T = ∑_a S₀_a · 𝕐_T S₀_a`: the normalized energy on `T` of the solutions with the slopes `S₀`. -/
@[expose] noncomputable def cellEnergy (M : ABKModel d) (S₀ : ι → Vec d) (T : Set (Vec d))
    (ω : ℤ → ShellField d) : ℝ :=
  quadForm S₀ (energyTensor M 0 T ω)

/-- The cell `I = x + □_l` is `K`-balanced: `0 < y_I` and `y_{V_I} ≤ K y_I`, `V_I = x + □_{l+2+b}`. -/
@[expose] def Balanced (M : ABKModel d) (S₀ : ι → Vec d) (K : ℝ) (b : ℕ) (x : Vec d) (l : ℤ)
    (ω : ℤ → ShellField d) : Prop :=
  0 < cellEnergy M S₀ (cube x l) ω ∧
    cellEnergy M S₀ (cube x (l + 2 + b)) ω ≤ K * cellEnergy M S₀ (cube x l) ω

/-- The energy of the solutions with the slopes `S₀` is `σ̄_0 y_T`. -/
private theorem energyOn_eq_cellEnergy [NeZero d] (M : ABKModel d) (S₀ : ι → Vec d)
    {T : Set (Vec d)} (hT : T ⊆ cube 0 0) (ω : ℤ → ShellField d) {G : ι → Vec d → Vec d}
    (hG : ∀ a, G a =ᵐ[volume.restrict T] solutionGrad (cube 0 0) (cube_isDomain 0 0)
      (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1)
      (S₀ a) 0) :
    energyOn M.nu T G = sigmaBar M 0 * cellEnergy M S₀ T ω := by
  have h := energyOn_solutionGrad M 0 0 hT ω S₀
  rw [windowEnergyTensor_zero] at h
  rw [cellEnergy, ← h]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg (_ * ·) (integral_congr_ae ?_)
  filter_upwards [hG a] with y hy
  rw [hy]

/-- The logarithm of a ratio comparable with `w ∈ (e^{(σ-θ)L}, e^{(σ+θ)L})`. -/
private theorem abs_log_sub_le {R A w σ θ L : ℝ} (hA : 1 ≤ A) (hAL : Real.log A ≤ θ * L)
    (h₁ : Real.exp ((σ - θ) * L) < w) (h₂ : w < Real.exp ((σ + θ) * L)) (h₃ : w ≤ A * R)
    (h₄ : R ≤ A * w) : |Real.log R - σ * L| ≤ 2 * θ * L := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hw : 0 < w := (Real.exp_pos _).trans h₁
  have hR : 0 < R := pos_of_mul_pos_right (hw.trans_le h₃) hA0.le
  have e₁ := (Real.lt_log_iff_exp_lt hw).2 h₁
  have e₂ := (Real.log_lt_iff_lt_exp hw).2 h₂
  have e₃ := Real.log_le_log hw h₃
  have e₄ := Real.log_le_log hR h₄
  rw [Real.log_mul hA0.ne' hR.ne'] at e₃
  rw [Real.log_mul hA0.ne' hw.ne'] at e₄
  rw [abs_le]
  constructor <;> linarith only [e₁, e₂, e₃, e₄, hAL]

omit [Fintype ι] in
/-- The solutions with the slopes `S₀` on `V ⊆ □_0`, and their affine minimizers on `W ⊆ V`. -/
private theorem exists_restricted_solutions [NeZero d] (M : ABKModel d) (S₀ : ι → Vec d)
    (ω : ℤ → ShellField d) {x : Vec d} {k l : ℤ} (hV : cube x l ⊆ cube 0 0) (hkl : k ≤ l) :
    ∃ (w : ι → H1Function (cube x l)) (c : ι → ℝ) (ζ : ι → Vec d),
      (∀ a, IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube x l) (w a) 0) ∧
      (∀ a, (w a).grad =ᵐ[volume.restrict (cube x l)] solutionGrad (cube 0 0) (cube_isDomain 0 0)
        (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1)
        (S₀ a) 0) ∧
      ∀ a, IsAffineMinimizer (cube x k) (w a).toFun (c a) (ζ a) := by
  have hu (a : ι) : ∃ (w : H1Function (cube x l)) (c : ℝ) (ζ : Vec d),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube x l) w 0 ∧
      w.grad =ᵐ[volume.restrict (cube x l)] solutionGrad (cube 0 0) (cube_isDomain 0 0)
        (coeffField M.nu 0 ω) (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1)
        (S₀ a) 0 ∧ IsAffineMinimizer (cube x k) w.toFun c ζ := by
    obtain ⟨u, hu, -, hgr⟩ := extwo_solution (coeffField M.nu 0 ω)
      (coeffField_isUniformlyElliptic M.nu_pos 0 ω (cube_isDomain 0 0).2.1) (S₀ a)
    have hVo : IsOpen (cube x l) := (cube_isDomain x l).1
    obtain ⟨c, hc⟩ := TwoLevel.affineMinimizer_toLp (cube_isDomain x k)
      ((u.restrict hVo hV).restrict (cube_isDomain x k).1 (TwoLevel.chainA_cube_subset x hkl)).memL2
    exact ⟨u.restrict hVo hV, c, _,
      Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict hVo hV hu,
      ae_restrict_of_ae_restrict_of_subset hV hgr, hc⟩
  choose w c ζ h₁ h₂ h₃ using hu
  exact ⟨w, c, ζ, h₁, h₂, h₃⟩

/-- **One block (Lemma 9.6).** The constants are chosen in the order of the source: `C`, `C_exc`
depend on the data; then `K ≥ 16·3^d`, and `L`, `θ`, `β` and the finite set `X` of exponents, such that
each band has probability at least `100·3^d β` at the height `L` (e.th.band) and
`θL ≥ log(4CK/c_P)`; then `b ≥ b₁` and `t ≤ t₁` with `C_exc b t ≤ 1`; then `u₁`; then `γ₃`, `η₃`. The
condition on the molecular ratio holds if `ϱ ≤ 1/h` with the length `h` of the blocks and small `γ`. -/
theorem exists_block (ι : Type) [Fintype ι] (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C Cexc : ℝ, 1 ≤ C ∧ 0 < Cexc ∧ ∀ (K θ L β B : ℝ) (X : Finset ℝ), 16 * 3 ^ d ≤ K → 0 < θ →
    0 < L → 0 < β → 0 < B → Real.log (4 * C * K / cP d) ≤ θ * L →
    ∀ (Ω₀ : Type) [MeasurableSpace Ω₀] (P₀ : Measure Ω₀) [IsProbabilityMeasure P₀]
      (G₀ : ℝ≥0 → Ω₀ → Mat d) (hG₀ : MatrixChaos.IsSlBrownian P₀ G₀ (1 / 2) (1 / 2)),
    (let Y := fun ω ↦ Real.exp (-L) • ((MatrixChaos.brownianSL hG₀ L.toNNReal ω).transpose *
        MatrixChaos.brownianSL hG₀ L.toNNReal ω)
      ∀ S : ι → Vec d, slopeSq S = 1 → ∀ σ ∈ X, ENNReal.ofReal (100 * 3 ^ d * β) ≤
        P₀ {ω | Real.exp ((σ - θ / 2) * L) ≤ quadForm S (Y ω) ∧
          quadForm S (Y ω) ≤ Real.exp ((σ + θ / 2) * L) ∧ MatrixChaos.frobNorm (Y ω) ≤ B}) →
    ∃ (b₁ : ℕ) (t₁ : ℝ), 2 ≤ b₁ ∧ t₁ ∈ Set.Ioc 0 1 ∧
    ∀ (b : ℕ) (t : ℝ), b₁ ≤ b → t ∈ Set.Ioc 0 t₁ → Cexc * b * t ≤ 1 → ∀ u₁ : ℝ, 0 < u₁ →
    ∃ γ₃ η₃ : ℝ, 0 < γ₃ ∧ 0 < η₃ ∧
    ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₃ →
    ∃ Ev : ℕ → ℤ → Vec d → Set (ℤ → ShellField d),
    ∀ (M' : ℕ) (r : ℤ) (x : Vec d), |γ * M' * Real.log 3 - L| ≤ η₃ → r ≤ -2 →
      cube x r ⊆ cube 0 0 → molecularRatio M.nu γ cstar (r - M' + 2) ≤ η₃ →
      b + 3 ≤ M' ∧
      (∀ U : Set (Vec d), closure (cube x (r + 2)) ⊆ U →
        MeasurableSet[sigmaLE M (r + 2) U] (Ev M' r x)) ∧
      M.P.toMeasure (Ev M' r x)ᶜ ≤ ENNReal.ofReal u₁ ∧
      ∀ ω ∈ Ev M' r x, ∀ S₀ : ι → Vec d, 0 < slopeSq S₀ → ∀ σ ∈ X,
        (PassesTests γ M b t x r ω → Balanced M S₀ K b x r ω →
          ∃ A ⊆ cellFin d (r - M') r, 8 * β * (cellFin d (r - M') r).card ≤ (A.card : ℝ) ∧
            ∀ y ∈ A, PassesTests γ M b t (x + latticePt (r - M') y) (r - M') ω ∧
              Balanced M S₀ K b (x + latticePt (r - M') y) (r - M') ω ∧
              |Real.log (cellEnergy M S₀ (cube (x + latticePt (r - M') y) (r - M')) ω /
                cellEnergy M S₀ (cube x r) ω) - σ * L| ≤ 2 * θ * L) ∧
        (r = -2 → x = 0 →
          ∃ A ⊆ cellFin d (r - M') r, 8 * β * (cellFin d (r - M') r).card ≤ (A.card : ℝ) ∧
            ∀ y ∈ A, PassesTests γ M b t (x + latticePt (r - M') y) (r - M') ω ∧
              Balanced M S₀ K b (x + latticePt (r - M') y) (r - M') ω ∧
              |Real.log (cellEnergy M S₀ (cube (x + latticePt (r - M') y) (r - M')) ω /
                slopeSq S₀) - σ * L| ≤ 2 * θ * L) := by
  obtain ⟨C, Cexc, hC, hCexc, H⟩ := exists_cell_comparison d hd cstar hc
  have hcP := cP_pos d
  refine ⟨C, Cexc, hC, hCexc, fun K θ L β B X hK hθ hL hβ hB hlog Ω₀ _ P₀ _ G₀ hG₀ hband ↦ ?_⟩
  have h3d : (1 : ℝ) ≤ 3 ^ d := one_le_pow₀ (by norm_num)
  have hK1 : 1 ≤ K := by linarith only [hK, h3d]
  have hθL : 0 < θ * L := mul_pos hθ hL
  -- (Q3)
  obtain ⟨wm, hwm, Hwm⟩ := exists_common_pos X (p := fun σ δ ↦ δ ≤ Real.exp ((σ - θ) * L))
    fun σ _ ↦ ⟨_, Real.exp_pos _, fun _ _ h ↦ h⟩
  obtain ⟨η, hη, Hη⟩ := exists_common_pos X (p := fun σ δ ↦
      4 * B * δ ≤ (1 - Real.exp (-(θ * L / 4))) * Real.exp ((σ - 3 * θ / 4) * L)) fun σ _ ↦ by
    have h : 0 < 1 - Real.exp (-(θ * L / 4)) :=
      sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith only [hθL]))
    refine ⟨(1 - Real.exp (-(θ * L / 4))) * Real.exp ((σ - 3 * θ / 4) * L) / (4 * B), by positivity,
      fun δ' _ h' ↦ ?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).1 h'
  obtain ⟨N, hN, hnet⟩ := exists_slope_net ι d hη
  obtain ⟨b₁, t₁, γ₂, hb₁, ht₁, hγ₂, H⟩ := H K (min (1 / 4) (cP d * wm * β / 256)) hK1
    ⟨by positivity, min_le_left _ _⟩
  refine ⟨b₁, t₁, hb₁, ht₁, fun b t hb ht hbt u₁ hu₁ ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, H₁⟩ := exists_measure_blockEvent_compl_le hd hc hL hθ hB
    (by positivity : 0 < 50 * 3 ^ d * β) (by positivity : 0 < wm / 8) hβ ht.1 b X N hG₀
    (fun S hS σ hσ ↦ (hband S (hN S hS) σ hσ).trans' (ENNReal.ofReal_le_ofReal (le_of_eq (by ring))))
    hu₁
  obtain ⟨γ₁, hγ₁, H₂⟩ := exists_passesTests_of_cellTests d hd cstar hc.1 ⟨ht.1, ht.2.trans ht₁.2⟩
  refine ⟨min δ₁ (min γ₁ (min γ₂ 1)), δ₁, by have := hγ₂.1; positivity, hδ₁,
    fun γ M hM hR hγ ↦ ⟨fun M' r x ↦
      blockEvent M γ b t θ L B (50 * 3 ^ d * β) (wm / 8) β X N x r (r - M'), ?_⟩⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  intro M' r x hH hr hI hρ
  obtain ⟨hbM, hprob⟩ := H₁ γ M x r M' hγ0 (hγ.trans (min_le_left _ _)) hM hR hH hρ
  have hs : r - M' + (b + 3 : ℕ) ≤ r := by omega
  refine ⟨hbM, fun U hU ↦ measurableSet_blockEvent M γ b t θ L B _ _ β X N x hs hU, hprob,
    fun ω hω S₀ hS₀ σ hσ ↦ ?_⟩
  have hγ' : γ ≤ γ₁ := hγ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hγ'' : γ ≤ γ₂ :=
    hγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσ₀ : 0 < sigmaBar M 0 := (Annealed.sigmaBar M 0).2
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hCK : 1 ≤ C * K := one_le_mul_of_one_le_of_one_le hC hK1
  have hcP1 : cP d ≤ 1 := cP_le_one d
  set A₀ := 4 * C * K / cP d with hA₀
  have hA₁ : 4 * (C * K) ≤ A₀ := by
    rw [hA₀, le_div_iff₀ hcP]
    exact (mul_le_of_le_one_right (by positivity) hcP1).trans_eq (by ring)
  have hA₂ : 4 ≤ A₀ * cP d := by rw [hA₀, div_mul_cancel₀ _ hcP.ne']; linarith only [hCK]
  have hA₃ : 4 ≤ A₀ := by linarith only [hA₁, hCK]
  have hbal {D₁ D₂ : ℝ} (h0 : 0 < D₁) (h : D₂ ≤ 16 * 3 ^ d * D₁) : D₂ ≤ K * D₁ :=
    h.trans (mul_le_mul_of_nonneg_right hK h0.le)
  constructor
  · -- case (a)
    intro hT hB
    have hV : cube x (r + 2 + b) ⊆ cube 0 0 := hT.1
    have hIV : cube x r ⊆ cube x (r + 2 + b) := TwoLevel.chainA_cube_subset x (by omega)
    obtain ⟨w, c, ζ, hw, hgr, hζ⟩ := exists_restricted_solutions M S₀ ω hV (k := r + 2) (by omega)
    have hE {T : Set (Vec d)} (hTV : T ⊆ cube x (r + 2 + b)) :
        energyOn M.nu T (fun a ↦ (w a).grad) = sigmaBar M 0 * cellEnergy M S₀ T ω :=
      energyOn_eq_cellEnergy M S₀ (hTV.trans hV) ω fun a ↦
        ae_restrict_of_ae_restrict_of_subset hTV (hgr a)
    obtain ⟨p₁, p₂, p₃, -⟩ := H γ M hM hγ'' b t hb ht hbt x r ω hT ι w hw c ζ hζ (by
      beta_reduce
      rw [hE subset_rfl, hE hIV, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hB.2 hσ₀.le)
    set DI := energyOn M.nu (cube x r) fun a ↦ (w a).grad with hDI
    have hDI0 : 0 < DI := by rw [hDI, hE hIV]; exact mul_pos hσ₀ hB.1
    set P := sigmaBar M (r + 2) * slopeSq ζ with hP
    have hP0 : 0 < P := (mul_pos hcP hDI0).trans_le p₁
    have hζ0 : 0 < slopeSq ζ := pos_of_mul_pos_right hP0 (Annealed.sigmaBar M (r + 2)).2.le
    obtain ⟨A, hA, hAc, hAy⟩ := exists_selected_cells hs hβ hω hN hnet hη.le ‹0 < B› hθL hσ hwm
      (Hwm σ hσ wm hwm le_rfl) (Hη σ hσ η hη le_rfl) hζ0 (U := fun a ↦ (w a).grad)
      (fun a ↦ (w a).grad_memVectorL2.mono_measure (Measure.restrict_mono hIV le_rfl)) (p₃.trans (by
        refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hDI0.le).trans ?_
        have := mul_le_mul_of_nonneg_left p₁ (by positivity : 0 ≤ wm * β / 256)
        linarith only [this]))
    refine ⟨A, hA, hAc, fun y hy ↦ ?_⟩
    obtain ⟨q₁, q₂, q₃, q₄, v, v₁, v₂, q₅, q₆⟩ := hAy y hy
    have hQV : cube (x + latticePt (r - M') y) (r - M') ⊆
        cube (x + latticePt (r - M') y) (r - M' + 2 + b) := TwoLevel.chainA_cube_subset _ (by omega)
    have hQ := hE ((hQV.trans q₁).trans hIV)
    have hVQ := hE (q₁.trans hIV)
    refine ⟨H₂ γ M hM hγ' b x _ r (r - M') ω (by omega) (by omega) hI q₁ hT.2.2.2.2 q₂,
      ⟨?_, ?_⟩, ?_⟩
    · rw [hQ] at q₃
      exact pos_of_mul_pos_right q₃ hσ₀.le
    · have := hbal q₃ q₄
      rw [hQ, hVQ, mul_left_comm] at this
      exact le_of_mul_le_mul_left this hσ₀
    · rw [← mul_div_mul_left _ _ hσ₀.ne', ← hQ, ← hE hIV, ← hDI]
      have hv : 0 < v := (Real.exp_pos _).trans v₁
      refine abs_log_sub_le (by linarith only [hA₃]) hlog v₁ v₂ ?_ ?_
      · rw [mul_div_assoc', le_div_iff₀ hDI0]
        have e₁ := mul_le_mul_of_nonneg_left p₁ hv.le
        have hA0 : 0 < A₀ := by linarith only [hA₃]
        have e₂ := mul_le_mul_of_nonneg_left (q₅.trans' (div_le_div_of_nonneg_right
          (e₁.trans_eq (mul_comm v P)) (by norm_num))) hA0.le
        have e₃ := mul_le_mul_of_nonneg_right hA₂ (mul_pos hv hDI0).le
        linarith only [e₂, e₃]
      · rw [div_le_iff₀ hDI0]
        have e₁ := mul_le_mul_of_nonneg_right p₂ hv.le
        have e₂ := mul_le_mul_of_nonneg_right hA₁ (mul_pos hv hDI0).le
        linarith only [e₁, e₂, q₆]
  · -- case (b)
    rintro rfl rfl
    have hr0 : (-2 : ℤ) + 2 = 0 := by norm_num
    have hσr : 0 < sigmaBar M (-2 + 2) := (Annealed.sigmaBar M (-2 + 2)).2
    set V : ι → Vec d → Vec d := fun a ↦ solutionGrad (cube 0 (-2 + 2)) (cube_isDomain 0 (-2 + 2))
      (coeffField M.nu (-2 + 2) ω) (coeffField_isUniformlyElliptic M.nu_pos (-2 + 2) ω
        (cube_isDomain 0 (-2 + 2)).2.1) (S₀ a) 0 with hVdef
    have hIW : cube (0 : Vec d) (-2) ⊆ cube 0 (-2 + 2) := TwoLevel.chainA_cube_subset 0 (by norm_num)
    have hV (a : ι) : MemVectorL2 (cube 0 (-2)) (V a) :=
      (TwoLevel.memLp_slope_add_grad 0 (-2 + 2) (S₀ a) _).mono_measure
        (Measure.restrict_mono hIW le_rfl)
    have hE {T : Set (Vec d)} (hT : T ⊆ cube 0 (-2)) :
        energyOn M.nu T V = sigmaBar M (-2 + 2) * cellEnergy M S₀ T ω := by
      rw [hVdef, energyOn_solutionGrad M 0 (-2 + 2) (hT.trans hIW) ω S₀, cellEnergy,
        ← windowEnergyTensor_zero, hr0]
    set P := sigmaBar M (-2 + 2) * slopeSq S₀ with hP
    have hP0 : 0 < P := mul_pos hσr hS₀
    obtain ⟨A, hA, hAc, hAy⟩ := exists_selected_cells hs hβ hω hN hnet hη.le hB hθL hσ hwm
      (Hwm σ hσ wm hwm le_rfl) (Hη σ hσ η hη le_rfl) hS₀ hV (by
        have h0 : energyOn M.nu (cube 0 (-2)) (fun a y ↦ V a y - V a y) = 0 := by
          simp [energyOn, vecNormSq, vecDot, volumeAverage]
        exact h0.trans_le (by positivity))
    refine ⟨A, hA, hAc, fun y hy ↦ ?_⟩
    obtain ⟨q₁, q₂, q₃, q₄, v, v₁, v₂, q₅, q₆⟩ := hAy y hy
    rw [← hP] at q₅ q₆
    have hQV : cube (0 + latticePt (-2 - M') y) (-2 - M') ⊆
        cube (0 + latticePt (-2 - M') y) (-2 - M' + 2 + b) :=
      TwoLevel.chainA_cube_subset _ (by omega)
    have hQ := hE (hQV.trans q₁)
    have hVQ := hE q₁
    refine ⟨H₂ γ M hM hγ' b 0 _ (-2) (-2 - M') ω (by omega) (by omega) hI q₁ (by
      rw [upperShellSize_neg_two]; positivity) q₂, ⟨?_, ?_⟩, ?_⟩
    · rw [hQ] at q₃
      exact pos_of_mul_pos_right q₃ hσr.le
    · have := hbal q₃ q₄
      rw [hQ, hVQ, mul_left_comm] at this
      exact le_of_mul_le_mul_left this hσr
    · rw [← mul_div_mul_left _ _ hσr.ne', ← hQ, ← hP]
      have hv : 0 < v := (Real.exp_pos _).trans v₁
      have hA0 : 0 < A₀ := by linarith only [hA₃]
      refine abs_log_sub_le (by linarith only [hA₃]) hlog v₁ v₂ ?_ ?_
      · rw [mul_div_assoc', le_div_iff₀ hP0]
        have e₂ := mul_le_mul_of_nonneg_left q₅ hA0.le
        have e₃ := mul_le_mul_of_nonneg_right hA₃ (mul_pos hv hP0).le
        linarith only [e₂, e₃]
      · rw [div_le_iff₀ hP0]
        have e₂ := mul_le_mul_of_nonneg_right hA₃ (mul_pos hv hP0).le
        linarith only [e₂, q₆]

end ScalarMultifractal.Thin.Block
