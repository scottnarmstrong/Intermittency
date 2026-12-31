module

public import MatrixChaos.Composition.Kunita.Back.Sums
public import MatrixChaos.Composition.Kunita.Back.StepLimit
public import MatrixChaos.Composition.Kunita.Back.Freeze
public import MatrixChaos.Composition.Kunita.Back.Facts
import MatrixChaos.Composition.Kunita.Forward.Strat
import MatrixChaos.Common.Ito.Unique.Two
import MatrixChaos.Composition.Driver.Neg
import MatrixChaos.Composition.Kunita.Strat.Bound
import MatrixChaos.Composition.Kunita.Strat.Tendsto
import MatrixChaos.Frozen.ae_compE_cocycle
import MatrixChaos.Frozen.measurable_compSigma_compE

/-! # The backward Stratonovich sums along `Y` converge to `Y_{s,t}(x) - x`

First clause of Proposition 3.3(ii) for `θ = 1/2`. The sums of the reversed noise along `X'(v) = Y_{t-v,t}(x)`
(`θ ↦ 1 - θ`, sign `-`) follow the Euler scheme of the negated reversed noise up to the one-step error
`E ‖ρ_j‖² ≤ C (δ + η²) δ` (the one-step bound for `Y` at a point known at the later time, by freezing, and the
cocycle `Y_{u',t} = Y_{u',u} ∘ Y_{u,t}`), whose fourth moments of the steps and eighth moments of the
positions are those of the displacement; Kunita's bound for the difference of the Stratonovich and Itô sums
(`IsFlowDriver.exists_lintegral_stratonovich_le`) then gives the `θ = 1/2` limit from the `θ = 1` one
(`sections/01-statements.tex:243-245`; `sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {g : ℝ≥0 → ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- **The steps of `Y` along the reversed grid, frozen.** For `j < N`, with `u = t - v_j` and
`u' = t - v_{j+1}`, the point `Y_{u,t}(x)` is known at time `u`, and `Y_{u',t}(x) = Y_{u',u}(Y_{u,t}(x))`
almost surely, so the step moments of `Y_{u',u}` pass to the step of the process along the grid. -/
theorem compFlow_back_step_lintegral_le (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (hg : Continuous g) (hφ : IsCompFlow P W g φ) {t u' u : ℝ≥0}
    (hu'u : u' ≤ u) (hut : u ≤ t) (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) {m : ℕ} {w : ℝ≥0∞}
    (hw : ∀ y, ∫⁻ ω, ‖compInvFlow φ u' u ω y - y - c • (W u ω y - W u' ω y)‖ₑ ^ m ∂P ≤ w) :
    ∫⁻ ω, ‖compInvFlow φ u' t ω x - compInvFlow φ u t ω x -
      c • (W u ω (compInvFlow φ u t ω x) - W u' ω (compInvFlow φ u t ω x))‖ₑ ^ m ∂P ≤ w := by
  refine le_of_eq_of_le (lintegral_congr_ae ?_) (compFlow_back_lintegral_step_pow_le hd hQ hW hg hφ
    hu'u c hw (Z := fun ω => compInvFlow φ u t ω x)
    (measurable_compSigma_compE hd hQ hW hg hφ hut x).1)
  filter_upwards [ae_compE_cocycle hd hQ hW hg hφ] with ω hω
  rw [(hω u' u t hu'u hut).1]
  rfl

/-- **Clause 1 of Proposition 3.3(ii), `θ = 1/2`.** The backward Stratonovich sums along `Y` converge to
`Y_{s,t}(x) - x`. -/
theorem compFlow_tendstoInMeasure_back_fieldStochSum_half (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) (hg : Continuous g)
    (hφ : IsCompFlow P W g φ) {s t : ℝ≥0} (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    TendstoInMeasure P (fun n ω => fieldStochSum (1 / 2) (fun u => Real.sqrt (g u)) W
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω) atTop
      (fun ω => compInvFlow φ s t ω x - x) := by
  have hdrv : IsFlowDriver P (fun v => compSigma P W (t - v) t) 0 t
      (fun v ω y => -revNoise W t v ω y) := (hW.isFlowDriver_rev hd hQ t).neg
  have hκ : Continuous fun u => Real.sqrt (g u) := Real.continuous_sqrt.comp hg
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    hκ.continuousOn
  obtain ⟨C₁, hC₁, hstep⟩ := compFlow_exists_back_step_sq_le hd hQ hW hg hφ t
  obtain ⟨K₄, hK₄, hdisp4⟩ := compFlow_exists_back_lintegral_displacement_le hd hQ hW hg hφ t
    (m := 2) (by norm_num)
  obtain ⟨K₈, hK₈, hdisp8⟩ := compFlow_exists_back_lintegral_displacement_le hd hQ hW hg hφ t
    (m := 4) (by norm_num)
  obtain ⟨C, hC, hmain⟩ := hdrv.exists_lintegral_stratonovich_le hd
  set L : ℝ := ((t - s : ℝ≥0) : ℝ) with hL
  have hL0 : 0 ≤ L := NNReal.coe_nonneg _
  set δ : ℕ → ℝ := fun n => L / 2 ^ n with hδ
  have hδ0 : ∀ n, 0 ≤ δ n := fun n => by positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul L
    simpa [hδ, div_eq_mul_inv, inv_pow] using this
  obtain ⟨η, hη0, hηlim, hηosc⟩ := exists_modulus_seq (f := fun u => Real.sqrt (g u)) hκ t hδ0 hδlim
  set r : ℕ → ℝ := fun n => Real.sqrt (C₁ * (δ n + η n ^ 2)) with hr
  have hr0 : ∀ n, 0 ≤ r n := fun n => Real.sqrt_nonneg _
  have hrsq : ∀ n, r n ^ 2 = C₁ * (δ n + η n ^ 2) := fun n => Real.sq_sqrt (by
    have := hδ0 n
    positivity)
  have hrlim : Tendsto r atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => C₁ * (δ n + η n ^ 2)) atTop (𝓝 (C₁ * (0 + 0 ^ 2))) :=
      (hδlim.add (hηlim.pow 2)).const_mul C₁
    have := h0.sqrt
    simpa [hr] using this
  have hcoc := ae_compE_cocycle hd hQ hW hg hφ
  -- the reversed grid
  have hgrid : ∀ n j, j < 2 ^ n → t - kunitaGrid 0 (t - s) (2 ^ n) (j + 1) ≤
      t - kunitaGrid 0 (t - s) (2 ^ n) j :=
    fun n j _ => tsub_le_tsub_left (kunitaGrid_mono j.le_succ) t
  have hstepδ : ∀ n j, j < 2 ^ n → ((t - kunitaGrid 0 (t - s) (2 ^ n) j -
      (t - kunitaGrid 0 (t - s) (2 ^ n) (j + 1)) : ℝ≥0) : ℝ) = δ n := fun n j hj => by
    rw [kunitaBack_sub_sub_succ hj]
    simp [hδ, hL]
  -- the step at the grid points
  have hfreeze : ∀ n j, j < 2 ^ n → ∀ (c : ℝ) (m : ℕ) (w : ℝ≥0∞),
      (∀ y, ∫⁻ ω, ‖compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) (j + 1))
        (t - kunitaGrid 0 (t - s) (2 ^ n) j) ω y - y -
          c • (W (t - kunitaGrid 0 (t - s) (2 ^ n) j) ω y -
            W (t - kunitaGrid 0 (t - s) (2 ^ n) (j + 1)) ω y)‖ₑ ^ m ∂P ≤ w) →
      ∫⁻ ω, ‖compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) (j + 1)) t ω x -
        compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) j) t ω x -
        c • (W (t - kunitaGrid 0 (t - s) (2 ^ n) j) ω
              (compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) j) t ω x) -
            W (t - kunitaGrid 0 (t - s) (2 ^ n) (j + 1)) ω
              (compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) j) t ω x))‖ₑ ^ m ∂P ≤ w :=
    fun n j hj c m w hw => compFlow_back_step_lintegral_le hd hQ hW hg hφ (hgrid n j hj) tsub_le_self x c hw
  -- the sums
  set X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun v ω => compInvFlow φ (t - v) t ω x with hX'
  set c' : ℕ → ℝ≥0 → ℝ := fun n v => Real.sqrt (g (t - (v + (t - s) / ((2 ^ n : ℕ) : ℝ≥0)))) with hc'
  have hES : ∀ (θ : ℝ) n ω, fieldStochSum θ (fun u => Real.sqrt (g u)) W
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω =
      -fieldStochSum (1 - θ) (c' n) (fun v ω y => -revNoise W t v ω y) X' 0 (t - s) (2 ^ n) ω :=
    fun θ n ω => by
    rw [fieldStochSum_eq_rev hst (pow_pos two_pos n), fieldStochSum_neg (F := revNoise W t), neg_neg]
    rfl
  have hdiff : ∀ n ω, fieldStochSum 1 (fun u => Real.sqrt (g u)) W
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω - fieldStochSum (1 / 2) (fun u => Real.sqrt (g u)) W
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω =
      fieldStochSum (1 / 2) (c' n) (fun v ω y => -revNoise W t v ω y) X' 0 (t - s) (2 ^ n) ω -
      fieldStochSum 0 (c' n) (fun v ω y => -revNoise W t v ω y) X' 0 (t - s) (2 ^ n) ω :=
    fun n ω => by
    have e1 := hES 1 n ω
    have e2 := hES (1 / 2) n ω
    rw [sub_self] at e1
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at e2
    rw [e1, e2, neg_sub_neg]
  have hθ1 := compFlow_tendstoInMeasure_back_fieldStochSum hd hQ hW hg hφ hst x
  rcases eq_or_lt_of_le hst with hts | hlt
  · -- `t = s`: every increment vanishes
    subst hts
    have : (fun n ω => fieldStochSum (1 / 2) (fun u => Real.sqrt (g u)) W
        (fun u ω => compInvFlow φ u s ω x) s s (2 ^ n) ω) =
        fun n ω => fieldStochSum 1 (fun u => Real.sqrt (g u)) W
        (fun u ω => compInvFlow φ u s ω x) s s (2 ^ n) ω := by
      funext n ω
      simp [fieldStochSum]
    rw [this]
    exact hθ1
  have hLpos : 0 < L := by simpa [hL] using hlt
  have hδpos : ∀ n, 0 < δ n := fun n => by positivity
  set sn : ℕ → ℝ := fun n => Real.sqrt (δ n) with hsn
  have hsn2 : ∀ n, sn n ^ 2 = δ n := fun n => Real.sq_sqrt (hδ0 n)
  have hsnlim : Tendsto sn atTop (𝓝 0) := by simpa [hsn] using hδlim.sqrt
  have hcc : ∀ n j, c' n (kunitaGrid 0 (t - s) (2 ^ n) j) =
      Real.sqrt (g (t - kunitaGrid 0 (t - s) (2 ^ n) (j + 1))) := fun n j => by
    simp only [hc']
    rw [kunitaBack_grid_succ, tsub_zero]
  have hτt : ∀ n j, kunitaGrid 0 (t - s) (2 ^ n) j ≤ t - s → t - kunitaGrid 0 (t - s) (2 ^ n) j ≤ t :=
    fun n j _ => tsub_le_self
  have hdelta : ∀ n j, j < 2 ^ n → ∀ a ∈ Set.Icc (t - kunitaGrid 0 (t - s) (2 ^ n) (j + 1))
      (t - kunitaGrid 0 (t - s) (2 ^ n) j), ∀ b ∈ Set.Icc (t - kunitaGrid 0 (t - s) (2 ^ n) (j + 1))
      (t - kunitaGrid 0 (t - s) (2 ^ n) j), |Real.sqrt (g a) - Real.sqrt (g b)| ≤ η n :=
    fun n j hj a ha b hb => hηosc n a (ha.2.trans tsub_le_self) b (hb.2.trans tsub_le_self) (by
      rw [NNReal.dist_eq]
      have h1 : ((a : ℝ≥0) : ℝ) ≤ ((t - kunitaGrid 0 (t - s) (2 ^ n) j : ℝ≥0) : ℝ) := ha.2
      have h2 : ((a : ℝ≥0) : ℝ) ≥ ((t - kunitaGrid 0 (t - s) (2 ^ n) (j + 1) : ℝ≥0) : ℝ) := ha.1
      have h3 : ((b : ℝ≥0) : ℝ) ≤ ((t - kunitaGrid 0 (t - s) (2 ^ n) j : ℝ≥0) : ℝ) := hb.2
      have h4 : ((b : ℝ≥0) : ℝ) ≥ ((t - kunitaGrid 0 (t - s) (2 ^ n) (j + 1) : ℝ≥0) : ℝ) := hb.1
      have h5 := hstepδ n j hj
      rw [NNReal.coe_sub (hgrid n j hj)] at h5
      rw [abs_le]
      constructor <;> linarith)
  -- the `L¹` bound for each scale
  obtain ⟨C', hbound⟩ : ∃ C' : ℝ, ∀ n, ∫⁻ ω, ‖fieldStochSum 1 (fun u => Real.sqrt (g u)) W
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω - fieldStochSum (1 / 2) (fun u => Real.sqrt (g u)) W
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω‖ₑ ∂P ≤ ENNReal.ofReal (C' * (sn n + r n)) := by
    set M : ℝ := 2 ^ 8 * (‖x‖ ^ 8 + K₈ * L ^ 4) with hM
    have hM0 : 0 ≤ M := by positivity
    refine ⟨C * (1 + (1 / 2 : ℝ) ^ 2 * B ^ 4 * L + |(1 / 2 : ℝ)| * B * L * (1 + K₄ + M)),
      fun n => ?_⟩
    have hN : 0 < 2 ^ n := pow_pos two_pos n
    have hs0 : 0 < sn n := Real.sqrt_pos.2 (hδpos n)
    have hss : sn n ^ 2 = ((t - s - 0 : ℝ≥0) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
      rw [hsn2, tsub_zero]
      simp [hδ, hL]
    have hX : ∀ v ∈ Set.Icc (0 : ℝ≥0) (t - s), Measurable[compSigma P W (t - v) t] (X' v) :=
      fun v _ => (measurable_compSigma_compE hd hQ hW hg hφ tsub_le_self x).1
    have hcB : ∀ u ∈ Set.Icc (0 : ℝ≥0) (t - s), |c' n u| ≤ B := fun u _ => by
      have := hB (t - (u + (t - s) / ((2 ^ n : ℕ) : ℝ≥0))) ⟨zero_le, tsub_le_self⟩
      rw [Real.norm_eq_abs] at this
      exact this
    have hρ : ∀ j < 2 ^ n, ∫⁻ ω, ‖X' (kunitaGrid 0 (t - s) (2 ^ n) (j + 1)) ω -
        X' (kunitaGrid 0 (t - s) (2 ^ n) j) ω + c' n (kunitaGrid 0 (t - s) (2 ^ n) j) •
          ((fun v ω y => -revNoise W t v ω y) (kunitaGrid 0 (t - s) (2 ^ n) (j + 1)) ω
              (X' (kunitaGrid 0 (t - s) (2 ^ n) j) ω) -
            (fun v ω y => -revNoise W t v ω y) (kunitaGrid 0 (t - s) (2 ^ n) j) ω
              (X' (kunitaGrid 0 (t - s) (2 ^ n) j) ω))‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (r n ^ 2 * sn n ^ 2) := fun j hj => by
      have h := hfreeze n j hj (Real.sqrt (g (t - kunitaGrid 0 (t - s) (2 ^ n) (j + 1)))) 2
        (ENNReal.ofReal (C₁ * (δ n + η n ^ 2) * δ n)) (fun y => by
          have := hstep (hgrid n j hj) tsub_le_self (hdelta n j hj) y
          rwa [hstepδ n j hj] at this)
      rw [hrsq, hsn2]
      refine le_of_eq_of_le (lintegral_congr fun ω => ?_) h
      have hpt : X' (kunitaGrid 0 (t - s) (2 ^ n) (j + 1)) ω -
        X' (kunitaGrid 0 (t - s) (2 ^ n) j) ω + c' n (kunitaGrid 0 (t - s) (2 ^ n) j) •
          ((fun v ω y => -revNoise W t v ω y) (kunitaGrid 0 (t - s) (2 ^ n) (j + 1)) ω
              (X' (kunitaGrid 0 (t - s) (2 ^ n) j) ω) -
            (fun v ω y => -revNoise W t v ω y) (kunitaGrid 0 (t - s) (2 ^ n) j) ω
              (X' (kunitaGrid 0 (t - s) (2 ^ n) j) ω)) =
          compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) (j + 1)) t ω x -
        compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) j) t ω x -
        Real.sqrt (g (t - kunitaGrid 0 (t - s) (2 ^ n) (j + 1))) •
          (W (t - kunitaGrid 0 (t - s) (2 ^ n) j) ω
              (compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) j) t ω x) -
            W (t - kunitaGrid 0 (t - s) (2 ^ n) (j + 1)) ω
              (compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) j) t ω x)) := by
        rw [hcc]
        simp only [hX', revNoise]
        module
      rw [hpt]
    have hZ : ∀ j < 2 ^ n, ∫⁻ ω, ‖X' (kunitaGrid 0 (t - s) (2 ^ n) (j + 1)) ω -
        X' (kunitaGrid 0 (t - s) (2 ^ n) j) ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (K₄ * sn n ^ 4) :=
      fun j hj => by
      have h := hfreeze n j hj 0 4 (ENNReal.ofReal (K₄ * δ n ^ 2)) (fun y => by
        have := hdisp4 (hgrid n j hj) tsub_le_self y
        rw [hstepδ n j hj] at this
        simpa using this)
      have e : sn n ^ 4 = δ n ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hsn2]
      rw [e]
      simpa using h
    have hY : ∀ j ≤ 2 ^ n, ∫⁻ ω, ‖X' (kunitaGrid 0 (t - s) (2 ^ n) j) ω‖ₑ ^ 8 ∂P ≤
        ENNReal.ofReal M := fun j hj => by
      have hτj : kunitaGrid 0 (t - s) (2 ^ n) j ≤ t - s := kunitaGrid_le zero_le hj
      have hτL : ((kunitaGrid 0 (t - s) (2 ^ n) j : ℝ≥0) : ℝ) ≤ L := by exact_mod_cast hτj
      have h8 := hdisp8 (u' := t - kunitaGrid 0 (t - s) (2 ^ n) j) (u := t) tsub_le_self le_rfl x
      rw [tsub_tsub_cancel_of_le (hτj.trans tsub_le_self)] at h8
      have hmeas : Measurable fun ω => ‖compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) j) t ω x - x‖ₑ ^ 8 :=
        ((((measurable_compSigma_compE hd hQ hW hg hφ tsub_le_self x).1).mono (hdrv.le _) le_rfl).sub_const
          x).enorm.pow_const 8
      have hpt : ∀ ω, ‖compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) j) t ω x‖ₑ ^ 8 ≤
          2 ^ 8 * (‖x‖ₑ ^ 8 + ‖compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) j) t ω x - x‖ₑ ^ 8) :=
        fun ω => (pow_le_pow_left' (le_of_eq_of_le (by rw [add_sub_cancel])
          (enorm_add_le x (compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) j) t ω x - x))) 8).trans
          (ennreal_add_pow_eight_le _ _)
      calc _ ≤ ∫⁻ ω, 2 ^ 8 * (‖x‖ₑ ^ 8 + ‖compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) j) t ω x - x‖ₑ ^ 8) ∂P :=
            lintegral_mono hpt
        _ = 2 ^ 8 * (‖x‖ₑ ^ 8 + ∫⁻ ω, ‖compInvFlow φ (t - kunitaGrid 0 (t - s) (2 ^ n) j) t ω x - x‖ₑ ^ 8 ∂P) := by
            rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left measurable_const,
              lintegral_const, measure_univ, mul_one]
        _ ≤ 2 ^ 8 * (‖x‖ₑ ^ 8 + ENNReal.ofReal (K₈ * L ^ 4)) := by
            gcongr
            exact h8.trans (ENNReal.ofReal_le_ofReal (by gcongr))
        _ = ENNReal.ofReal M := by
            rw [hM, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 ^ 8), ENNReal.ofReal_add
              (by positivity) (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
            simp
    have key := hmain (a := 0) (b := t - s) zero_le zero_le tsub_le_self hN hs0 hss
      (θ := 1 / 2) (B := B) (K := K₄) (M := M) (r := r n) (c := c' n) hcB hK₄ hM0 (hr0 n)
      hX hρ hZ hY
    rw [tsub_zero] at key
    refine le_of_eq_of_le (lintegral_congr fun ω => ?_) key
    rw [hdiff]
  have hmeas : ∀ n, Measurable fun ω => fieldStochSum 1 (fun u => Real.sqrt (g u)) W
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω - fieldStochSum (1 / 2) (fun u => Real.sqrt (g u)) W
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω := fun n => by
    have hXm : ∀ v ∈ Set.Icc (0 : ℝ≥0) (t - s), Measurable (X' v) := fun v _ =>
      (measurable_compSigma_compE hd hQ hW hg hφ tsub_le_self x).1.mono (hdrv.le v) le_rfl
    have h0 := hdrv.measurable_fieldStochSum (N := 2 ^ n) (θ := 0) (c := c' n) zero_le hXm
    have h1 := hdrv.measurable_fieldStochSum (N := 2 ^ n) (θ := 1 / 2) (c := c' n) zero_le hXm
    have := h1.sub h0
    simp only [hdiff]
    exact this
  have hD : TendstoInMeasure P (fun n ω => fieldStochSum 1 (fun u => Real.sqrt (g u)) W
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω - fieldStochSum (1 / 2) (fun u => Real.sqrt (g u)) W
      (fun u ω => compInvFlow φ u t ω x) s t (2 ^ n) ω) atTop (fun _ => 0) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h := fun n => ENNReal.ofReal (C' * (sn n + r n))) ?_ (fun n => zero_le) (fun n => ?_)
    · have := ENNReal.tendsto_ofReal ((hsnlim.add hrlim).const_mul C')
      simpa using this
    · rw [eLpNorm_one_eq_lintegral_enorm]
      · simpa using hbound n
      · exact ((hmeas n).aestronglyMeasurable.sub aestronglyMeasurable_const)
  have := tendstoInMeasure_sub hθ1 hD
  simpa using this

end MatrixChaos
