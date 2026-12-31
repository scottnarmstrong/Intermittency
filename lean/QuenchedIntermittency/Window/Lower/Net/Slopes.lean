module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Window.Lower.Net.Points
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Exponents.Conventions.Frob.Pull
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix

/-! # Proposition 6.3 Step 1: a net of slopes (`04-window.tex:73`)

`qiwinlowA_reduce_to_net`: for a finite `c_win / (36 √d)`-net `𝒩` of the unit sphere, the event that
`Y^far(ζ) ≥ c_win^p 𝒮_p` fails for some unit slope `ζ` has probability at most `1/1000` (the event
`B_0`, on which the averaged Frobenius moment of the cell matrices is large) plus the sum over
`ζ_0 ∈ 𝒩` of the probabilities that `Y^far(ζ_0) ≥ (2 c_win)^p 𝒮_p` fails.

As in `Points.lean`, `l` is the scale of `Q = □_l`; the window is `□_{l+2}`. -/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm matrixFrobeniusNorm matrixFrobeniusNormSq)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- A finite `δ`-net of the unit sphere (`04-window.tex:73`); it depends only on `d` and `δ`. -/
theorem qiwinlowA_exists_net (d : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset (Vec d), (∀ ζ ∈ N, vecNorm ζ = 1) ∧
      ∀ ζ : Vec d, vecNorm ζ = 1 → ∃ ζ₀ ∈ N, vecNorm (ζ - ζ₀) ≤ δ := by
  classical
  obtain ⟨t, hts, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).totallyBounded δ hδ
  refine ⟨htf.toFinset.image WithLp.ofLp, fun ζ hζ ↦ ?_, fun ζ hζ ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hζ
    exact mem_sphere_zero_iff_norm.1 (hts (htf.mem_toFinset.1 hy))
  · have : WithLp.toLp 2 ζ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      mem_sphere_zero_iff_norm.2 hζ
    obtain ⟨y, hy, hball⟩ := Set.mem_iUnion₂.1 (hcov this)
    refine ⟨y.ofLp, Finset.mem_image_of_mem _ (htf.mem_toFinset.2 hy), ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hball
    exact hball.le

private theorem qiwinlowA_pointwise_of_loss {C I : Finset (Fin d → ℤ)} (hCI : C ⊆ I)
    (hcard : 4 / 5 * (I.card : ℝ) ≤ C.card) (hC : 0 < C.card) (B : (Fin d → ℤ) → Mat d)
    {p c S D K : ℝ} (hp : 1 ≤ p) (hc : 0 < c) (hS : 0 ≤ S)
    (hD : 0 ≤ D) (hK : 0 < K) (hDK : 1250 * D ≤ K ^ p)
    (hF : (∑ z ∈ I, matrixFrobeniusNorm (B z) ^ p) / I.card ≤ 1000 * D * S)
    {ζ ζ₀ : Vec d} (hζ : vecNorm (ζ - ζ₀) ≤ c / K)
    (h0 : (2 * c) ^ p * S ≤ (∑ z ∈ C, vecNorm (matVecMul (B z) ζ₀) ^ p) / C.card)
    :
    c ^ p * S ≤ (∑ z ∈ C, vecNorm (matVecMul (B z) ζ) ^ p) / C.card := by
  have hp0 : 0 < p := by linarith
  have hC' : (0 : ℝ) < C.card := by exact_mod_cast hC
  have hI' : (0 : ℝ) < I.card := by exact_mod_cast hC.trans_le (Finset.card_le_card hCI)
  have hnn (v : Mat d) (w : Vec d) : 0 ≤ vecNorm (matVecMul v w) := Book.Ch02.vecNorm_nonneg _
  set δ := c / K with hδ
  have hδ0 : 0 < δ := by positivity
  set Y := (∑ z ∈ C, vecNorm (matVecMul (B z) ζ) ^ p) / C.card with hY
  set E := (∑ z ∈ C, vecNorm (matVecMul (B z) (ζ₀ - ζ)) ^ p) / C.card with hE
  have hY0 : 0 ≤ Y := div_nonneg (Finset.sum_nonneg fun z _ ↦ Real.rpow_nonneg (hnn _ _) _) hC'.le
  have hE0 : 0 ≤ E := div_nonneg (Finset.sum_nonneg fun z _ ↦ Real.rpow_nonneg (hnn _ _) _) hC'.le
  -- the error of the net
  have hEb : E ≤ c ^ p * S := by
    have hle (z : Fin d → ℤ) : vecNorm (matVecMul (B z) (ζ₀ - ζ)) ^ p ≤
        δ ^ p * matrixFrobeniusNorm (B z) ^ p := by
      have hF0 : 0 ≤ matrixFrobeniusNorm (B z) := Real.sqrt_nonneg _
      rw [← Real.mul_rpow hδ0.le hF0]
      refine Real.rpow_le_rpow (hnn _ _) ?_ hp0.le
      have h1 : vecNorm (matVecMul (B z) (ζ₀ - ζ)) ≤
          matrixFrobeniusNorm (B z) * vecNorm (ζ₀ - ζ) := by
        have h := Book.Ch02.vecNormSq_matVecMul_le_matrixFrobeniusNormSq_mul_vecNormSq
          (B z) (ζ₀ - ζ)
        rw [← Book.Ch02.vecNorm_sq_eq_vecNormSq, ← Book.Ch02.vecNorm_sq_eq_vecNormSq] at h
        refine le_of_sq_le_sq ?_ (mul_nonneg hF0 (Book.Ch02.vecNorm_nonneg _))
        rwa [mul_pow, matrixFrobeniusNorm,
          Real.sq_sqrt (Book.Ch02.matrixFrobeniusNormSq_nonneg _)]
      have h2 : vecNorm (ζ₀ - ζ) ≤ δ := by
        have : vecNorm (ζ₀ - ζ) = vecNorm (ζ - ζ₀) := by
          unfold Book.Ch02.vecNorm
          rw [WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]
        rwa [this]
      rw [mul_comm δ]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hF0)
    have hsum : ∑ z ∈ C, vecNorm (matVecMul (B z) (ζ₀ - ζ)) ^ p ≤
        δ ^ p * ∑ z ∈ I, matrixFrobeniusNorm (B z) ^ p := by
      rw [Finset.mul_sum]
      exact (Finset.sum_le_sum fun z _ ↦ hle z).trans (Finset.sum_le_sum_of_subset_of_nonneg hCI
        fun z _ _ ↦ mul_nonneg (Real.rpow_nonneg hδ0.le _)
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
    have hcp : c ^ p = K ^ p * δ ^ p := by
      rw [← Real.mul_rpow hK.le hδ0.le, hδ, mul_div_cancel₀ _ hK.ne']
    set X := ∑ z ∈ I, matrixFrobeniusNorm (B z) ^ p with hX
    have hXb : X ≤ 1250 * D * S * C.card := by
      rw [div_le_iff₀ hI'] at hF
      have := mul_le_mul_of_nonneg_left hcard (show 0 ≤ 1250 * D * S by positivity)
      calc X ≤ 1000 * D * S * I.card := hF
        _ = 1250 * D * S * (4 / 5 * I.card) := by ring
        _ ≤ _ := this
    rw [hE, div_le_iff₀ hC', hcp]
    calc _ ≤ δ ^ p * X := hsum
      _ ≤ δ ^ p * (K ^ p * S * C.card) :=
          mul_le_mul_of_nonneg_left (hXb.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hDK hS) hC'.le)) (Real.rpow_nonneg hδ0.le _)
      _ = _ := by ring
  -- Minkowski
  have hmink : (∑ z ∈ C, vecNorm (matVecMul (B z) ζ₀) ^ p) ^ (1 / p) ≤
      (∑ z ∈ C, vecNorm (matVecMul (B z) ζ) ^ p) ^ (1 / p) +
        (∑ z ∈ C, vecNorm (matVecMul (B z) (ζ₀ - ζ)) ^ p) ^ (1 / p) := by
    refine le_trans (Real.rpow_le_rpow
      (Finset.sum_nonneg fun z _ ↦ Real.rpow_nonneg (hnn _ _) _)
      (Finset.sum_le_sum fun z _ ↦ Real.rpow_le_rpow (hnn _ _) ?_ hp0.le) (by positivity))
      (Real.Lp_add_le_of_nonneg C hp (fun z _ ↦ hnn _ _) fun z _ ↦ hnn _ _)
    have : matVecMul (B z) ζ₀ = matVecMul (B z) ζ + matVecMul (B z) (ζ₀ - ζ) := by
      change (B z).mulVec ζ₀ = (B z).mulVec ζ + (B z).mulVec (ζ₀ - ζ)
      rw [← Matrix.mulVec_add, add_sub_cancel]
    rw [this]
    exact TwoLevel.chain_vecNorm_add_le _ _
  have hroot : (∑ z ∈ C, vecNorm (matVecMul (B z) ζ₀) ^ p / C.card) ^ (1 / p) ≤
      Y ^ (1 / p) + E ^ (1 / p) := by
    rw [← Finset.sum_div, hY, hE,
      Real.div_rpow (Finset.sum_nonneg fun z _ ↦ Real.rpow_nonneg (hnn _ _) _) hC'.le,
      Real.div_rpow (Finset.sum_nonneg fun z _ ↦ Real.rpow_nonneg (hnn _ _) _) hC'.le,
      Real.div_rpow (Finset.sum_nonneg fun z _ ↦ Real.rpow_nonneg (hnn _ _) _) hC'.le, ← add_div]
    exact div_le_div_of_nonneg_right hmink (by positivity)
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x ^ p * S) ^ (1 / p) = x * S ^ (1 / p) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hx _) hS, ← Real.rpow_mul hx, mul_one_div_cancel hp0.ne',
      Real.rpow_one]
  have h2 : 2 * c * S ^ (1 / p) ≤
      (∑ z ∈ C, vecNorm (matVecMul (B z) ζ₀) ^ p / C.card) ^ (1 / p) := by
    rw [← hpow (2 * c) (by positivity), ← Finset.sum_div]
    exact Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg (by positivity) _) hS) h0 (by positivity)
  have hE' : E ^ (1 / p) ≤ c * S ^ (1 / p) := by
    rw [← hpow c hc.le]
    exact Real.rpow_le_rpow hE0 hEb (by positivity)
  have hfin : c * S ^ (1 / p) ≤ Y ^ (1 / p) := by linarith only [hroot, h2, hE']
  rw [← hpow c hc.le] at hfin
  exact (Real.rpow_le_rpow_iff (mul_nonneg (Real.rpow_nonneg hc.le _) hS) hY0
    (by positivity)).1 hfin

private theorem qiwinlowA_quadratic_net_loss {p : ℝ} (hd0 : 0 < (d : ℝ)) (hp : 2 ≤ p) :
    1250 * (d : ℝ) ^ (p / 2) ≤ (36 * Real.sqrt d) ^ p := by
  have hs := Real.sqrt_pos.2 hd0
  have h36 : (1250 : ℝ) ≤ 36 ^ p := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp)
    norm_num
  rw [Real.mul_rpow (by norm_num) hs.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hd0.le,
    one_div_mul_eq_div]
  exact mul_le_mul_of_nonneg_right h36 (Real.rpow_nonneg hd0.le _)

/-- The deterministic part of Step 1: off the event `B_0`, i.e. if the average of `|𝔹|_F^p` over the
cells of `I` is at most `1000 d^{p/2} S`, the lower bound on the net with the constant `2c` gives
the lower bound for every unit slope with the constant `c`. -/
theorem qiwinlowA_pointwise {C I : Finset (Fin d → ℤ)} (hCI : C ⊆ I)
    (hcard : 4 / 5 * (I.card : ℝ) ≤ C.card) (hC : 0 < C.card) (B : (Fin d → ℤ) → Mat d)
    {p c S : ℝ} (hp : 2 ≤ p) (hc : 0 < c) (hS : 0 ≤ S)
    (hF : (∑ z ∈ I, matrixFrobeniusNorm (B z) ^ p) / I.card ≤ 1000 * (d : ℝ) ^ (p / 2) * S)
    {ζ ζ₀ : Vec d} (hζ : vecNorm (ζ - ζ₀) ≤ c / (36 * Real.sqrt d))
    (h0 : (2 * c) ^ p * S ≤ (∑ z ∈ C, vecNorm (matVecMul (B z) ζ₀) ^ p) / C.card)
    (hd : 0 < d) :
    c ^ p * S ≤ (∑ z ∈ C, vecNorm (matVecMul (B z) ζ) ^ p) / C.card := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  have hK : 0 < 36 * Real.sqrt d := mul_pos (by norm_num) hs
  have hDK := qiwinlowA_quadratic_net_loss hd0 hp
  exact qiwinlowA_pointwise_of_loss hCI hcard hC B (one_le_two.trans hp) hc hS
    (Real.rpow_nonneg hd0.le _) hK hDK hF hζ h0

private theorem qiwinlowA_reduce_to_net_of_loss (d : ℕ) (hd : 2 ≤ d)
    (M : ABKModel d) (n l : ℤ) (hnl : n + 5 ≤ l) (p : ℝ) (hp : 1 ≤ p)
    (e' : Vec d) (uJ : Fin d → ℤ) (c : ℝ) (hc : 0 < c)
    {D K : ℝ} (hD : 0 < D) (hK : 0 < K) (hDK : 1250 * D ≤ K ^ p)
    (N : Finset (Vec d))
    (hN : ∀ ζ : Vec d, vecNorm ζ = 1 → ∃ ζ₀ ∈ N, vecNorm (ζ - ζ₀) ≤ c / K) :
    haveI := neZero_of_model M
    let S := structureFn M e' p (l + 2) n (by omega)
    (ENNReal.ofReal D⁻¹ *
      (∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (l + 2 - 2)) fun y ↦
        matrixFrobeniusNorm (cellMatrix M.nu_pos (show n + 2 ≤ l + 2 by omega)
          (z := 0) (z' := y) (by simpa only [sub_zero] using y.2) ω) ^ p) ∂M.P.toMeasure) ≤ S) →
    let Y (ω : ℤ → ShellField d) (ζ : Vec d) :=
      lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p (lowFarRegion l 0 uJ) ω ζ
    M.P.toMeasure {ω | ¬∀ ζ, vecNorm ζ = 1 → ENNReal.ofReal (c ^ p) * S ≤ ENNReal.ofReal (Y ω ζ)} ≤
      ENNReal.ofReal (1 / 1000) +
        ∑ ζ₀ ∈ N,
          M.P.toMeasure {ω | ¬ENNReal.ofReal ((2 * c) ^ p) * S ≤ ENNReal.ofReal (Y ω ζ₀)} := by
  classical
  have := neZero_of_model M
  intro S hdir Y
  have hp0 : 0 < p := by linarith
  have hd0 : 0 < d := by omega
  rcases eq_or_ne S 0 with hS0 | hS0
  · simp [hS0]
  rcases eq_or_ne S ⊤ with hStop | hStop
  · obtain ⟨ζ₀, hζ₀, -⟩ := hN (WithLp.ofLp (EuclideanSpace.single ⟨0, hd0⟩ (1 : ℝ))) (by
      change ‖EuclideanSpace.single (⟨0, hd0⟩ : Fin d) (1 : ℝ)‖ = 1
      simp)
    have huniv : {ω | ¬ENNReal.ofReal ((2 * c) ^ p) * S ≤ ENNReal.ofReal (Y ω ζ₀)} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω ↦ ?_
      have h : ENNReal.ofReal ((2 * c) ^ p) ≠ 0 :=
        (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by positivity) _)).ne'
      simp [hStop, ENNReal.mul_top h]
    refine (measure_mono (Set.subset_univ _)).trans (le_add_left ?_)
    rw [← huniv]
    exact Finset.single_le_sum (f := fun ζ₀ ↦ M.P.toMeasure
      {ω | ¬ENNReal.ofReal ((2 * c) ^ p) * S ≤ ENNReal.ofReal (Y ω ζ₀)})
      (fun _ _ ↦ zero_le) hζ₀
  set s := S.toReal with hs
  have hs0 : 0 < s := ENNReal.toReal_pos hS0 hStop
  have hSs : S = ENNReal.ofReal s := (ENNReal.ofReal_toReal hStop).symm
  have hm : n + 2 ≤ l + 2 := by omega
  -- the cells
  set I := cellIndex d n (l + 2 - 2) with hI
  have hIfin : I.Finite := Weighted.finite_cellIndex_window (show n ≤ l + 2 - 2 by omega)
  set C := {y : Fin d → ℤ | latticePt n y ∈ lowFarRegion l 0 uJ} with hCdef
  have h00 : latticePt l (0 : Fin d → ℤ) = 0 := by
    ext i
    simp [latticePt]
  have hIl : I = cellIndex d n l := by rw [hI, add_sub_cancel_right]
  have hIeq : I = lowCellsOf n l 0 := by
    rw [hIl]
    ext z
    rw [lowCellsOf, Set.mem_ofPred_eq, h00, cube, Set.mem_vadd_set_iff_neg_vadd_mem, neg_zero,
      vadd_eq_add, zero_add]
    rfl
  have hCI : C ⊆ I := by
    rw [hCdef, qiwinlowA_farCells, hIeq]
    exact Set.iUnion₂_subset fun u hu y hy ↦ qiwinlowA_farCube_subset hu hy
  have hCfin : C.Finite := hIfin.subset hCI
  have hCcard : 4 / 5 * (I.ncard : ℝ) ≤ C.ncard := by
    rw [hIl]
    exact qiwinlowA_farCells_card hd (show n ≤ l - 5 by omega) 0 uJ
  have hC0 : 0 < C.ncard := by
    have h : (0 : ℝ) < I.ncard := by
      rw [hIeq]
      exact_mod_cast lowCellsOf_ncard_pos (show n ≤ l by omega) (0 : Fin d → ℤ)
    have : (0 : ℝ) < C.ncard := lt_of_lt_of_le (mul_pos (by norm_num) h) hCcard
    exact_mod_cast this
  -- the cell matrices
  set B : (Fin d → ℤ) → (ℤ → ShellField d) → Mat d := fun z ω ↦
    cubeMatrix M.nu_pos (l + 2) (latticePt l 0) (cube (latticePt n z) n) ω with hB
  have hfm : Measurable fun A : Mat d ↦ matrixFrobeniusNorm A ^ p := by
    refine (Real.continuous_rpow_const hp0.le).measurable.comp ?_
    unfold matrixFrobeniusNorm matrixFrobeniusNormSq
    fun_prop
  set A : (ℤ → ShellField d) → ℝ := fun ω ↦ cellAvg I fun y ↦ matrixFrobeniusNorm
    (cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simpa only [sub_zero] using y.2) ω) ^ p with hA
  have hAm : Measurable fun ω ↦ ENNReal.ofReal (A ω) :=
    exconv_measurable_cellAvg M hm hfm
  have hAsum (ω : ℤ → ShellField d) :
      A ω = (∑ z ∈ hIfin.toFinset, matrixFrobeniusNorm (B z ω) ^ p) / I.ncard := by
    have hy (y : I) : y.1 - 0 ∈ I := by simpa only [sub_zero] using y.2
    have h (y : I) : cellMatrix M.nu_pos hm (z := 0) (z' := y.1) (hy y) ω = B y.1 ω := by
      have h0 : latticePt n (0 : Fin d → ℤ) = latticePt l 0 := by
        ext i
        simp [latticePt]
      simp only [hB]
      rw [← h0, cubeMatrix_eq_cellMatrix M.nu_pos hm (hy y)]
    simp only [hA, h]
    rw [cellAvg, finsum_set_coe_eq_finsum_mem (f := fun z ↦ matrixFrobeniusNorm (B z ω) ^ p) I,
      Nat.card_coe_set_eq, finsum_mem_eq_finite_toFinset_sum _ hIfin]
  have hZ : ∫⁻ ω, ENNReal.ofReal (A ω) ∂M.P.toMeasure ≤ ENNReal.ofReal D * S := by
    change ENNReal.ofReal D⁻¹ * (∫⁻ ω, ENNReal.ofReal (A ω) ∂M.P.toMeasure) ≤ S at hdir
    refine le_trans (le_of_eq ?_) (mul_le_mul_right hdir _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hD.le, mul_inv_cancel₀ hD.ne',
      ENNReal.ofReal_one, one_mul]
  set T := 1000 * D * s with hT
  have hT0 : 0 < T := by positivity
  have hB0 : M.P.toMeasure {ω | ENNReal.ofReal T ≤ ENNReal.ofReal (A ω)} ≤
      ENNReal.ofReal (1 / 1000) := by
    refine (meas_ge_le_lintegral_div hAm.aemeasurable (ENNReal.ofReal_pos.2 hT0).ne'
      ENNReal.ofReal_ne_top).trans (ENNReal.div_le_of_le_mul (hZ.trans (le_of_eq ?_)))
    rw [hSs, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hT]
    ring_nf
  have hsub : {ω | ¬∀ ζ, vecNorm ζ = 1 → ENNReal.ofReal (c ^ p) * S ≤ ENNReal.ofReal (Y ω ζ)} ⊆
      {ω | ENNReal.ofReal T ≤ ENNReal.ofReal (A ω)} ∪
        ⋃ ζ₀ ∈ N, {ω | ¬ENNReal.ofReal ((2 * c) ^ p) * S ≤ ENNReal.ofReal (Y ω ζ₀)} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
      not_not] at hcon
    obtain ⟨hAω, hnet⟩ := hcon
    refine hω fun ζ hζ ↦ ?_
    obtain ⟨ζ₀, hζ₀, hclose⟩ := hN ζ hζ
    have hY (ζ : Vec d) : Y ω ζ =
        (∑ z ∈ hCfin.toFinset, vecNorm (matVecMul (B z ω) ζ) ^ p) / hCfin.toFinset.card := by
      change (cellAvg C fun z ↦ vecNorm (matVecMul (B z ω) ζ) ^ p) = _
      rw [cellAvg, finsum_set_coe_eq_finsum_mem (f := fun z ↦ vecNorm (matVecMul (B z ω) ζ) ^ p) C,
        Nat.card_coe_set_eq, finsum_mem_eq_finite_toFinset_sum _ hCfin,
        Set.ncard_eq_toFinset_card _ hCfin]
    have hY0 (ζ : Vec d) : 0 ≤ Y ω ζ := by
      rw [hY]
      exact div_nonneg (Finset.sum_nonneg fun z _ ↦
        Real.rpow_nonneg (Book.Ch02.vecNorm_nonneg _) _) (Nat.cast_nonneg _)
    have key (x : ℝ) (hx : 0 ≤ x) (ζ : Vec d) :
        ENNReal.ofReal (x ^ p) * S ≤ ENNReal.ofReal (Y ω ζ) ↔ x ^ p * s ≤ Y ω ζ := by
      rw [hSs, ← ENNReal.ofReal_mul (Real.rpow_nonneg hx _), ENNReal.ofReal_le_ofReal_iff (hY0 ζ)]
    rw [key c hc.le, hY]
    have h0 := (key (2 * c) (by positivity) ζ₀).1 (hnet ζ₀ hζ₀)
    rw [hY] at h0
    refine qiwinlowA_pointwise_of_loss (I := hIfin.toFinset) (Set.Finite.toFinset_subset_toFinset.2 hCI)
      ?_ (by rwa [← Set.ncard_eq_toFinset_card _ hCfin]) (fun z ↦ B z ω) hp hc hs0.le hD.le hK hDK ?_
      hclose h0
    · rw [← Set.ncard_eq_toFinset_card _ hCfin, ← Set.ncard_eq_toFinset_card _ hIfin]
      exact hCcard
    · rw [← Set.ncard_eq_toFinset_card _ hIfin, ← hAsum]
      exact le_of_lt (lt_of_not_ge fun h ↦ hAω (ENNReal.ofReal_le_ofReal h))
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add hB0 (measure_biUnion_finset_le _ _)))

/-- **Proposition 6.3 Step 1** (`04-window.tex:73`): the reduction of the lower bound for every unit
slope to the slopes of a net. Here `Y^far(ζ)` is `lowCellMoment` for the window `□_{l+2}` and the
far cells of `□_l`, `𝒮_p = structureFn M e' p (l+2) n`, and `c` is the paper's `c_win`. -/
theorem qiwinlowA_reduce_to_net (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hRot : IsRotationInvariant M) (n l : ℤ) (hnl : n + 5 ≤ l) (p : ℝ) (hp : 2 ≤ p)
    (e' : Vec d) (he : vecNorm e' = 1) (uJ : Fin d → ℤ) (c : ℝ) (hc : 0 < c)
    (N : Finset (Vec d))
    (hN : ∀ ζ : Vec d, vecNorm ζ = 1 → ∃ ζ₀ ∈ N, vecNorm (ζ - ζ₀) ≤ c / (36 * Real.sqrt d)) :
    haveI := neZero_of_model M
    let S := structureFn M e' p (l + 2) n (by omega)
    let Y (ω : ℤ → ShellField d) (ζ : Vec d) :=
      lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p (lowFarRegion l 0 uJ) ω ζ
    M.P.toMeasure {ω | ¬∀ ζ, vecNorm ζ = 1 → ENNReal.ofReal (c ^ p) * S ≤ ENNReal.ofReal (Y ω ζ)} ≤
      ENNReal.ofReal (1 / 1000) +
        ∑ ζ₀ ∈ N,
          M.P.toMeasure {ω | ¬ENNReal.ofReal ((2 * c) ^ p) * S ≤ ENNReal.ofReal (Y ω ζ₀)} := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hs := Real.sqrt_pos.2 hd0
  have hDK := qiwinlowA_quadratic_net_loss hd0 hp
  refine qiwinlowA_reduce_to_net_of_loss d hd M n l hnl p (one_le_two.trans hp) e' uJ c hc
    (Real.rpow_pos_of_pos hd0 _) (mul_pos (by norm_num) hs) hDK N hN ?_
  rw [← Real.rpow_neg hd0.le, ← neg_div]
  exact (columns_signedPerm_moment_bounds hd hcstar M hM hRot (by omega) hp e' he).2.2.1

/-- Subquadratic slope-net reduction with the Frobenius loss `d`. -/
theorem qiwinlowA_reduce_to_net_le_two (d : ℕ) (hd : 2 ≤ d) (cstar γ : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hRot : IsRotationInvariant M) (n l : ℤ) (hnl : n + 5 ≤ l) (p : ℝ) (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (e' : Vec d) (he : vecNorm e' = 1) (uJ : Fin d → ℤ) (c : ℝ) (hc : 0 < c)
    (N : Finset (Vec d))
    (hN : ∀ ζ : Vec d, vecNorm ζ = 1 → ∃ ζ₀ ∈ N, vecNorm (ζ - ζ₀) ≤ c / (1250 * (d : ℝ) ^ 2)) :
    haveI := neZero_of_model M
    let S := structureFn M e' p (l + 2) n (by omega)
    let Y (ω : ℤ → ShellField d) (ζ : Vec d) :=
      lowCellMoment M.nu_pos (l + 2) (latticePt l 0) n p (lowFarRegion l 0 uJ) ω ζ
    M.P.toMeasure {ω | ¬∀ ζ, vecNorm ζ = 1 → ENNReal.ofReal (c ^ p) * S ≤ ENNReal.ofReal (Y ω ζ)} ≤
      ENNReal.ofReal (1 / 1000) +
        ∑ ζ₀ ∈ N,
          M.P.toMeasure {ω | ¬ENNReal.ofReal ((2 * c) ^ p) * S ≤ ENNReal.ofReal (Y ω ζ₀)} := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hK : 0 < 1250 * (d : ℝ) ^ 2 := by positivity
  have hD : 1 ≤ 1250 * (d : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd1)
  have hDK : 1250 * (d : ℝ) ≤ (1250 * (d : ℝ) ^ 2) ^ p :=
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hd1 (by norm_num)) (by norm_num)).trans
      ((Real.rpow_one _).ge.trans (Real.rpow_le_rpow_of_exponent_le hD hp))
  refine qiwinlowA_reduce_to_net_of_loss d hd M n l hnl p hp e' uJ c hc hd0 hK hDK N hN ?_
  exact (columns_signedPerm_moment_bounds_le_two hd hcstar M hM hRot (by omega) hp hp₂ e' he).2.2.1

end QuenchedIntermittency
