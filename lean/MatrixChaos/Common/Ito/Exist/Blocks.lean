module

public import MatrixChaos.Common.Ito.Exist.Grid
public import MatrixChaos.Common.Euler.L2.Block
public import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Euler.Defs.Driver

/-! # Measurability and energy of the grid objects

`sections/06-pf-brownian.tex:19` (Step 2): the partial products and the increments up to `s_j` are
functions of the past at `s_j`, the block product and increment over `[s_j, s_{j+1}]` are functions
of the future after `s_j`, which is independent of the past; the energy of the partial products and
of the centred remainder `Q_j - 1 - ΔB_j` come from `block_estimates`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- The increment of the driver over the block `[s_j, s_{j+1}]`. -/
@[expose] noncomputable def itoInc (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (t : ℝ≥0) (N j : ℕ)
    (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  B (itoTime t N (j + 1)) ω - B (itoTime t N j) ω

/-- The `σ`-algebra of the past `(B u - B 0)_{u ≤ s}`. -/
@[expose] def itoPast (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (s : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (u : Set.Iic s) => B u ω - B 0 ω) inferInstance

/-- The `σ`-algebra of the future `(B v - B s)_{s ≤ v ≤ Λ}`. -/
@[expose] def itoFuture (B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (Λ s : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (v : Set.Icc s Λ) => B v ω - B s ω) inferInstance

theorem itoTime_mono {t : ℝ≥0} {N i j : ℕ} (hij : i ≤ j) : itoTime t N i ≤ itoTime t N j := by
  simp only [itoTime]
  gcongr

theorem itoTime_succ {t : ℝ≥0} {N : ℕ} (j : ℕ) : itoTime t N (j + 1) = itoTime t N j + t / N := by
  simp only [itoTime]
  push_cast
  rw [add_mul, add_div, one_mul]

private theorem le_of_mem_uniformPartition {T x : ℝ≥0} {M : ℕ} (hx : x ∈ uniformPartition T M) :
    x ≤ T := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  rcases eq_or_ne M 0 with rfl | hM
  · simp
  · have hi' : i ≤ M := Nat.lt_succ_iff.1 (List.mem_range.1 hi)
    have : 0 < (M : ℝ≥0) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
    rw [div_le_iff₀ this, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hi') zero_le

theorem itoInc_eq (t : ℝ≥0) (N j : ℕ) (ω : Ω) :
    itoInc B t N j ω = eulerProd B [itoTime t N j, itoTime t N (j + 1)] ω - 1 := by
  simp [itoInc]

theorem measurable_itoProd_past (t : ℝ≥0) (N K j : ℕ) {s : ℝ≥0} (hs : itoTime t N j ≤ s) :
    Measurable[itoPast B s] (itoProd B t N K j) :=
  measurable_eulerProd_past fun _ hx => (le_of_mem_uniformPartition hx).trans hs

theorem measurable_itoBlock_past (t : ℝ≥0) (N K j : ℕ) {s : ℝ≥0}
    (hs : itoTime t N (j + 1) ≤ s) : Measurable[itoPast B s] (itoBlock B t N K j) := by
  refine measurable_eulerProd_past fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rw [itoTime_succ] at hs
  exact (add_le_add_right (le_of_mem_uniformPartition hy) _).trans hs

theorem measurable_itoInc_past (t : ℝ≥0) (N j : ℕ) {s : ℝ≥0} (hs : itoTime t N (j + 1) ≤ s) : Measurable[itoPast B s] (itoInc B t N j) := by
  have hle : itoTime t N j ≤ itoTime t N (j + 1) := by
    rw [itoTime_succ]; exact le_self_add
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have hm : Measurable[itoPast B s] (eulerProd B [itoTime t N j, itoTime t N (j + 1)]) :=
    measurable_eulerProd_past fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      exacts [hle.trans hs, hs]
  have := hm.sub_const 1
  simpa only [← funext (itoInc_eq (B := B) t N j)] using this

theorem measurable_itoBlock_future {Λ : ℝ≥0} (t : ℝ≥0) (N K j : ℕ) (ht : t ≤ Λ) (hj : j < N) :
    Measurable[itoFuture B Λ (itoTime t N j)] (itoBlock B t N K j) := by
  refine measurable_eulerProd_future fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  refine ⟨le_self_add, ?_⟩
  have := le_of_mem_uniformPartition hy
  have h2 : itoTime t N j + y ≤ itoTime t N (j + 1) := by
    rw [itoTime_succ]; exact add_le_add_right this _
  exact h2.trans ((itoTime_le (Nat.pos_of_ne_zero (by omega)) hj).trans ht)

theorem measurable_itoInc_future {Λ : ℝ≥0} (t : ℝ≥0) (N j : ℕ) (ht : t ≤ Λ) (hj : j < N) :
    Measurable[itoFuture B Λ (itoTime t N j)] (itoInc B t N j) := by
  have hN : 0 < N := by omega
  have hle : itoTime t N j ≤ itoTime t N (j + 1) := by
    rw [itoTime_succ]; exact le_self_add
  have hb : itoTime t N (j + 1) ≤ Λ := (itoTime_le hN hj.succ_le).trans ht
  exact EulerL2.measurable_increment_future hle hb

section Energy

open MatrixChaos.EulerL2

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {Λ : ℝ≥0} {C₀ : ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- The block product is square integrable, and `Q_j - 1 - ΔB_j` is centred with energy at most
`d k² e^{kΛ} (t/N)²`, uniformly in the refinement `K`. -/
theorem itoBlock_estimates [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig) {t : ℝ≥0}
    (ht : 0 < t) (htΛ : t ≤ Λ) {N K : ℕ} (hN : 0 < N) (hK : 0 < K) {j : ℕ} (hj : j < N) :
    (∀ a b, MemLp (fun ω => itoBlock B t N K j ω a b) 2 P) ∧
      (∀ a b, MemLp (fun ω => (itoBlock B t N K j ω - 1 - itoInc B t N j ω) a b) 2 P) ∧
      (∀ a b, ∫ ω, (itoBlock B t N K j ω - 1 - itoInc B t N j ω) a b ∂P = 0) ∧
      energy P (fun ω => itoBlock B t N K j ω - 1 - itoInc B t N j ω) ≤
        (d * varianceRate d C₀ ^ 2 * Real.exp (varianceRate d C₀ * Λ)) * ((t / N : ℝ≥0) : ℝ) ^ 2 := by
  have hδ : 0 < t / N := div_pos ht (Nat.cast_pos.2 hN)
  have ha : itoTime t N j + t / N ≤ Λ := by
    rw [← itoTime_succ]
    exact (itoTime_le hN hj.succ_le).trans htΛ
  obtain ⟨hQ, -, -, hR, hER⟩ := block_estimates h ha (isPartition_uniformPartition hδ hK)
  rw [← itoBlock_eq] at hQ hR hER
  simp only [itoInc, itoTime_succ]
  refine ⟨hQ, fun a b => ?_, hR, hER⟩
  have h1 := h.memLp_increment (a := itoTime t N j) (b := itoTime t N j + t / N)
    ((le_self_add).trans ha) ha a b (p := 2) ENNReal.ofNat_ne_top
  simp only [Matrix.sub_apply] at h1 ⊢
  exact ((hQ a b).sub (memLp_const ((1 : Matrix (Fin d) (Fin d) ℝ) a b))).sub h1

/-- The partial products are square integrable with energy at most `d e^{kΛ}`. -/
theorem itoProd_estimates [IsProbabilityMeasure P] (h : IsEulerDriver P Λ C₀ B Sig) {t : ℝ≥0}
    (ht : 0 < t) (htΛ : t ≤ Λ) {N K : ℕ} (hN : 0 < N) (hK : 0 < K) {j : ℕ} (hj : j ≤ N) :
    (∀ a b, MemLp (fun ω => itoProd B t N K j ω a b) 2 P) ∧
      energy P (itoProd B t N K j) ≤ d * Real.exp (varianceRate d C₀ * Λ) := by
  have hk := varianceRate_nonneg (d := d) (C₀ := C₀)
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [itoProd_zero]
    refine ⟨fun a b => memLp_const _, ?_⟩
    simp only [energy, integral_const, probReal_univ, smul_eq_mul, one_mul, frobNorm_one_eq]
    rw [Real.sq_sqrt (Nat.cast_nonneg d)]
    exact le_mul_of_one_le_right (Nat.cast_nonneg d) (Real.one_le_exp (by positivity))
  have hs : 0 < itoTime t N j := by
    simp only [itoTime]
    exact div_pos (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hj0)) ht) (Nat.cast_pos.2 hN)
  have hsΛ : itoTime t N j ≤ Λ := (itoTime_le hN hj).trans htΛ
  have := block_estimates h (a := 0) (t := itoTime t N j) (by simpa using hsΛ)
    (isPartition_uniformPartition hs (by positivity : 0 < j * K))
  simp only [zero_add] at this
  obtain ⟨hQ, hE, -⟩ := this
  refine ⟨hQ, hE.trans ?_⟩
  gcongr

end Energy

end MatrixChaos
