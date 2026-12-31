module

public import MatrixChaos.Common.Ito.Exist.Grid
public import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Law.Convergence

/-! # The fine-grid partial products converge to the Euler limit

`sections/06-pf-brownian.tex:19` (Step 2): the `L²` limit does not depend on the partitions. Here
the partial products `Π_j` over the `j 2^m`-step grid of `[0, s_j]` converge, as `m → ∞`, to any
`L²` limit `Y(s_j)` of the dyadic products over `[0, s_j]`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- An `L²` limit may be replaced by an almost surely equal random matrix. -/
theorem tendstoInL2_congr_limit {ι : Type*} {l : Filter ι} {A : ι → Ω → Matrix (Fin d) (Fin d) ℝ}
    {L L' : Ω → Matrix (Fin d) (Fin d) ℝ} (h : TendstoInL2 P A l L) (he : L =ᵐ[P] L') :
    TendstoInL2 P A l L' := by
  have hij (i j : Fin d) : (fun ω => L ω i j) =ᵐ[P] fun ω => L' ω i j :=
    he.mono fun ω hω => congrFun (congrFun hω i) j
  refine ⟨fun i j => (h.1 i j).ae_eq (hij i j), fun i j => (h.2 i j).congr fun n => ?_⟩
  exact eLpNorm_congr_ae ((hij i j).mono fun ω hω => by simp only [hω])

variable {Λ : ℝ≥0} {C₀ : ℝ} {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ} {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- **Partition independence**: the fine-grid partial products converge to `Y (s_j)`. -/
theorem tendstoInL2_itoProd (h : IsEulerDriver P Λ C₀ B Sig)
    (hY : ∀ s ≤ Λ, TendstoInL2 P (fun n : ℕ => eulerProd B (uniformPartition s (2 ^ n))) atTop (Y s))
    {t : ℝ≥0} (ht : t ≤ Λ) {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : j ≤ N) :
    TendstoInL2 P (fun m : ℕ => itoProd B t N (2 ^ m) j) atTop (Y (itoTime t N j)) := by
  have := h.isProbabilityMeasure
  have hsΛ : itoTime t N j ≤ Λ := (itoTime_le hN hj).trans ht
  rcases eq_or_ne (itoTime t N j) 0 with hs0 | hs0
  · have : (fun m : ℕ => itoProd B t N (2 ^ m) j) =
        fun n : ℕ => eulerProd B (uniformPartition (itoTime t N j) (2 ^ n)) := by
      funext m ω
      simp [itoProd, hs0]
    rw [this]
    exact hY _ hsΛ
  have hpos : 0 < itoTime t N j := pos_iff_ne_zero.2 hs0
  have hj0 : j ≠ 0 := by
    rintro rfl
    simp [itoTime] at hs0
  obtain ⟨L, -, hL⟩ := (h.mono hsΛ).exists_limit
  have hN2 : Tendsto (fun m : ℕ => 2 ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hdy := hL atTop (fun n : ℕ => uniformPartition (itoTime t N j) (2 ^ n))
    (.of_forall fun n => isPartition_uniformPartition hpos (by positivity))
    (EulerL2.tendsto_mesh_uniformPartition hN2 _)
  have hfine := hL atTop (fun m : ℕ => uniformPartition (itoTime t N j) (j * 2 ^ m))
    (.of_forall fun m => isPartition_uniformPartition hpos (by positivity))
    (EulerL2.tendsto_mesh_uniformPartition
      ((tendsto_id.const_mul_atTop' (Nat.pos_of_ne_zero hj0)).comp hN2) _)
  exact tendstoInL2_congr_limit hfine (hdy.ae_eq (hY _ hsΛ))

/-- One subsequence of fine grids along which all the partial products `Π_0, …, Π_N` converge
almost surely to the Euler limits `Y (s_j)`. -/
theorem exists_ae_tendsto_itoProd (h : IsEulerDriver P Λ C₀ B Sig)
    (hY : ∀ s ≤ Λ, TendstoInL2 P (fun n : ℕ => eulerProd B (uniformPartition s (2 ^ n))) atTop (Y s))
    {t : ℝ≥0} (ht : t ≤ Λ) {N : ℕ} (hN : 0 < N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ j ≤ N,
      Tendsto (fun m => itoProd B t N (2 ^ φ m) j ω) atTop (𝓝 (Y (itoTime t N j) ω)) := by
  have hpi : TendstoInMeasure P (fun (m : ℕ) ω (j : Fin (N + 1)) =>
      Matrix.of.symm (itoProd B t N (2 ^ m) j ω) : ℕ → Ω → Fin (N + 1) → Fin d → Fin d → ℝ)
      atTop (fun ω j => Matrix.of.symm (Y (itoTime t N j) ω)) :=
    tendstoInMeasure_pi fun j =>
      (tendstoInL2_itoProd h hY ht hN (Nat.lt_succ_iff.1 j.2)).tendstoInMeasure
  obtain ⟨φ, hφ, hae⟩ := hpi.exists_seq_tendsto_ae
  refine ⟨φ, hφ, hae.mono fun ω hω j hj => ?_⟩
  exact tendsto_pi_nhds.1 hω ⟨j, Nat.lt_succ_of_le hj⟩

end MatrixChaos
