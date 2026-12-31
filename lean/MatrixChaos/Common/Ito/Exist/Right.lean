module

public import MatrixChaos.Common.Ito.Exist.Half
public import MatrixChaos.Frozen.Defs.eulerProductRight
import MatrixChaos.Common.Euler.Defs.Product
import MatrixChaos.Common.Ito.Sum.Algebra
import MatrixChaos.Process.Exist.Drivers

/-! # Existence for the right products, by transposition

`sections/06-pf-brownian.tex:25` (Step 3: transposition turns `dF = F dG` into `dFᵗ = dGᵗ Fᵗ`). The Euler
limit `Y` of the products `(1 + Δ_0) ⋯ (1 + Δ_{N-1})` of `B` is the transpose of the Euler limit of the left
products of `Bᵗ`, and `stochSum θ B Zl 1 = (stochSum θ Bᵗ 1 Zlᵗ)ᵗ`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Λ : ℝ≥0} {C₀ : ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ} {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- The right Euler products of `B` converge to `Y` iff the left products of `Bᵗ` converge to `Yᵗ`. -/
theorem itoEx_tendstoInL2_transpose
    (hY : ∀ s ≤ Λ, TendstoInL2 P (fun n : ℕ => eulerProductRight B s (2 ^ n)) atTop (Y s)) :
    ∀ s ≤ Λ, TendstoInL2 P (fun n : ℕ => eulerProd (fun t ω => (B t ω)ᵀ)
      (uniformPartition s (2 ^ n))) atTop (fun ω => (Y s ω)ᵀ) := by
  intro s hs
  have h := hY s hs
  refine ⟨fun i j => h.1 j i, fun i j => ?_⟩
  have e (n : ℕ) (ω : Ω) : eulerProd (fun t ω => (B t ω)ᵀ) (uniformPartition s (2 ^ n)) ω =
      (eulerProductRight B s (2 ^ n) ω)ᵀ := by
    rw [transpose_eulerProductRight, eulerProduct_eq_eulerProd]
    simp only [one_smul]
  simpa only [e, transpose_apply] using h.2 j i

/-- **Existence for the Itô equation (right products).** The dyadic Itô sums `∑ Y(s_j) ΔB_j` of any
version `Y` of the `L²` limit of the products `(1 + Δ_0) ⋯ (1 + Δ_{N-1})` converge in probability to
`Y_t - 1`. -/
theorem tendstoInMeasure_stochSum_zero_right (h : IsEulerDriver P Λ C₀ B Sig)
    (hY : ∀ s ≤ Λ, TendstoInL2 P (fun n : ℕ => eulerProductRight B s (2 ^ n)) atTop (Y s))
    {t : ℝ≥0} (ht : t ≤ Λ) (i j : Fin d) :
    TendstoInMeasure P (fun n ω => stochSum 0 B Y (fun _ _ => 1) 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Y t ω - 1) i j) := by
  have := tendstoInMeasure_stochSum_zero_left h.transpose (itoEx_tendstoInL2_transpose hY) ht j i
  have e (n : ℕ) (ω : Ω) : stochSum 0 B Y (fun _ _ => 1) 0 t (2 ^ n) ω i j =
      stochSum 0 (fun t ω => (B t ω)ᵀ) (fun _ _ => 1) (fun s ω => (Y s ω)ᵀ) 0 t (2 ^ n) ω j i := by
    have := congrFun (congrFun (stochSum_transpose 0 B Y (fun _ _ => 1) 0 t (2 ^ n) ω) j) i
    simpa only [transpose_apply, transpose_one] using this
  have et : (fun ω => (Y t ω - 1) i j) = fun ω => ((Y t ω)ᵀ - 1) j i := by
    funext ω
    simp [Matrix.sub_apply, Matrix.one_apply, eq_comm]
  rw [et]
  simpa only [e] using this

/-- **Existence for the Stratonovich equation (right products).** If `E[Δ Δ] = (b - a) hh · 1` for
the increments of `B`, the dyadic Stratonovich sums of `Z_s = e^{hh s/2} Y_s` against `ΔB` converge in
probability to `Z_t - 1`. -/
theorem tendstoInMeasure_stochSum_half_right (h : IsEulerDriver P Λ C₀ B Sig) {hh : ℝ}
    (hΔ : ∀ a b : ℝ≥0, a ≤ b → b ≤ Λ → ∀ i k,
      ∫ ω, ((B b ω - B a ω) * (B b ω - B a ω)) i k ∂P =
        ((b : ℝ) - a) * (hh * (1 : Matrix (Fin d) (Fin d) ℝ) i k))
    (hY : ∀ s ≤ Λ, TendstoInL2 P (fun n : ℕ => eulerProductRight B s (2 ^ n)) atTop (Y s))
    {t : ℝ≥0} (ht : t ≤ Λ) (i j : Fin d) :
    TendstoInMeasure P (fun n ω => stochSum (1 / 2) B (fun s ω => Real.exp (hh * s / 2) • Y s ω)
      (fun _ _ => 1) 0 t (2 ^ n) ω i j) atTop
      (fun ω => (Real.exp (hh * t / 2) • Y t ω - 1) i j) := by
  have hΔT : ∀ a b : ℝ≥0, a ≤ b → b ≤ Λ → ∀ i k,
      ∫ ω, (((fun t ω => (B t ω)ᵀ) b ω - (fun t ω => (B t ω)ᵀ) a ω) *
        ((fun t ω => (B t ω)ᵀ) b ω - (fun t ω => (B t ω)ᵀ) a ω)) i k ∂P =
        ((b : ℝ) - a) * (hh * (1 : Matrix (Fin d) (Fin d) ℝ) i k) := by
    intro a b hab hb i k
    have e (ω : Ω) : (((B b ω)ᵀ - (B a ω)ᵀ) * ((B b ω)ᵀ - (B a ω)ᵀ)) i k =
        ((B b ω - B a ω) * (B b ω - B a ω)) k i := by
      rw [← transpose_sub, ← transpose_mul, transpose_apply]
    simp only [e]
    rw [hΔ a b hab hb k i]
    simp [Matrix.one_apply, eq_comm]
  have := tendstoInMeasure_stochSum_half_left h.transpose hΔT (itoEx_tendstoInL2_transpose hY) ht j i
  have e (n : ℕ) (ω : Ω) : stochSum (1 / 2) B (fun s ω => Real.exp (hh * s / 2) • Y s ω)
      (fun _ _ => 1) 0 t (2 ^ n) ω i j = stochSum (1 / 2) (fun t ω => (B t ω)ᵀ) (fun _ _ => 1)
        (fun s ω => Real.exp (hh * s / 2) • (Y s ω)ᵀ) 0 t (2 ^ n) ω j i := by
    have := congrFun (congrFun (stochSum_transpose (1 / 2) B (fun s ω => Real.exp (hh * s / 2) • Y s ω)
      (fun _ _ => 1) 0 t (2 ^ n) ω) j) i
    simpa only [transpose_apply, transpose_one, transpose_smul] using this
  have et : (fun ω => (Real.exp (hh * t / 2) • Y t ω - 1) i j) =
      fun ω => (Real.exp (hh * t / 2) • (Y t ω)ᵀ - 1) j i := by
    funext ω
    simp [Matrix.sub_apply, Matrix.one_apply, eq_comm]
  rw [et]
  simpa only [e] using this

end MatrixChaos
