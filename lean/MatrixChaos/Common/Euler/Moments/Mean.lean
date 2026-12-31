module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Frozen.Defs.matrixIntegral
import Mathlib.Probability.Independence.Integration

/-! # Moments and means of Euler products

The entries of an Euler product of a driver have all finite moments, and the product has mean `Id`
(`sections/06-pf-brownian.tex:12`: "`X = 𝐇` is a square-integrable martingale and `E[𝐇_t] = Id`";
here for the discrete products, with no stochastic integral). The times need not begin at `0`: any
increasing list of times in `[0, Λ]` is allowed.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Λ : ℝ≥0} {C₀ : ℝ}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

namespace IsEulerDriver

/-- The Euler products are random matrices. -/
theorem measurable_eulerProd (h : IsEulerDriver P Λ C₀ B Sig) (π : List ℝ≥0) :
    Measurable (eulerProd B π) := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  exact MatrixChaos.measurable_eulerProd B fun p _ => (h.measurable p.2).fun_sub (h.measurable p.1)

/-- The entries of an Euler product over times in `[0, Λ]` have all finite moments. -/
theorem memLp_eulerProd (h : IsEulerDriver P Λ C₀ B Sig) {π : List ℝ≥0} (hΛ : ∀ t ∈ π, t ≤ Λ)
    (i j : Fin d) {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp (fun ω => eulerProd B π ω i j) p P := by
  have := h.isProbabilityMeasure
  induction π generalizing i j p with
  | nil => exact memLp_const _
  | cons a π ih =>
    cases π with
    | nil => exact memLp_const _
    | cons b π =>
      simp only [eulerProd_cons_cons, Matrix.mul_apply]
      refine memLp_finsetSum _ fun k _ => ?_
      have h2p : 2 * p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp
      have : ENNReal.HolderTriple (2 * p) (2 * p) p := ⟨by
        rw [ENNReal.mul_inv (by simp) (by simp), ← two_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
      have hstep : MemLp (fun ω => (1 + (B b ω - B a ω)) k j) (2 * p) P := by
        simp only [Matrix.add_apply]
        exact (memLp_const ((1 : Matrix (Fin d) (Fin d) ℝ) k j)).add
          (h.memLp_increment (hΛ a (by simp)) (hΛ b (by simp)) k j h2p)
      exact MemLp.fun_mul (r := p) (ih (fun t ht => hΛ t (List.mem_cons_of_mem _ ht)) i k h2p) hstep

/-- The increment over `[a, b]` is independent of the product over times in `[b, Λ]`. -/
private theorem indepFun_increment_eulerProd (h : IsEulerDriver P Λ C₀ B Sig) {a b : ℝ≥0}
    (hab : a ≤ b) (hb : b ≤ Λ) {π : List ℝ≥0} (hπ : ∀ t ∈ π, t ∈ Set.Icc b Λ) :
    IndepFun (fun ω => B b ω - B a ω) (eulerProd B π) P := by
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left (h.indepFun_past_future hb) ?_)
    (measurable_eulerProd_future hπ).comap_le
  have hpast : ∀ u : Set.Iic b,
      Measurable[MeasurableSpace.comap (fun ω (u : Set.Iic b) => B u ω - B 0 ω) inferInstance]
        fun ω => B u ω - B 0 ω := fun u =>
    (measurable_pi_apply u).comp (comap_measurable fun ω (u : Set.Iic b) => B u ω - B 0 ω)
  have := (hpast ⟨b, le_refl b⟩).fun_sub (hpast ⟨a, hab⟩)
  simp only [sub_sub_sub_cancel_right] at this
  exact this.comap_le

/-- **Mean of an Euler product.** The entries are integrable and `E[∏ (Id + ΔB_j)] = Id`, for every
increasing list of times in `[0, Λ]` (in particular for every partition). -/
theorem integrable_eulerProd (h : IsEulerDriver P Λ C₀ B Sig) {π : List ℝ≥0}
    (hs : π.Pairwise (· ≤ ·)) (hΛ : ∀ t ∈ π, t ≤ Λ) :
    (∀ i j, Integrable (fun ω => eulerProd B π ω i j) P) ∧
      matrixIntegral P (eulerProd B π) = 1 := by
  have := h.isProbabilityMeasure
  have hint : ∀ {ρ : List ℝ≥0}, (∀ t ∈ ρ, t ≤ Λ) → ∀ i j,
      Integrable (fun ω => eulerProd B ρ ω i j) P := fun hρ i j =>
    (h.memLp_eulerProd hρ i j ENNReal.one_ne_top).integrable le_rfl
  refine ⟨hint hΛ, ?_⟩
  induction π with
  | nil => ext i j; simp [matrixIntegral, eulerProd]
  | cons a π ih =>
    cases π with
    | nil => ext i j; simp [matrixIntegral]
    | cons b π =>
      rw [List.pairwise_cons] at hs
      have hab : a ≤ b := hs.1 b (by simp)
      have ha : a ≤ Λ := hΛ a (by simp)
      have hb : b ≤ Λ := hΛ b (by simp)
      have hΛ' : ∀ t ∈ b :: π, t ≤ Λ := fun t ht => hΛ t (List.mem_cons_of_mem _ ht)
      have hfut : ∀ t ∈ b :: π, t ∈ Set.Icc b Λ := fun t ht => by
        refine ⟨?_, hΛ' t ht⟩
        rcases List.mem_cons.1 ht with rfl | ht'
        exacts [le_rfl, (List.pairwise_cons.1 hs.2).1 t ht']
      have hind := h.indepFun_increment_eulerProd hab hb hfut
      have hR := ih hs.2 hΛ'
      have hstep : ∀ k j, Integrable (fun ω => (1 + (B b ω - B a ω)) k j) P := fun k j => by
        simp only [Matrix.add_apply]
        exact (integrable_const ((1 : Matrix (Fin d) (Fin d) ℝ) k j)).add
          ((h.memLp_increment ha hb k j ENNReal.one_ne_top).integrable le_rfl)
      have hmean : ∀ k j, ∫ ω, (1 + (B b ω - B a ω)) k j ∂P =
          (1 : Matrix (Fin d) (Fin d) ℝ) k j := fun k j => by
        simp only [Matrix.add_apply]
        rw [integral_add (integrable_const ((1 : Matrix (Fin d) (Fin d) ℝ) k j))
          ((h.memLp_increment ha hb k j ENNReal.one_ne_top).integrable le_rfl),
          h.integral_increment ha hb, integral_const, probReal_univ, one_smul, add_zero]
      have hentry : ∀ k j : Fin d, Measurable fun M : Matrix (Fin d) (Fin d) ℝ => M k j :=
        fun k j => (measurable_pi_apply j).comp (measurable_pi_apply k)
      have hentry' : ∀ k j : Fin d, Measurable fun M : Matrix (Fin d) (Fin d) ℝ => (1 + M) k j :=
        fun k j => by
          simp only [Matrix.add_apply]
          exact (hentry k j).const_add ((1 : Matrix (Fin d) (Fin d) ℝ) k j)
      have hic : ∀ i k j, IndepFun (fun ω => eulerProd B (b :: π) ω i k)
          (fun ω => (1 + (B b ω - B a ω)) k j) P := fun i k j =>
        hind.symm.comp (hentry i k) (hentry' k j)
      ext i j
      simp only [matrixIntegral, Matrix.of_apply, eulerProd_cons_cons,
        Matrix.mul_apply (M := eulerProd B (b :: π) _)]
      have hprod : ∀ k ∈ Finset.univ, Integrable (fun ω =>
          eulerProd B (b :: π) ω i k * (1 + (B b ω - B a ω)) k j) P := fun k _ =>
        (hic i k j).integrable_mul (hint hΛ' i k) (hstep k j)
      rw [integral_finsetSum _ hprod]
      have hterm : ∀ k, ∫ ω, eulerProd B (b :: π) ω i k * (1 + (B b ω - B a ω)) k j ∂P =
          (1 : Matrix (Fin d) (Fin d) ℝ) i k * (1 : Matrix (Fin d) (Fin d) ℝ) k j := fun k => by
        rw [(hic i k j).integral_fun_mul_eq_mul_integral (hint hΛ' i k).aestronglyMeasurable
          (hstep k j).aestronglyMeasurable, hmean]
        congr 1
        exact congrFun (congrFun hR i) k
      simp only [hterm, ← Matrix.mul_apply, mul_one]

end IsEulerDriver

end MatrixChaos
