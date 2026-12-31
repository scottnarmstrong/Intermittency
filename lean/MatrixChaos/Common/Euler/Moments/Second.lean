module

public import MatrixChaos.Common.Euler.Moments.Mean
public import MatrixChaos.Common.Euler.Defs.Brownian
public import MatrixChaos.Frozen.Defs.tensorC
import MatrixChaos.Tensor.Algebra.Contract
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

/-! # Second moments of Euler products

The recursion `E[(Id + ΔB) M (Id + ΔB')ᵀ] = M + Θ_Δ M` for a deterministic `M` and its products
along a list of times: the discrete form of the equation `m' = β² E[𝐆₁ m 𝐆₁ᵗ]`,
`sections/06-pf-brownian.tex:12`. Two drivers `B`, `B'` with jointly independent increments are
allowed (the two-point function of the separable chaos). For `B = β G` with `G` a Brownian motion on
`sl(d)`, `E[Π Πᵀ] = (∏ (1 + β² c(𝖢) δ_j)) Id`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Λ : ℝ≥0} {C₀ C₀' : ℝ}
  {B B' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig Sig' : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

/-- `Θ M = E[X M Yᵀ]` for centred matrices `X, Y` with `E[X_ij Y_kl] = T_ijkl`:
`(Θ M)_il = ∑_{j,k} T_ijlk M_jk`. -/
@[expose] noncomputable def eulerTheta (T : Fin d → Fin d → Fin d → Fin d → ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i l => ∑ j, ∑ k, T i j l k * M j k

/-- The composition of the maps `N ↦ N + Θ_{[a, b]} N` over the steps `[a, b]` of `π`, the first
step applied first, to the matrix `M`. Here `T a b` is the covariance tensor of the increments
over `[a, b]`. -/
@[expose] noncomputable def eulerSecondMoment
    (T : ℝ≥0 → ℝ≥0 → Fin d → Fin d → Fin d → Fin d → ℝ) (π : List ℝ≥0)
    (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (π.zip π.tail).foldl (fun N p => N + eulerTheta (T p.1 p.2) N) M

/-- The covariance tensor `∫_a^b Σ(ρ) dρ` of the increment of a driver over `[a, b]`. -/
@[expose] noncomputable def eulerIncrementCov (Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ)
    (a b : ℝ≥0) : Fin d → Fin d → Fin d → Fin d → ℝ :=
  fun i j k l => ∫ ρ in (a : ℝ)..b, Sig ρ i j k l

/-- The covariance tensor `E[(ΔB)_ij (ΔB')_kl]` of the increments of two processes over
`[a, b]`. -/
@[expose] noncomputable def eulerCrossCov (P : Measure Ω)
    (B B' : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (a b : ℝ≥0) :
    Fin d → Fin d → Fin d → Fin d → ℝ :=
  fun i j k l => ∫ ω, (B b ω - B a ω) i j * (B' b ω - B' a ω) k l ∂P

variable (T : ℝ≥0 → ℝ≥0 → Fin d → Fin d → Fin d → Fin d → ℝ)

/-- With fewer than two times the second moment is the initial matrix. -/
@[simp] theorem eulerSecondMoment_nil (M : Matrix (Fin d) (Fin d) ℝ) :
    eulerSecondMoment T [] M = M := rfl

/-- With one time the second moment is the initial matrix. -/
@[simp] theorem eulerSecondMoment_singleton (a : ℝ≥0) (M : Matrix (Fin d) (Fin d) ℝ) :
    eulerSecondMoment T [a] M = M := rfl

/-- The recursion, splitting off the first step. -/
@[simp] theorem eulerSecondMoment_cons_cons (a b : ℝ≥0) (π : List ℝ≥0)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    eulerSecondMoment T (a :: b :: π) M =
      eulerSecondMoment T (b :: π) (M + eulerTheta (T a b) M) := rfl

/-- `X M Yᵀ` is integrable when the entries of `X` and `Y` are square integrable. -/
theorem integrable_mul_mul_transpose_apply {X Y : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ i j, MemLp (fun ω => X ω i j) 2 P) (hY : ∀ i j, MemLp (fun ω => Y ω i j) 2 P)
    (M : Matrix (Fin d) (Fin d) ℝ) (i l : Fin d) :
    Integrable (fun ω => (X ω * M * (Y ω)ᵀ) i l) P := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ =>
    ((hX i j).mul_const (M j k)).integrable_mul (hY l k)

/-- The expectation of `X M Yᵀ`, entry by entry. -/
theorem integral_mul_mul_transpose_apply {X Y : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hX : ∀ i j, MemLp (fun ω => X ω i j) 2 P) (hY : ∀ i j, MemLp (fun ω => Y ω i j) 2 P)
    (M : Matrix (Fin d) (Fin d) ℝ) (i l : Fin d) :
    ∫ ω, (X ω * M * (Y ω)ᵀ) i l ∂P = ∑ k, ∑ j, (∫ ω, X ω i j * Y ω l k ∂P) * M j k := by
  have hint : ∀ k j, Integrable (fun ω => X ω i j * M j k * Y ω l k) P := fun k j =>
    ((hX i j).mul_const (M j k)).integrable_mul (hY l k)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hint k j]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun j _ => hint k j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_mul_const]
  exact integral_congr_ae (.of_forall fun ω => mul_right_comm _ _ _)

/-- If `(R, R')` is independent of `X`, then `E[R X R'ᵀ] = E[R (E X) R'ᵀ]`. -/
private theorem integral_sandwich_of_indepFun {R R' X : Ω → Matrix (Fin d) (Fin d) ℝ}
    (h : IndepFun (fun ω => (R ω, R' ω)) X P)
    (hR : ∀ i j, MemLp (fun ω => R ω i j) 2 P) (hR' : ∀ i j, MemLp (fun ω => R' ω i j) 2 P)
    (hX : ∀ i j, Integrable (fun ω => X ω i j) P) (i l : Fin d) :
    Integrable (fun ω => (R ω * X ω * (R' ω)ᵀ) i l) P ∧
      ∫ ω, (R ω * X ω * (R' ω)ᵀ) i l ∂P =
        ∫ ω, (R ω * matrixIntegral P X * (R' ω)ᵀ) i l ∂P := by
  have hentry : ∀ k j : Fin d, Measurable fun M : Matrix (Fin d) (Fin d) ℝ => M k j :=
    fun k j => (measurable_pi_apply j).comp (measurable_pi_apply k)
  have hic : ∀ j k, IndepFun (fun ω => R ω i j * R' ω l k) (fun ω => X ω j k) P := fun j k =>
    h.comp (φ := fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ => p.1 i j * p.2 l k)
      (((hentry i j).comp measurable_fst).mul ((hentry l k).comp measurable_snd)) (hentry j k)
  have hRR : ∀ j k, Integrable (fun ω => R ω i j * R' ω l k) P := fun j k =>
    (hR i j).integrable_mul (hR' l k)
  have hterm : ∀ k j, Integrable (fun ω => R ω i j * R' ω l k * X ω j k) P := fun k j =>
    (hic j k).integrable_mul (hRR j k) (hX j k)
  have hexp : (fun ω => (R ω * X ω * (R' ω)ᵀ) i l) =
      fun ω => ∑ k, ∑ j, R ω i j * R' ω l k * X ω j k := by
    funext ω
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _
  rw [hexp, integral_mul_mul_transpose_apply hR hR']
  refine ⟨integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hterm k j, ?_⟩
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ => hterm k j]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finsetSum _ fun j _ => hterm k j]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (hic j k).integral_fun_mul_eq_mul_integral (hRR j k).aestronglyMeasurable
    (hX j k).aestronglyMeasurable

/-- `(Id + X) M (Id + Y)ᵀ` is measurable in `(X, Y)`, for any σ-algebra. -/
private theorem measurable_step_product {α : Type*} {_ : MeasurableSpace α}
    {X Y : α → Matrix (Fin d) (Fin d) ℝ} (hX : Measurable X) (hY : Measurable Y)
    (M : Matrix (Fin d) (Fin d) ℝ) : Measurable fun a => (1 + X a) * M * (1 + Y a)ᵀ := by
  have hentry : ∀ {Z : α → Matrix (Fin d) (Fin d) ℝ}, Measurable Z → ∀ i j,
      Measurable fun a => (1 + Z a) i j := fun hZ i j => by
    simp only [Matrix.add_apply]
    exact (((measurable_pi_apply j).comp (measurable_pi_apply i)).comp hZ).const_add _
  refine Measurable.of_eval fun i => Measurable.of_eval fun l => ?_
  change Measurable fun a => ((1 + X a) * M * (1 + Y a)ᵀ : Matrix (Fin d) (Fin d) ℝ) i l
  simp only [Matrix.mul_apply (N := (1 + Y _)ᵀ), Matrix.mul_apply (N := M), Matrix.transpose_apply]
  exact Finset.measurable_sum _ fun k _ =>
    (Finset.measurable_sum _ fun j _ => (hentry hX i j).mul_const _).mul (hentry hY l k)

/-- One step: `E[(Id + ΔB) M (Id + ΔB')ᵀ] = M + Θ_Δ M`. -/
private theorem matrixIntegral_step (h : IsEulerDriver P Λ C₀ B Sig)
    (h' : IsEulerDriver P Λ C₀' B' Sig') {a b : ℝ≥0} (ha : a ≤ Λ) (hb : b ≤ Λ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    (∀ j k : Fin d, Integrable (fun ω =>
        ((1 + (B b ω - B a ω)) * M * (1 + (B' b ω - B' a ω))ᵀ : Matrix (Fin d) (Fin d) ℝ)
          j k) P) ∧
      matrixIntegral P (fun ω => (1 + (B b ω - B a ω)) * M * (1 + (B' b ω - B' a ω))ᵀ) =
        M + eulerTheta (eulerCrossCov P B B' a b) M := by
  have := h.isProbabilityMeasure
  have hstep : ∀ {C : ℝ} {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
      {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}, IsEulerDriver P Λ C B Sig → ∀ j m,
        MemLp (fun ω => (1 + (B b ω - B a ω)) j m) 2 P := fun h j m => by
    simp only [Matrix.add_apply]
    exact (memLp_const ((1 : Matrix (Fin d) (Fin d) ℝ) j m)).add
      (h.memLp_increment ha hb j m ENNReal.ofNat_ne_top)
  refine ⟨integrable_mul_mul_transpose_apply (hstep h) (hstep h') M, ?_⟩
  ext j k
  have hΔ : ∀ j m, MemLp (fun ω => (B b ω - B a ω) j m) 2 P := fun j m =>
    h.memLp_increment ha hb j m ENNReal.ofNat_ne_top
  have hΔ' : ∀ j m, MemLp (fun ω => (B' b ω - B' a ω) j m) 2 P := fun j m =>
    h'.memLp_increment ha hb j m ENNReal.ofNat_ne_top
  have hentry : ∀ m n, ∫ ω, (1 + (B b ω - B a ω)) j m * (1 + (B' b ω - B' a ω)) k n ∂P =
      (1 : Matrix (Fin d) (Fin d) ℝ) j m * (1 : Matrix (Fin d) (Fin d) ℝ) k n +
        eulerCrossCov P B B' a b j m k n := fun m n => by
    set u := (1 : Matrix (Fin d) (Fin d) ℝ) j m
    set v := (1 : Matrix (Fin d) (Fin d) ℝ) k n
    have i₁ : Integrable (fun ω => (B b ω - B a ω) j m) P := (hΔ j m).integrable one_le_two
    have i₂ : Integrable (fun ω => (B' b ω - B' a ω) k n) P := (hΔ' k n).integrable one_le_two
    have i₃ : Integrable (fun ω => (B b ω - B a ω) j m * (B' b ω - B' a ω) k n) P :=
      (hΔ j m).integrable_mul (hΔ' k n)
    have expand : ∀ ω, (1 + (B b ω - B a ω)) j m * (1 + (B' b ω - B' a ω)) k n =
        u * v + u * (B' b ω - B' a ω) k n + v * (B b ω - B a ω) j m +
          (B b ω - B a ω) j m * (B' b ω - B' a ω) k n := fun ω => by
      simp only [Matrix.add_apply, u, v]
      ring
    have j₁ : Integrable (fun _ : Ω => u * v) P := integrable_const _
    have j₂ := i₂.const_mul u
    have j₃ := i₁.const_mul v
    rw [integral_congr_ae (.of_forall expand), integral_add ((j₁.fun_add j₂).fun_add j₃) i₃,
      integral_add (j₁.fun_add j₂) j₃, integral_add j₁ j₂, integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_const_mul, h.integral_increment ha hb,
      h'.integral_increment ha hb, mul_zero, mul_zero, add_zero, add_zero]
    rfl
  have hone : (1 : Matrix (Fin d) (Fin d) ℝ) * M * (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ = M := by
    rw [transpose_one, one_mul, mul_one]
  change ∫ ω, ((1 + (B b ω - B a ω)) * M * (1 + (B' b ω - B' a ω))ᵀ :
      Matrix (Fin d) (Fin d) ℝ) j k ∂P =
    M j k + ∑ m, ∑ n, eulerCrossCov P B B' a b j m k n * M m n
  rw [integral_mul_mul_transpose_apply (hstep h) (hstep h')]
  conv_rhs => rw [← congrFun (congrFun hone j) k]
  simp only [hentry, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp only [Matrix.mul_apply (N := (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ),
      Matrix.mul_apply (M := (1 : Matrix (Fin d) (Fin d) ℝ)), Matrix.transpose_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  · exact Finset.sum_comm

namespace IsEulerDriver

/-- **Second moments, two drivers.** If the increments of `(B, B')` after a time `s` are
independent of their past, then `E[Π M Π'ᵀ]` is given by the product of the maps
`N ↦ N + Θ_Δ N`, with `Θ_Δ` built from the covariance of `ΔB` and `ΔB'`. -/
theorem matrixIntegral_eulerProd_mul_transpose_two (h : IsEulerDriver P Λ C₀ B Sig)
    (h' : IsEulerDriver P Λ C₀' B' Sig')
    (hind : ∀ s ≤ Λ, IndepFun (fun ω (u : Set.Iic s) => (B u ω - B 0 ω, B' u ω - B' 0 ω))
      (fun ω (v : Set.Icc s Λ) => (B v ω - B s ω, B' v ω - B' s ω)) P)
    {π : List ℝ≥0} (hs : π.Pairwise (· ≤ ·)) (hΛ : ∀ t ∈ π, t ≤ Λ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    (∀ i l, Integrable (fun ω => (eulerProd B π ω * M * (eulerProd B' π ω)ᵀ) i l) P) ∧
      matrixIntegral P (fun ω => eulerProd B π ω * M * (eulerProd B' π ω)ᵀ) =
        eulerSecondMoment (eulerCrossCov P B B') π M := by
  have := h.isProbabilityMeasure
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  refine ⟨integrable_mul_mul_transpose_apply
    (fun i j => h.memLp_eulerProd hΛ i j ENNReal.ofNat_ne_top)
    (fun i j => h'.memLp_eulerProd hΛ i j ENNReal.ofNat_ne_top) M, ?_⟩
  have hconst : ∀ N : Matrix (Fin d) (Fin d) ℝ, matrixIntegral P (fun _ => 1 * N * 1ᵀ) = N := by
    intro N
    ext i j
    simp [matrixIntegral]
  induction π generalizing M with
  | nil => exact hconst M
  | cons a π ih =>
    cases π with
    | nil => exact hconst M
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
      have hR : IndepFun (fun ω => (eulerProd B (b :: π) ω, eulerProd B' (b :: π) ω))
          (fun ω => (1 + (B b ω - B a ω)) * M * (1 + (B' b ω - B' a ω))ᵀ) P := by
        let past := fun ω (u : Set.Iic b) => (B u ω - B 0 ω, B' u ω - B' 0 ω)
        let future := fun ω (v : Set.Icc b Λ) => (B v ω - B b ω, B' v ω - B' b ω)
        have hX : Measurable[MeasurableSpace.comap past inferInstance]
            fun ω => (1 + (B b ω - B a ω)) * M * (1 + (B' b ω - B' a ω))ᵀ := by
          have hu : ∀ u : Set.Iic b, Measurable[MeasurableSpace.comap past inferInstance]
              fun ω => (B u ω - B 0 ω, B' u ω - B' 0 ω) := fun u =>
            (measurable_pi_apply u).comp (comap_measurable past)
          have h₁ := (hu ⟨b, le_refl b⟩).fst.fun_sub (hu ⟨a, hab⟩).fst
          have h₂ := (hu ⟨b, le_refl b⟩).snd.fun_sub (hu ⟨a, hab⟩).snd
          simp only [sub_sub_sub_cancel_right] at h₁ h₂
          exact measurable_step_product h₁ h₂ M
        have hY : Measurable[MeasurableSpace.comap future inferInstance]
            fun ω => (eulerProd B (b :: π) ω, eulerProd B' (b :: π) ω) := by
          refine Measurable.prodMk ?_ ?_
          · refine (measurable_eulerProd_future (B := B) hfut).mono ?_ le_rfl
            change MeasurableSpace.comap
              ((fun g (v : Set.Icc b Λ) => (g v).1) ∘ future) inferInstance ≤ _
            rw [← MeasurableSpace.comap_comp]
            exact MeasurableSpace.comap_mono
              (Measurable.of_eval fun v => (measurable_pi_apply v).fst).comap_le
          · refine (measurable_eulerProd_future (B := B') hfut).mono ?_ le_rfl
            change MeasurableSpace.comap
              ((fun g (v : Set.Icc b Λ) => (g v).2) ∘ future) inferInstance ≤ _
            rw [← MeasurableSpace.comap_comp]
            exact MeasurableSpace.comap_mono
              (Measurable.of_eval fun v => (measurable_pi_apply v).snd).comap_le
        rw [IndepFun_iff_Indep]
        exact (indep_of_indep_of_le_right (indep_of_indep_of_le_left (hind b hb) hX.comap_le)
          hY.comap_le).symm
      have hstep := matrixIntegral_step h h' ha hb M
      have hsplit : (fun ω => eulerProd B (a :: b :: π) ω * M *
            (eulerProd B' (a :: b :: π) ω)ᵀ) =
          fun ω => eulerProd B (b :: π) ω *
            ((1 + (B b ω - B a ω)) * M * (1 + (B' b ω - B' a ω))ᵀ) *
            (eulerProd B' (b :: π) ω)ᵀ := by
        funext ω
        simp only [eulerProd_cons_cons, transpose_mul, Matrix.mul_assoc]
      have hcross : M + eulerTheta (eulerCrossCov P B B' a b) M =
          matrixIntegral P (fun ω => (1 + (B b ω - B a ω)) * M * (1 + (B' b ω - B' a ω))ᵀ) :=
        hstep.2.symm
      rw [eulerSecondMoment_cons_cons, ← ih hs.2 hΛ', hsplit, hcross]
      ext i l
      exact (integral_sandwich_of_indepFun hR
        (fun i j => h.memLp_eulerProd hΛ' i j ENNReal.ofNat_ne_top)
        (fun i j => h'.memLp_eulerProd hΛ' i j ENNReal.ofNat_ne_top) hstep.1 i l).2

/-- **Second moments of an Euler product**: for a deterministic `M`,
`E[Π M Πᵀ]` is the product of the maps `N ↦ N + Θ_Δ N` over the steps, `Θ_Δ` built from
`∫_Δ Σ`. For one step this is `E[(Id + ΔB) M (Id + ΔB)ᵀ] = M + Θ_Δ M`. -/
theorem matrixIntegral_eulerProd_mul_transpose (h : IsEulerDriver P Λ C₀ B Sig) {π : List ℝ≥0}
    (hs : π.Pairwise (· ≤ ·)) (hΛ : ∀ t ∈ π, t ≤ Λ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (∀ i l, Integrable (fun ω => (eulerProd B π ω * M * (eulerProd B π ω)ᵀ) i l) P) ∧
      matrixIntegral P (fun ω => eulerProd B π ω * M * (eulerProd B π ω)ᵀ) =
        eulerSecondMoment (eulerIncrementCov Sig) π M := by
  have hind : ∀ s ≤ Λ, IndepFun (fun ω (u : Set.Iic s) => (B u ω - B 0 ω, B u ω - B 0 ω))
      (fun ω (v : Set.Icc s Λ) => (B v ω - B s ω, B v ω - B s ω)) P := fun s hs =>
    (h.indepFun_past_future hs).comp (φ := fun f u => (f u, f u)) (ψ := fun g v => (g v, g v))
      (Measurable.of_eval fun u => (measurable_pi_apply u).prodMk (measurable_pi_apply u))
      (Measurable.of_eval fun v => (measurable_pi_apply v).prodMk (measurable_pi_apply v))
  have H := h.matrixIntegral_eulerProd_mul_transpose_two h hind hs hΛ M
  refine ⟨H.1, H.2.trans ?_⟩
  clear H
  induction π generalizing M with
  | nil => rfl
  | cons a π ih =>
    cases π with
    | nil => rfl
    | cons b π =>
      rw [List.pairwise_cons] at hs
      have hab : a ≤ b := hs.1 b (by simp)
      have hcov : eulerCrossCov P B B a b = eulerIncrementCov Sig a b := by
        funext i j k l
        exact h.integral_increment_mul hab (hΛ b (by simp)) i j k l
      rw [eulerSecondMoment_cons_cons, eulerSecondMoment_cons_cons, hcov]
      exact ih hs.2 (fun t ht => hΛ t (List.mem_cons_of_mem _ ht)) _

end IsEulerDriver

/-- **The isotropic case**: for `B = β G`, `G` a Brownian motion on `sl(d)` with covariance
`𝖢(σ_S², σ_Ω²)`, `E[Π Πᵀ] = (∏_j (1 + β² c(𝖢) δ_j)) Id`. -/
theorem IsSlBrownian.matrixIntegral_eulerProd_mul_transpose
    {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ} (hG : IsSlBrownian P G σS2 σΩ2)
    (hd : 2 ≤ d) (β : ℝ) {π : List ℝ≥0} (hs : π.Pairwise (· ≤ ·)) (hΛ : ∀ t ∈ π, t ≤ Λ) :
    matrixIntegral P (fun ω => eulerProd (fun t ω => β • G t ω) π ω *
        (eulerProd (fun t ω => β • G t ω) π ω)ᵀ) =
      ((π.zip π.tail).map fun p => 1 + β ^ 2 * tensorC σS2 σΩ2 * ((p.2 : ℝ) - p.1)).prod •
        (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have H := ((hG.isEulerDriver β Λ).matrixIntegral_eulerProd_mul_transpose hs hΛ 1).2
  simp only [mul_one] at H
  rw [H]
  have hΘ : ∀ (a b : ℝ≥0) (α : ℝ), eulerTheta
        (eulerIncrementCov (fun _ i j k l => β ^ 2 * isoTensor d σS2 σΩ2 i j k l) a b)
        (α • 1) = (α * (β ^ 2 * tensorC σS2 σΩ2 * ((b : ℝ) - a))) • 1 := by
    intro a b α
    ext i l
    simp only [eulerTheta, eulerIncrementCov, intervalIntegral.integral_const, smul_eq_mul,
      Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      Tensor.sum_isoTensor_ijkj hd]
    split_ifs <;> ring
  have key : ∀ (π : List ℝ≥0) (α : ℝ), eulerSecondMoment
        (eulerIncrementCov (fun _ i j k l => β ^ 2 * isoTensor d σS2 σΩ2 i j k l)) π (α • 1) =
      (α * ((π.zip π.tail).map fun p =>
        1 + β ^ 2 * tensorC σS2 σΩ2 * ((p.2 : ℝ) - p.1)).prod) • 1 := by
    intro π
    induction π with
    | nil => simp
    | cons a π ih =>
      cases π with
      | nil => simp
      | cons b π =>
        intro α
        rw [eulerSecondMoment_cons_cons, hΘ, ← add_smul, ih]
        congr 1
        simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.prod_cons]
        ring
  simpa using key π 1

end MatrixChaos
