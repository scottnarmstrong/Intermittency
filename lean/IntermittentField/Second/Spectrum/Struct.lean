module

public import IntermittentField.Second.Spectrum.Fourier

/-!
# The structure of `K̂` (`sections/10-second.tex:96-99`, (e.second.spectrum))
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Metric Matrix
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} {M : ABKModel d} {μ₀ : Measure (ShellField d)}
  (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀)
include hlaw

private noncomputable def signFlip (j : Fin d) : Mat d :=
  Matrix.diagonal fun i ↦ if i = j then (-1 : ℝ) else 1

omit hlaw in
private theorem signFlip_mem (j : Fin d) : signFlip j ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, signFlip, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  rw [← Matrix.diagonal_one]
  congr 1
  ext i
  split_ifs <;> simp

theorem sospec_Khat_flip (hs : PointRangeDependence M) (hR : IsRotationInvariant M) (j : Fin d)
    (q : Vec d) (hq : q j = 0) (a b l c : Fin d) :
    sospecKhat μ₀ a b l c q = (if a = j then -1 else 1) * (if b = j then -1 else 1) *
      (if l = j then -1 else 1) * (if c = j then -1 else 1) * sospecKhat μ₀ a b l c q := by
  have hq' : (matTranspose (signFlip j)).mulVec q = q := by
    ext i
    simp only [matTranspose, signFlip, Matrix.diagonal_transpose, Matrix.mulVec_diagonal]
    by_cases h : i = j
    · subst h; simp [hq]
    · simp [h]
  have h := sospec_Khat_rot hlaw hs hR (signFlip_mem j) a b l c q
  rw [hq'] at h
  rw [Finset.sum_eq_single a (fun a' _ ha' ↦ by simp [signFlip, Matrix.diagonal_apply, Ne.symm ha']) (by simp)] at h
  rw [Finset.sum_eq_single b (fun b' _ hb' ↦ by simp [signFlip, Matrix.diagonal_apply, Ne.symm hb']) (by simp)] at h
  rw [Finset.sum_eq_single l (fun l' _ hl' ↦ by simp [signFlip, Matrix.diagonal_apply, Ne.symm hl']) (by simp)] at h
  rw [Finset.sum_eq_single c (fun c' _ hc' ↦ by simp [signFlip, Ne.symm hc']) (by simp)] at h
  simp only [signFlip, Matrix.diagonal_apply_eq] at h
  exact h


/-- The matrix of the transposition of the coordinates `k` and `m`. -/
private noncomputable def swapMat (k m : Fin d) : Mat d :=
  Matrix.of fun i j ↦ if Equiv.swap k m i = j then 1 else 0

omit hlaw in
private theorem swapMat_mem (k m : Fin d) : swapMat k m ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  simp only [swapMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Equiv.swap k m i)]
  · simp [eq_comm]
  · intro x _ hx; simp [Ne.symm hx]
  · simp

theorem sospec_Khat_swap_idx (hs : PointRangeDependence M) (hR : IsRotationInvariant M) {k m : Fin d}
    (q : Vec d) (hq : ∀ i, q (Equiv.swap k m i) = q i) (a b l c : Fin d) :
    sospecKhat μ₀ a b l c q = sospecKhat μ₀ (Equiv.swap k m a) (Equiv.swap k m b)
      (Equiv.swap k m l) (Equiv.swap k m c) q := by
  have hq' : (matTranspose (swapMat k m)).mulVec q = q := by
    ext i
    simp only [matTranspose, swapMat, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (Equiv.swap k m i)]
    · simp [hq]
    · intro x _ hx
      have : Equiv.swap k m x ≠ i := fun h ↦ hx (by rw [← h]; simp)
      simp [this]
    · simp
  have h := sospec_Khat_rot hlaw hs hR (swapMat_mem k m) a b l c q
  rw [hq'] at h
  rw [Finset.sum_eq_single (Equiv.swap k m a) (fun a' _ ha' ↦ by simp [swapMat, Ne.symm ha']) (by simp)] at h
  rw [Finset.sum_eq_single (Equiv.swap k m b) (fun b' _ hb' ↦ by simp [swapMat, Ne.symm hb']) (by simp)] at h
  rw [Finset.sum_eq_single (Equiv.swap k m l) (fun l' _ hl' ↦ by simp [swapMat, Ne.symm hl']) (by simp)] at h
  rw [Finset.sum_eq_single (Equiv.swap k m c) (fun c' _ hc' ↦ by simp [swapMat, Ne.symm hc']) (by simp)] at h
  simpa [swapMat] using h


omit hlaw in
private theorem eq_zero_of_flip {x : ℝ} {y : ℝ} (h : x = y * x) (hy : y = -1) : x = 0 := by
  subst hy; linarith

/-- The vanishing of `K̂_{ab,i₀c}(q)` away from the pairs `(i₀, k, k)`, `(k, i₀, k)`, and the value
on these pairs: `f = K̂_{i₀i₁,i₀i₁}(q)`, for `q` supported at `i₀`. -/
theorem sospec_Khat_base (hs : PointRangeDependence M) (hR : IsRotationInvariant M)
    {i₀ i₁ : Fin d} (h01 : i₁ ≠ i₀) (q : Vec d) (hq : ∀ i, i ≠ i₀ → q i = 0) (a b c : Fin d) :
    sospecKhat μ₀ a b i₀ c q = sospecKhat μ₀ i₀ i₁ i₀ i₁ q *
      ((if a = i₀ then 1 else 0) * (if b = c then 1 else 0) -
        (if b = i₀ then 1 else 0) * (if a = c then 1 else 0)) := by
  have hflip : ∀ j, j ≠ i₀ → ∀ a b c, sospecKhat μ₀ a b i₀ c q =
      (if a = j then -1 else 1) * (if b = j then -1 else 1) * (if i₀ = j then -1 else 1) *
        (if c = j then -1 else 1) * sospecKhat μ₀ a b i₀ c q := fun j hj a b c ↦
    sospec_Khat_flip hlaw hs hR j q (hq j hj) a b i₀ c
  have hdiag : ∀ k, k ≠ i₀ → sospecKhat μ₀ i₀ k i₀ k q = sospecKhat μ₀ i₀ i₁ i₀ i₁ q := by
    intro k hk
    by_cases hk1 : k = i₁
    · rw [hk1]
    have hqs : ∀ i, q (Equiv.swap k i₁ i) = q i := by
      intro i
      by_cases h1 : i = i₀
      · subst h1; rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hk) (Ne.symm h01)]
      · rw [hq i h1, hq _ (fun h ↦ ?_)]
        have : i = Equiv.swap k i₁ i₀ := by rw [← h]; simp
        rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hk) (Ne.symm h01)] at this
        exact h1 this
    rw [sospec_Khat_swap_idx hlaw hs hR q hqs]
    rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hk) (Ne.symm h01), Equiv.swap_apply_left]
  by_cases hab : a = b
  · subst hab
    have h0 := sospec_Khat_skew_left μ₀ a a i₀ c q
    have : sospecKhat μ₀ a a i₀ c q = 0 := by linarith
    rw [this]; simp
  by_cases ha : a = i₀
  · subst ha
    have hb : b ≠ a := fun h ↦ hab h.symm
    by_cases hc : c = b
    · subst hc; simp [hb, hdiag c hb]
    · rw [eq_zero_of_flip (hflip b hb a b c) (by simp [hc, Ne.symm hb])]
      simp [hb, Ne.symm hc]
  by_cases hb : b = i₀
  · subst hb
    by_cases hc : c = a
    · subst hc
      have := sospec_Khat_skew_left μ₀ b c b c q
      rw [this, hdiag c ha]; simp [ha]
    · rw [eq_zero_of_flip (hflip a ha a b c) (by simp [hc, Ne.symm ha])]
      simp [ha, Ne.symm hc]
  · by_cases hc : c = a
    · subst hc
      rw [eq_zero_of_flip (hflip b hb c b c) (by simp [hab, Ne.symm hb])]
      simp [ha, hb]
    · rw [eq_zero_of_flip (hflip a ha a b c) (by simp [hc, Ne.symm hab, Ne.symm ha])]
      simp [ha, hb]


omit hlaw in
/-- A Householder reflection maps the coordinate vector `e_{i₀}` to a given unit vector. -/
theorem sospec_exists_orth (i₀ : Fin d) (n : Vec d) (hn : n ⬝ᵥ n = 1) :
    ∃ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, R.mulVec (Pi.single i₀ 1) = n := by
  set e : Vec d := Pi.single i₀ 1 with he
  have hee : e ⬝ᵥ e = 1 := by simp [he]
  by_cases hv : e - n = 0
  · exact ⟨1, one_mem _, by rw [Matrix.one_mulVec]; exact sub_eq_zero.1 hv⟩
  set v : Vec d := e - n with hvdef
  have hvv : v ⬝ᵥ v ≠ 0 := fun h ↦ hv (dotProduct_self_eq_zero.1 h)
  have hvv' : v ⬝ᵥ v = 2 - 2 * (e ⬝ᵥ n) := by
    simp only [hvdef, dotProduct_sub, sub_dotProduct, hee, hn, dotProduct_comm n e]; ring
  have hve : v ⬝ᵥ e = 1 - e ⬝ᵥ n := by simp only [hvdef, sub_dotProduct, hee, dotProduct_comm n e]
  set c : ℝ := 2 / (v ⬝ᵥ v) with hc
  have hcv : c * (v ⬝ᵥ v) = 2 := by rw [hc]; field_simp
  have hT : (1 - c • Matrix.vecMulVec v v : Mat d)ᵀ = 1 - c • Matrix.vecMulVec v v := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec,
      Matrix.transpose_one]
  have hWW : Matrix.vecMulVec v v * Matrix.vecMulVec v v = (v ⬝ᵥ v) • Matrix.vecMulVec v v := by
    rw [Matrix.vecMulVec_mul_vecMulVec]
    ext i j; simp [Matrix.vecMulVec_apply]; ring
  have hcve : c * (v ⬝ᵥ e) = 1 := by
    have : v ⬝ᵥ v = 2 * (v ⬝ᵥ e) := by rw [hvv', hve]; ring
    rw [this] at hcv; linarith
  refine ⟨1 - c • Matrix.vecMulVec v v, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff, hT]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hWW, smul_smul]
    rw [hcv]
    ext i j; simp; ring
  · ext i
    have h1 : (Matrix.vecMulVec v v).mulVec e = (v ⬝ᵥ e) • v := by
      ext k; simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul,
        mul_comm, mul_left_comm]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, h1, Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have : e i - c * ((v ⬝ᵥ e) * v i) = n i := by
      rw [← mul_assoc, hcve, one_mul, hvdef]; simp
    exact this


omit hlaw in
private theorem sospec_contract {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (Kq : Fin d → Fin d → Fin d → Fin d → ℝ) (i₀ : Fin d) (f : ℝ)
    (hbase : ∀ a b c, Kq a b i₀ c = f * ((if a = i₀ then 1 else 0) * (if b = c then 1 else 0) -
      (if b = i₀ then 1 else 0) * (if a = c then 1 else 0))) (a b c : Fin d) :
    ∑ l, R l i₀ * ∑ a', ∑ b', ∑ l', ∑ c', R a a' * R b b' * R l l' * R c c' * Kq a' b' l' c' =
      f * (R a i₀ * (if b = c then 1 else 0) - R b i₀ * (if a = c then 1 else 0)) := by
  have hRR : ∀ i j, ∑ l, R l i * R l j = if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' _ _).1 hR) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hRR' : ∀ i j, ∑ l, R i l * R j l = if i = j then 1 else 0 := by
    intro i j
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).1 hR) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have step : ∀ l, R l i₀ * ∑ a', ∑ b', ∑ l', ∑ c', R a a' * R b b' * R l l' * R c c' * Kq a' b' l' c' =
      ∑ a', ∑ b', ∑ c', ∑ l', R l i₀ * R l l' * (R a a' * R b b' * R c c' * Kq a' b' l' c') := by
    intro l
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    ring
  simp only [step]
  have hmove : ∀ T : Fin d → Fin d → Fin d → Fin d → Fin d → ℝ,
      ∑ l, ∑ a', ∑ b', ∑ c', ∑ l', T l a' b' c' l' =
        ∑ a', ∑ b', ∑ c', ∑ l', ∑ l, T l a' b' c' l' := by
    intro T
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hmove]
  have hcol : ∀ a' b' c' l', ∑ l, R l i₀ * R l l' * (R a a' * R b b' * R c c' * Kq a' b' l' c') =
      (if i₀ = l' then 1 else 0) * (R a a' * R b b' * R c c' * Kq a' b' l' c') := by
    intro a' b' c' l'
    rw [← Finset.sum_mul, hRR]
  simp only [hcol, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [hbase]
  have e1 : ∀ x y, ∑ z, R a x * R b y * R c z * (f * ((if x = i₀ then (1 : ℝ) else 0) *
      (if y = z then 1 else 0) - (if y = i₀ then 1 else 0) * (if x = z then 1 else 0))) =
      f * (R a x * R b y * R c y * (if x = i₀ then 1 else 0)) -
        f * (R a x * R b i₀ * R c x * (if y = i₀ then 1 else 0)) := by
    intro x y
    simp only [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single y (fun z _ hz ↦ by simp [Ne.symm hz]) (by simp)]; simp; ring_nf
    · rw [Finset.sum_eq_single x (fun z _ hz ↦ by simp [Ne.symm hz]) (by simp)]
      by_cases hy : y = i₀
      · subst hy; simp; ring
      · simp [hy]
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ e1 x y]
  simp only [Finset.sum_sub_distrib]
  have t1 : ∑ x, ∑ y, f * (R a x * R b y * R c y * (if x = i₀ then (1 : ℝ) else 0)) =
      f * (R a i₀ * (if b = c then 1 else 0)) := by
    rw [Finset.sum_eq_single i₀ (fun x _ hx ↦ by simp [hx]) (by simp)]
    simp only [ite_true, mul_one]
    rw [← hRR' b c]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  have t2 : ∑ x, ∑ y, f * (R a x * R b i₀ * R c x * (if y = i₀ then (1 : ℝ) else 0)) =
      f * (R b i₀ * (if a = c then 1 else 0)) := by
    rw [Finset.sum_comm, Finset.sum_eq_single i₀ (fun x _ hx ↦ by simp [hx]) (by simp)]
    simp only [ite_true, mul_one]
    rw [← hRR' a c]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  rw [t1, t2]; ring


omit hlaw in
/-- Every `p ≠ 0` is `|p| R e_{i₀}` for an orthogonal `R`. -/
theorem sospec_exists_axis_rot (i₀ : Fin d) (p : Vec d) (hp : p ≠ 0) :
    ∃ R ∈ Matrix.orthogonalGroup (Fin d) ℝ,
      (matTranspose R).mulVec p = Book.Ch02.vecNorm p • Pi.single i₀ 1 ∧
        ∀ l, p l / Book.Ch02.vecNorm p = R l i₀ := by
  set N := Book.Ch02.vecNorm p with hN
  have hNsq : N ^ 2 = p ⬝ᵥ p := Book.Ch02.vecNorm_sq_eq_vecNormSq p
  have hN0 : 0 < N := by
    rcases (Book.Ch02.vecNorm_nonneg p).lt_or_eq with h | h
    · exact h
    · exfalso; apply hp
      have h' : N = 0 := h.symm
      have : p ⬝ᵥ p = 0 := by rw [← hNsq, h']; ring
      exact dotProduct_self_eq_zero.1 this
  set n : Vec d := N⁻¹ • p with hn
  have hnn : n ⬝ᵥ n = 1 := by
    simp only [hn, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← hNsq]; field_simp
  obtain ⟨R, hRo, hRe⟩ := sospec_exists_orth i₀ n hnn
  refine ⟨R, hRo, ?_, ?_⟩
  · have hpn : p = N • R.mulVec (Pi.single i₀ 1) := by
      rw [hRe, hn, smul_smul, mul_inv_cancel₀ hN0.ne', one_smul]
    rw [hpn, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    have := (Matrix.mem_orthogonalGroup_iff' _ _).1 hRo
    rw [show matTranspose R * R = 1 from this, Matrix.one_mulVec]
  · intro l
    have h1 := congrFun hRe l
    have h2 : (R.mulVec (Pi.single i₀ 1)) l = R l i₀ := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h2] at h1
    rw [h1, hn]; simp [div_eq_inv_mul]

/-- `f_*(t) = K̂_{12,12}(t e₁)` (`sections/10-second.tex:96-98`, with the indices `1, 2` of the paper
being the coordinates `0, 1`). -/
@[expose] noncomputable def sospecF (μ₀ : Measure (ShellField d)) (hd : 2 ≤ d) (t : ℝ) : ℝ :=
  sospecKhat μ₀ ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
    (t • Pi.single (⟨0, by omega⟩ : Fin d) 1)

/-- (e.second.spectrum), `sections/10-second.tex:97-99`: for `p ≠ 0` and `n = p/|p|`,
`Σ_l n_l K̂_{ab,lc}(p) = f_*(|p|)(n_a δ_{bc} - n_b δ_{ac})`. -/
theorem sospec_structure (hs : PointRangeDependence M) (hR : IsRotationInvariant M) (hd : 2 ≤ d)
    (p : Vec d) (hp : p ≠ 0) (a b c : Fin d) :
    ∑ l, p l / Book.Ch02.vecNorm p * sospecKhat μ₀ a b l c p =
      sospecF μ₀ hd (Book.Ch02.vecNorm p) * (p a / Book.Ch02.vecNorm p * (if b = c then 1 else 0) -
        p b / Book.Ch02.vecNorm p * (if a = c then 1 else 0)) := by
  set N := Book.Ch02.vecNorm p with hN
  set i₀ : Fin d := ⟨0, by omega⟩
  set i₁ : Fin d := ⟨1, by omega⟩
  have h01 : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨R, hRo, hq, hcol⟩ := sospec_exists_axis_rot i₀ p hp
  rw [← hN] at hq hcol
  have hrot := fun l ↦ sospec_Khat_rot hlaw hs hR hRo a b l c p
  simp only [hcol]
  conv_lhs => enter [2, l]; rw [hrot l]
  rw [hq]
  refine (sospec_contract hRo (fun a' b' l' c' ↦ sospecKhat μ₀ a' b' l' c' (N • Pi.single i₀ 1)) i₀
    (sospecKhat μ₀ i₀ i₁ i₀ i₁ (N • Pi.single i₀ 1)) ?_ a b c).trans ?_
  · intro a' b' c'
    exact sospec_Khat_base hlaw hs hR h01 _ (fun i hi ↦ by simp [hi]) a' b' c'
  · simp only [sospecF]
    rfl

end IntermittentField
