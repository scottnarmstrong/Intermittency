module

public import AnomalousScaling.TwoLevel.Dipole.Representer
import AnomalousScaling.TwoLevel.Dipole.Energy
import Homogenization.Geometry.ConvexDomain

/-!
# The dipole bound (AZ Lemma `l.two.dipole`, 09:364-384)

`φ ∈ H¹₀(□_m)` solves `-Δφ = f` for the dipole density
`f = 12·3^{-(d+2)L'} e·(x - z') 1_{W'}`, `W' = z' + □_{L'}` (existence: `azDipole_exists`). By
`azDipole_integral_eq_affineSlope`, `∫_{W'} f w = e·∇ℓ(w, W')`. Norm bounds are stated for the
squared norms. The sums over the lattice `3^k ℤ^d` are bounded on every finite set of cells; the
cell `3^k n + □_k` is `openCubeSet ⟨k, n⟩`.
-/

public section

open MeasureTheory Homogenization Filter
open scoped ENNReal Pointwise

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- Integrals over distinct cells of one scale add up to at most the integral. -/
private theorem azDipole_sum_cells_le {A : Set (Vec d)} {g : Vec d → ℝ} (hg : IntegrableOn g A)
    (hg0 : ∀ x, 0 ≤ g x) (k : ℤ) (F : Finset (Fin d → ℤ)) :
    ∑ n ∈ F, ∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ A, g x ≤ ∫ x in A, g x := by
  have hdisj : Set.Pairwise (F : Set (Fin d → ℤ))
      (Function.onFun Disjoint fun n => openCubeSet (⟨k, n⟩ : TriadicCube d)) := by
    intro n _ n' _ hne
    refine Set.disjoint_left.mpr fun x hx hx' => hne (funext fun i => ?_)
    have h3 : (0 : ℝ) < 3 ^ k := by positivity
    have h1 := hx i
    have h2 := hx' i
    simp only [cubeScaleFactor] at h1 h2
    have a1 : (n i : ℝ) < n' i + 1 := by
      refine lt_of_mul_lt_mul_right ?_ h3.le
      linarith [h1.1, h2.2]
    have a2 : (n' i : ℝ) < n i + 1 := by
      refine lt_of_mul_lt_mul_right ?_ h3.le
      linarith [h2.1, h1.2]
    have b1 : n i < n' i + 1 := by exact_mod_cast a1
    have b2 : n' i < n i + 1 := by exact_mod_cast a2
    omega
  simp only [← Measure.restrict_restrict (isOpen_openCubeSet _).measurableSet]
  rw [← integral_biUnion_finset F (fun n _ => (isOpen_openCubeSet _).measurableSet) hdisj
    fun n _ => hg.integrable.restrict]
  exact setIntegral_le_integral hg (Eventually.of_forall hg0)

/-- The sum over cells of scale `k ≤ L'` (09:382). -/
private theorem azDipole_cells_small {U : Set (Vec d)} (u : H1Function U) (k : ℤ)
    (F : Finset (Fin d → ℤ)) :
    ∑ n ∈ F, (∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U,
        Real.sqrt (vecNormSq (u.grad x))) ^ 2 ≤
      ((3 : ℝ) ^ k) ^ d * ∫ x in U, vecNormSq (u.grad x) := by
  have hk : (0 : ℝ) < 3 ^ k := by positivity
  have hcell : ∀ n : Fin d → ℤ, (∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U,
        Real.sqrt (vecNormSq (u.grad x))) ^ 2 ≤
      ((3 : ℝ) ^ k) ^ d * ∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U,
        vecNormSq (u.grad x) := by
    intro n
    refine azDipole_sq_integral_norm_le u Set.inter_subset_right
      (z := fun i => (n i : ℝ) * 3 ^ k) hk (Set.inter_subset_left.trans fun x hx => ?_)
    rw [Metric.mem_ball, dist_pi_lt_iff (half_pos hk)]
    intro i
    have h := hx i
    simp only [cubeScaleFactor] at h
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h.1, h.2]
  refine (Finset.sum_le_sum fun n _ => hcell n).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (azDipole_sum_cells_le (azDipole_integrable_normSq u)
    (fun x => vecNormSq_nonneg _) k F) (pow_nonneg hk.le d)

/-- The sum over cells of scale `L' < k ≤ m - 1` (09:382), from the energy and shell bounds. -/
private theorem azDipole_cells_large (hd : d ≠ 0) {L' m k : ℤ} (h1 : L' < k) (h2 : k ≤ m - 1)
    {z : Vec d} (hz : ‖z‖ ≤ 2 / 3 * (3 : ℝ) ^ (m - 2)) {U : Set (Vec d)}
    (hUdef : U = openCubeSet (originCube d m)) (u : H1Function U) {K : ℝ} (hK : 0 ≤ K)
    (hE : ∫ x in U, vecNormSq (u.grad x) ≤ 9 / 4 / ((3 : ℝ) ^ L') ^ d)
    (hS : ∀ t : ℤ, 2 ≤ t → t ≤ m + 1 - L' →
      ∫ x in (U ∩ Metric.ball z ((3 : ℝ) ^ (L' + t) / 2)) \
          Metric.ball z ((3 : ℝ) ^ (L' + t - 1) / 2), vecNormSq (u.grad x) ≤
        K / ((3 : ℝ) ^ (L' + t)) ^ d)
    (F : Finset (Fin d → ℤ)) :
    ∑ n ∈ F, (∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U,
        Real.sqrt (vecNormSq (u.grad x))) ^ 2 ≤
      (4 * (Real.sqrt (9 / 4 * 3 ^ d) + Real.sqrt K) ^ 2 + 2 * K) * (1 + (k - L' : ℝ)) ^ 2 := by
  classical
  have hUm : MeasurableSet U := hUdef ▸ (isOpen_openCubeSet _).measurableSet
  set h : Vec d → ℝ := fun x => Real.sqrt (vecNormSq (u.grad x)) with hh
  set M := Real.sqrt (9 / 4 * 3 ^ d) + Real.sqrt K with hM
  set V : ℕ → Set (Vec d) := fun j => U ∩ Metric.ball z ((3 : ℝ) ^ (L' + j) / 2) with hV
  have hVU : ∀ j, V j ⊆ U := fun j => Set.inter_subset_left
  have hVm : ∀ j, MeasurableSet (V j) := fun j => hUm.inter measurableSet_ball
  have hVmono : Monotone V := fun i j hij => Set.inter_subset_inter_right _
    (Metric.ball_subset_ball (by
      have : (3 : ℝ) ^ (L' + i) ≤ 3 ^ (L' + j) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith))
  have htel : ∀ (g : Vec d → ℝ), IntegrableOn g U → ∀ a b : ℕ, a ≤ b →
      ∫ x in V b \ V a, g x = ∑ j ∈ Finset.Ico a b, ∫ x in V (j + 1) \ V j, g x := by
    intro g hg a b hab
    have hd' : ∀ i j : ℕ, i ≤ j → ∫ x in V j \ V i, g x =
        (∫ x in V j, g x) - ∫ x in V i, g x := fun i j hij =>
      setIntegral_sdiff (hVm i) (hg.mono_set (hVU j)) (hVmono hij)
    simp only [hd' _ _ (Nat.le_succ _), hd' a b hab]
    exact (Finset.sum_Ico_sub (fun j => ∫ x in V j, g x) hab).symm
  have hhi : IntegrableOn h U := by
    have : IsFiniteMeasure (volume.restrict U) := hUdef ▸
      (isOpenBoundedConvexDomain_openCubeSet (originCube d m)).isFiniteMeasure_restrict_volume
    exact (azDipole_memLp_norm u).integrable one_le_two
  have hh0 : ∀ x, 0 ≤ h x := fun x => Real.sqrt_nonneg _
  have hEi := azDipole_integrable_normSq u
  have hshell : ∀ j : ℕ, 1 ≤ j → (j : ℤ) + 1 ≤ m + 1 - L' →
      ∫ x in V (j + 1) \ V j, vecNormSq (u.grad x) ≤ K / ((3 : ℝ) ^ (L' + (j + 1))) ^ d := by
    intro j hj hjm
    have := hS (j + 1) (by omega) hjm
    have hset : V (j + 1) \ V j = (U ∩ Metric.ball z ((3 : ℝ) ^ (L' + ((j : ℤ) + 1)) / 2)) \
        Metric.ball z ((3 : ℝ) ^ (L' + ((j : ℤ) + 1) - 1) / 2) := by
      simp only [hV, Nat.cast_add, Nat.cast_one, Set.inter_sdiff_assoc,
        show L' + ((j : ℤ) + 1) - 1 = L' + j by ring]
      ext x
      simp only [Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rwa [hset]
  have hV1 : ∫ x in V 1, h x ≤ Real.sqrt (9 / 4 * 3 ^ d) := by
    have h3 : (0 : ℝ) < 3 ^ (L' + 1) := by positivity
    have hsq := azDipole_sq_integral_norm_le u (hVU 1) (z := z) h3
      (by simp only [hV, Nat.cast_one]; exact Set.inter_subset_right)
    refine Real.le_sqrt_of_sq_le (hsq.trans ?_)
    have hm : ∫ x in V 1, vecNormSq (u.grad x) ≤ 9 / 4 / ((3 : ℝ) ^ L') ^ d :=
      (setIntegral_mono_set hEi (Eventually.of_forall fun x => vecNormSq_nonneg _)
        (Eventually.of_forall (hVU 1))).trans hE
    refine (mul_le_mul_of_nonneg_left hm (pow_nonneg h3.le d)).trans_eq ?_
    rw [zpow_add_one₀ (by norm_num), mul_pow]
    field_simp
  have hS1 : ∀ j : ℕ, 1 ≤ j → (j : ℤ) + 1 ≤ m + 1 - L' →
      ∫ x in V (j + 1) \ V j, h x ≤ Real.sqrt K := by
    intro j hj hjm
    have h3 : (0 : ℝ) < 3 ^ (L' + (j + 1)) := by positivity
    have hsub : V (j + 1) \ V j ⊆ Metric.ball z ((3 : ℝ) ^ (L' + (j + 1)) / 2) := by
      refine Set.sdiff_subset.trans ?_
      simp only [hV, Nat.cast_add, Nat.cast_one]
      exact Set.inter_subset_right
    have hsq := azDipole_sq_integral_norm_le u (A := V (j + 1) \ V j)
      (Set.sdiff_subset.trans (hVU _)) (z := z) h3 hsub
    refine Real.le_sqrt_of_sq_le (hsq.trans ?_)
    refine (mul_le_mul_of_nonneg_left (hshell j hj hjm) (pow_nonneg h3.le d)).trans_eq ?_
    field_simp
  -- the two cut-off scales
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = k + 1 - L' := ⟨(k + 1 - L').toNat, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = m + 1 - L' := ⟨(m + 1 - L').toNat, by omega⟩
  have hk : (0 : ℝ) < 3 ^ k := by positivity
  have hVa : L' + (a : ℤ) = k + 1 := by omega
  have hVN : L' + ((a + 1 : ℕ) : ℤ) = k + 2 := by push_cast; omega
  have hVb : V b = U := by
    refine Set.inter_eq_left.mpr (fun x hx => ?_)
    rw [hUdef, azDipole_originCube_eq_ball, Metric.mem_ball, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_eq_norm, show L' + (b : ℤ) = m + 1 by omega,
      zpow_add_one₀ (by norm_num)]
    have h9 : (3 : ℝ) ^ (m - 2) = (3 : ℝ) ^ m / 9 := by
      rw [zpow_sub₀ (by norm_num)]; norm_num
    have : (0 : ℝ) < 3 ^ m := by positivity
    linarith [norm_sub_le x z]
  set near : (Fin d → ℤ) → Prop := fun n =>
    (openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ Metric.ball z ((3 : ℝ) ^ (k + 1) / 2)).Nonempty
    with hnear
  rw [← Finset.sum_filter_add_sum_filter_not F near]
  have hNear : ∑ n ∈ F with near n,
      (∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U, h x) ^ 2 ≤
        4 * M ^ 2 * (1 + (k - L' : ℝ)) ^ 2 := by
    have hcell : ∀ n, near n → openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U =
        openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ V (a + 1) := by
      intro n ⟨y, hy, hyz⟩
      refine Set.Subset.antisymm (fun x hx => ⟨hx.1, hx.2, ?_⟩)
        (Set.inter_subset_inter_right _ (hVU _))
      have hxy : dist x y < 3 ^ k := by
        rw [dist_pi_lt_iff hk]
        intro i
        have p := hx.1 i
        have q := hy i
        simp only [cubeScaleFactor] at p q
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [p.1, p.2, q.1, q.2]
      rw [Metric.mem_ball] at hyz ⊢
      rw [zpow_add_one₀ (by norm_num)] at hyz
      rw [hVN, zpow_add₀ (by norm_num)]
      linarith [dist_triangle x y z]
    have hsum : ∑ n ∈ F with near n, ∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U, h x ≤
        ∫ x in V (a + 1), h x := by
      rw [Finset.sum_congr rfl fun n hn => by rw [hcell n (Finset.mem_filter.mp hn).2]]
      exact azDipole_sum_cells_le (hhi.mono_set (hVU _)) hh0 k _
    have hVint : ∫ x in V (a + 1), h x ≤ M * (a + 1 : ℕ) := by
      have hsplit := htel h hhi 1 (a + 1) (by omega)
      rw [setIntegral_sdiff (hVm 1) (hhi.mono_set (hVU _)) (hVmono (by omega))] at hsplit
      have hs := Finset.sum_le_card_nsmul (Finset.Ico 1 (a + 1))
        (fun j => ∫ x in V (j + 1) \ V j, h x) (Real.sqrt K) fun j hj => by
          rw [Finset.mem_Ico] at hj
          exact hS1 j hj.1 (by omega)
      rw [Nat.card_Ico, nsmul_eq_mul, Nat.add_sub_cancel] at hs
      have e1 := Real.sqrt_nonneg (9 / 4 * 3 ^ d : ℝ)
      have e2 := Real.sqrt_nonneg K
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      push_cast
      rw [hM]
      nlinarith [mul_nonneg e1 ha0]
    have haR : ((a + 1 : ℕ) : ℝ) ≤ 2 * (1 + (k - L' : ℝ)) := by
      have : ((a + 1 : ℕ) : ℤ) ≤ 2 * (1 + (k - L')) := by push_cast; omega
      exact_mod_cast this
    have hnn : ∀ n : Fin d → ℤ, 0 ≤ ∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U, h x :=
      fun n => integral_nonneg hh0
    refine (Finset.sum_sq_le_sq_sum_of_nonneg fun n _ => hnn n).trans ?_
    have hM0 : 0 ≤ M := by positivity
    refine (pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => hnn n)
      (hsum.trans (hVint.trans (mul_le_mul_of_nonneg_left haR hM0))) 2).trans_eq ?_
    ring
  have hFar : ∑ n ∈ F with ¬near n,
      (∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U, h x) ^ 2 ≤ 2 * K := by
    have hcell : ∀ n, ¬near n → openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U =
        openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ (V b \ V a) := by
      intro n hn
      rw [hVb]
      refine Set.Subset.antisymm (fun x hx => ⟨hx.1, hx.2, fun hxa => hn ⟨x, hx.1, ?_⟩⟩)
        (Set.inter_subset_inter_right _ Set.sdiff_subset)
      rw [← hVa]
      exact hxa.2
    have hsum : ∑ n ∈ F with ¬near n,
          (∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U, h x) ^ 2 ≤
        ((3 : ℝ) ^ k) ^ d * ∫ x in V b \ V a, vecNormSq (u.grad x) := by
      have hsub : V b \ V a ⊆ U := Set.sdiff_subset.trans (hVU _)
      have hcells : ∀ n : Fin d → ℤ, ¬near n →
          (∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U, h x) ^ 2 ≤
            ((3 : ℝ) ^ k) ^ d * ∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ (V b \ V a),
              vecNormSq (u.grad x) := by
        intro n hn
        rw [hcell n hn]
        refine azDipole_sq_integral_norm_le u (Set.inter_subset_right.trans hsub)
          (z := fun i => (n i : ℝ) * 3 ^ k) hk (Set.inter_subset_left.trans fun x hx => ?_)
        rw [Metric.mem_ball, dist_pi_lt_iff (half_pos hk)]
        intro i
        have p := hx i
        simp only [cubeScaleFactor] at p
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [p.1, p.2]
      refine (Finset.sum_le_sum fun n hn => hcells n (Finset.mem_filter.mp hn).2).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (azDipole_sum_cells_le (hEi.mono_set hsub)
        (fun x => vecNormSq_nonneg _) k _) (pow_nonneg hk.le d)
    refine hsum.trans ?_
    rw [htel _ hEi a b (by omega), Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
    have hterm : ∀ i ∈ Finset.range (b - a),
        ((3 : ℝ) ^ k) ^ d * ∫ x in V (a + i + 1) \ V (a + i), vecNormSq (u.grad x) ≤
          K * (1 / 3) ^ i := by
      intro i hi
      rw [Finset.mem_range] at hi
      refine (mul_le_mul_of_nonneg_left (hshell (a + i) (by omega) (by omega))
        (pow_nonneg hk.le d)).trans ?_
      have hexp : (3 : ℝ) ^ (L' + (((a + i : ℕ) : ℤ) + 1)) = 3 ^ k * 3 ^ (i + 2) := by
        rw [← zpow_natCast (3 : ℝ) (i + 2), ← zpow_add₀ (by norm_num)]
        congr 1
        push_cast
        omega
      have h3 : (3 : ℝ) ^ i ≤ (3 ^ (i + 2)) ^ d :=
        (pow_le_pow_right₀ (by norm_num) (by omega)).trans (le_self_pow₀
          (one_le_pow₀ (by norm_num)) hd)
      rw [hexp, mul_pow, one_div, inv_pow, ← div_eq_mul_inv]
      have : ((3 : ℝ) ^ k) ^ d * (K / (((3 : ℝ) ^ k) ^ d * (3 ^ (i + 2)) ^ d)) =
          K / (3 ^ (i + 2)) ^ d := by field_simp
      rw [this]
      exact div_le_div_of_nonneg_left hK (by positivity) h3
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, mul_comm 2 K]
    refine mul_le_mul_of_nonneg_left ?_ hK
    exact (summable_geometric_two.sum_le_tsum _ fun _ _ => by positivity).trans'
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by norm_num) (by norm_num) i)
      |>.trans_eq tsum_geometric_two
  have hk1 : (1 : ℝ) ≤ (1 + (k - L' : ℝ)) ^ 2 := by
    have : (L' : ℝ) ≤ k := by exact_mod_cast h1.le
    exact one_le_pow₀ (by linarith)
  have := le_mul_of_one_le_right (show 0 ≤ 2 * K by positivity) hk1
  linarith

/-- **The dipole bound** (AZ Lemma `l.two.dipole`, 09:364-372). -/
theorem azDipole_bound (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ L' m : ℤ, L' ≤ m - 2 → ∀ z' : Vec d,
      ‖z'‖ ≤ 2 / 3 * (3 : ℝ) ^ (m - 2) → ∀ e : Vec d, vecNormSq e = 1 →
      ∀ φ : H10Function (openCubeSet (originCube d m)),
        (∀ v : H10Function (openCubeSet (originCube d m)),
          ∫ x in openCubeSet (originCube d m),
              vecDot (φ.toH1Function.grad x) (v.toH1Function.grad x) =
            ∫ x in z' +ᵥ openCubeSet (originCube d L'),
              12 * (3 : ℝ) ^ (-(((d : ℤ) + 2) * L')) * vecDot e (x - z') * v x) →
        (∫ x in openCubeSet (originCube d m), vecNormSq (φ.toH1Function.grad x) ≤
            C * (3 : ℝ) ^ (-((d : ℤ) * L'))) ∧
        (∀ t : ℤ, 2 ≤ t → t ≤ m + 1 - L' →
          ∫ x in (openCubeSet (originCube d m) ∩ (z' +ᵥ openCubeSet (originCube d (L' + t)))) \
              (z' +ᵥ openCubeSet (originCube d (L' + t - 1))),
              vecNormSq (φ.toH1Function.grad x) ≤
            C * (3 : ℝ) ^ (-((d : ℤ) * (L' + t)))) ∧
        (∀ k : ℤ, k ≤ L' → ∀ F : Finset (Fin d → ℤ),
          ∑ n ∈ F, (∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ openCubeSet (originCube d m),
              Real.sqrt (vecNormSq (φ.toH1Function.grad x))) ^ 2 ≤
            C * (3 : ℝ) ^ (-((d : ℤ) * (L' - k)))) ∧
        (∀ k : ℤ, L' < k → k ≤ m - 1 → ∀ F : Finset (Fin d → ℤ),
          ∑ n ∈ F, (∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ openCubeSet (originCube d m),
              Real.sqrt (vecNormSq (φ.toH1Function.grad x))) ^ 2 ≤
            C * (1 + (k - L' : ℝ)) ^ 2) ∧
        (∀ γ : ℝ, 0 ≤ γ → ∀ L : ℤ, L' ≤ L → L ≤ m - 1 →
          ∀ J : Finset ℤ, (∀ k ∈ J, k ≤ L) → ∀ F : ℤ → Finset (Fin d → ℤ),
            ∑ k ∈ J, (3 : ℝ) ^ (2 * γ * k) *
                ∑ n ∈ F k, (∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩
                  openCubeSet (originCube d m),
                    Real.sqrt (vecNormSq (φ.toH1Function.grad x))) ^ 2 ≤
              C * (3 : ℝ) ^ (2 * γ * L) * (1 + (L - L' : ℝ)) ^ 3) := by
  rcases eq_or_ne d 0 with rfl | hd
  · exact ⟨1, one_pos, fun _ _ _ _ _ e he => by simp [vecNormSq, vecDot] at he⟩
  have : NeZero d := ⟨hd⟩
  obtain ⟨K₀, hK₀, hshell⟩ := azDipole_shell d
  set K : ℝ := K₀ * 3 ^ d with hKdef
  have hK : 0 < K := by positivity
  set C₂ : ℝ := 4 * (Real.sqrt (9 / 4 * 3 ^ d) + Real.sqrt K) ^ 2 + 2 * K with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set C : ℝ := 6 + K + C₂ with hC
  refine ⟨C, by positivity, ?_⟩
  intro L' m hLm z' hz e he
  set U := openCubeSet (originCube d m) with hUdef
  intro φ hφ
  set s : ℝ := (3 : ℝ) ^ L' with hs
  have hs0 : 0 < s := by positivity
  have hsm : 3 * s ≤ (3 : ℝ) ^ m := by
    rw [hs, mul_comm, ← zpow_add_one₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hW : Metric.ball z' (s / 2) ⊆ U := azDipole_ball_subset hz (by linarith)
  have hφ' : ∀ v : H10Function U,
      ∫ x in U, vecDot (φ.toH1Function.grad x) (v.toH1Function.grad x) =
        ∫ x in Metric.ball z' (s / 2), 12 / s ^ (d + 2) * vecDot e (x - z') * v x := by
    intro v
    rw [hφ v, azDipole_cube_eq_ball, ← hs]
    simp only [azDipole_coeff, ← hs]
  have hE := azDipole_energy hs0 hW he φ hφ'
  have hS : ∀ t : ℤ, 2 ≤ t → t ≤ m + 1 - L' →
      ∫ x in (U ∩ Metric.ball z' ((3 : ℝ) ^ (L' + t) / 2)) \
          Metric.ball z' ((3 : ℝ) ^ (L' + t - 1) / 2), vecNormSq (φ.toH1Function.grad x) ≤
        K / ((3 : ℝ) ^ (L' + t)) ^ d := by
    intro t ht htm
    have hR : 3 * s ≤ (3 : ℝ) ^ (L' + t - 1) := by
      rw [hs, mul_comm, ← zpow_add_one₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    refine (hshell m z' hz s _ hs0 hR (zpow_le_zpow_right₀ (by norm_num) (by omega)) e he φ hφ' _
      (((isOpen_openCubeSet _).measurableSet.inter measurableSet_ball).diff measurableSet_ball)
      (Set.sdiff_subset.trans Set.inter_subset_left) Set.disjoint_sdiff_left).trans_eq ?_
    rw [zpow_sub_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_pow, inv_pow, hKdef]
    field_simp
  have hsmall : ∀ k : ℤ, k ≤ L' → ∀ F : Finset (Fin d → ℤ),
      ∑ n ∈ F, (∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U,
          Real.sqrt (vecNormSq (φ.toH1Function.grad x))) ^ 2 ≤
        9 / 4 * (3 : ℝ) ^ (-((d : ℤ) * (L' - k))) := by
    intro k _ F
    refine (azDipole_cells_small φ.toH1Function k F).trans
      ((mul_le_mul_of_nonneg_left hE (by positivity)).trans_eq ?_)
    rw [azDipole_zpow_neg, zpow_sub₀ (by norm_num), div_pow, ← hs]
    field_simp
  have hlarge : ∀ k : ℤ, L' < k → k ≤ m - 1 → ∀ F : Finset (Fin d → ℤ),
      ∑ n ∈ F, (∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U,
          Real.sqrt (vecNormSq (φ.toH1Function.grad x))) ^ 2 ≤
        C₂ * (1 + (k - L' : ℝ)) ^ 2 := fun k h1 h2 F =>
    azDipole_cells_large hd h1 h2 hz hUdef φ.toH1Function hK.le hE hS F
  have hCle : 9 / 4 ≤ C := by linarith
  have hC₂le : C₂ ≤ C := by linarith
  refine ⟨?_, ?_, fun k hk F => (hsmall k hk F).trans ?_, fun k h1 h2 F =>
    (hlarge k h1 h2 F).trans (mul_le_mul_of_nonneg_right hC₂le (sq_nonneg _)), ?_⟩
  · refine hE.trans ?_
    rw [azDipole_zpow_neg, ← hs, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hCle (by positivity)
  · intro t ht htm
    rw [azDipole_cube_eq_ball, azDipole_cube_eq_ball, azDipole_zpow_neg, ← div_eq_mul_inv]
    exact (hS t ht htm).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · exact mul_le_mul_of_nonneg_right hCle (by positivity)
  intro γ hγ L hL hLm' J hJ F
  have hLR : (L' : ℝ) ≤ L := by exact_mod_cast hL
  set P : ℝ := (3 : ℝ) ^ (2 * γ * L) with hP
  set Q : ℝ := 1 + (L - L' : ℝ) with hQ
  have hQ1 : 1 ≤ Q := by linarith
  have hmono : ∀ k : ℤ, k ≤ L → (3 : ℝ) ^ (2 * γ * k) ≤ P := fun k hk =>
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity))
  rw [← Finset.sum_filter_add_sum_filter_not J (· ≤ L')]
  -- scales below `L'`: a geometric series
  have hlow : ∑ k ∈ J with k ≤ L', (3 : ℝ) ^ (2 * γ * k) *
      ∑ n ∈ F k, (∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U,
        Real.sqrt (vecNormSq (φ.toH1Function.grad x))) ^ 2 ≤ P * (9 / 2) := by
    have hterm : ∀ k ∈ J.filter (· ≤ L'), (3 : ℝ) ^ (2 * γ * k) *
        ∑ n ∈ F k, (∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U,
          Real.sqrt (vecNormSq (φ.toH1Function.grad x))) ^ 2 ≤
          P * (9 / 4) * (1 / 2) ^ (L' - k).toNat := by
      intro k hk
      rw [Finset.mem_filter] at hk
      rw [mul_assoc P]
      refine mul_le_mul (hmono k (hJ k hk.1)) ((hsmall k hk.2 (F k)).trans ?_)
        (Finset.sum_nonneg fun n _ => sq_nonneg _) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have hj : L' - k = ((L' - k).toNat : ℤ) := by omega
      have h3 : (3 : ℝ) ^ (-((d : ℤ) * (L' - k))) ≤ 3 ^ (-((L' - k).toNat : ℤ)) := by
        refine zpow_le_zpow_right₀ (by norm_num) (neg_le_neg ?_)
        rw [← hj]
        exact le_mul_of_one_le_left (by omega) (by omega)
      rw [zpow_neg _ ((L' - k).toNat : ℤ), zpow_natCast, ← inv_pow] at h3
      exact h3.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hinj : Set.InjOn (fun k : ℤ => (L' - k).toNat) (J.filter (· ≤ L')) := by
      intro a ha b hb hab
      rw [Finset.coe_filter] at ha hb
      have ha' := ha.2
      have hb' := hb.2
      simp only at hab
      omega
    have hgeom : ∑ k ∈ J with k ≤ L', (1 / 2 : ℝ) ^ (L' - k).toNat ≤ 2 := by
      rw [← Finset.sum_image (f := fun i : ℕ => (1 / 2 : ℝ) ^ i) hinj]
      exact (summable_geometric_two.sum_le_tsum _ fun _ _ => by positivity).trans_eq
        tsum_geometric_two
    refine (mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq ?_
    ring
  -- scales in `(L', L]`
  have hhigh : ∑ k ∈ J with ¬k ≤ L', (3 : ℝ) ^ (2 * γ * k) *
      ∑ n ∈ F k, (∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U,
        Real.sqrt (vecNormSq (φ.toH1Function.grad x))) ^ 2 ≤ P * C₂ * Q ^ 3 := by
    have hterm : ∀ k ∈ J.filter (¬· ≤ L'), (3 : ℝ) ^ (2 * γ * k) *
        ∑ n ∈ F k, (∫ x in openCubeSet (⟨k, n⟩ : TriadicCube d) ∩ U,
          Real.sqrt (vecNormSq (φ.toH1Function.grad x))) ^ 2 ≤ P * (C₂ * Q ^ 2) := by
      intro k hk
      rw [Finset.mem_filter, not_le] at hk
      have hkL := hJ k hk.1
      refine mul_le_mul (hmono k hkL) ((hlarge k hk.2 (by omega) (F k)).trans ?_)
        (Finset.sum_nonneg fun n _ => sq_nonneg _) (by positivity)
      have hkR : (L' : ℝ) ≤ k := by exact_mod_cast hk.2.le
      have hkLR : (k : ℝ) ≤ L := by exact_mod_cast hkL
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by linarith) (by linarith) 2) hC₂0
    have hcard : ((J.filter (¬· ≤ L')).card : ℝ) ≤ Q := by
      have hsub : J.filter (¬· ≤ L') ⊆ Finset.Ioc L' L := fun k hk => by
        rw [Finset.mem_filter, not_le] at hk
        exact Finset.mem_Ioc.mpr ⟨hk.2, hJ k hk.1⟩
      have h := Finset.card_le_card hsub
      rw [Int.card_Ioc] at h
      have h' : (((J.filter (¬· ≤ L')).card : ℕ) : ℤ) ≤ 1 + (L - L') := by omega
      rw [hQ]
      exact_mod_cast h'
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    ring
  have hP0 : 0 ≤ P := by positivity
  have hQ3 : 1 ≤ Q ^ 3 := one_le_pow₀ hQ1
  have h92 : P * (9 / 2) ≤ P * (9 / 2) * Q ^ 3 :=
    le_mul_of_one_le_right (by positivity) hQ3
  have hCC : (9 / 2 + C₂) * (P * Q ^ 3) ≤ C * (P * Q ^ 3) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

end AnomalousScaling.TwoLevel
