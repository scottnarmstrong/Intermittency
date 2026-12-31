module

public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.Pullback.Measurable
public import IntermittentField.Exponents.Oscillation.Sum.Pointwise
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.HomogDet.Besov
import IntermittentField.Corollaries.DissPair.Avg
import Mathlib.Analysis.SpecificLimits.Normed
import ScalarMultifractal.Cells.Mass
import ScalarMultifractal.Points.Similarity.Neighbours

/-!
# The oscillation on one cube, from the cell gradients and the mass

Source: `sections/08-points.tex:45-48` (Step 3 of the proof of Proposition 8.1). On a cube `V` of scale `j - N`
centred at a lattice point of scale `-N`, the subcubes of depth `n ≥ j` are lattice cells. If the squared gradient of
every cell of scale `-l`, `l ≥ N + k`, is at most `A (l + 3)^24 3^{γ l}` times its mass density, then the mean-square
oscillation of `u` on `V` is at most a constant times the mean of the squared gradients at depth `k + j`, plus
`A (N + 3)^24 3^{γ N - k}` times the mass density of `V`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open scoped ENNReal Pointwise

namespace ScalarMultifractal.Points

variable {d : ℕ}

/-- A subcube of `c + □_i` as a translate. -/
private theorem subcube_eq (c : Vec d) (R : TriadicCube d) :
    cube (c + latticePt R.scale R.index) R.scale = c +ᵥ openCubeSet R := by
  rw [openCubeSet_eq_cube, cube, cube, vadd_vadd]
  rfl

private theorem subcube_subset (c : Vec d) {i : ℤ} {n : ℕ} {R : TriadicCube d}
    (hR : R ∈ descendantsAtDepth (originCube d i) n) :
    cube (c + latticePt R.scale R.index) R.scale ⊆ cube c i := by
  rw [subcube_eq, cube]
  exact Set.vadd_set_mono (openCubeSet_subset_of_mem_descendantsAtDepth hR)

/-- The subcubes of depth `n` of a cube of scale `j - N` centred at a lattice point of scale `-N` are lattice cells. -/
private theorem subcube_index {N j n l : ℕ} (hl : l + j = N + n) (hN : N ≤ l) (w : Fin d → ℤ) {R : TriadicCube d}
    (hR : R ∈ descendantsAtDepth (originCube d (-(N : ℤ) + j)) n) :
    R.scale = -(l : ℤ) ∧ latticePt (-(N : ℤ)) w + latticePt R.scale R.index =
      latticePt (-(l : ℤ)) ((fun b ↦ (3 : ℤ) ^ (l - N) * w b) + R.index) := by
  have hs : R.scale = -(l : ℤ) := by
    rw [scale_eq_sub_of_mem_descendantsAtDepth hR]
    simp only [originCube]
    omega
  refine ⟨hs, ?_⟩
  rw [hs, Cells.latticePt_add_latticePt (by omega), show (-(N : ℤ) - -(l : ℤ)).toNat = l - N by omega]

/-- If the squared gradients of the cells of depth `n` are at most `a` times their mass densities, so is their mean. -/
private theorem ofReal_moment_le {u : Vec d → ℝ} {m : Measure (Vec d)} {c : Vec d} {i : ℤ} {n : ℕ} {a : ℝ≥0∞}
    (h : ∀ R ∈ descendantsAtDepth (originCube d i) n,
      ENNReal.ofReal (vecNormSq (cubeFaceGrad (c + latticePt R.scale R.index) R.scale u)) ≤
        a * (m (cube (c + latticePt R.scale R.index) R.scale) /
          volume (cube (c + latticePt R.scale R.index) R.scale))) :
    ENNReal.ofReal (exoscMoment u c i 2 n) ≤ a * (m (cube c i) / volume (cube c i)) := by
  set s := descendantsAtDepth (originCube d i) n with hs
  have hcard : (s.card : ℝ) = (3 : ℝ) ^ ((d : ℝ) * n) := by
    rw [hs, descendantsAtDepth_card, ← Nat.cast_mul, Real.rpow_natCast, pow_mul]
    push_cast
    ring
  have hc0 : (0 : ℝ) < s.card := by rw [hcard]; positivity
  have hcube := subcube_eq c
  have hvol : ∀ R ∈ s, volume (cube (c + latticePt R.scale R.index) R.scale) =
      volume (cube c i) / (s.card : ℝ≥0∞) := fun R hR ↦ by
    rw [Cells.volume_cube_eq_ofReal, Cells.volume_cube_eq_ofReal, scale_eq_sub_of_mem_descendantsAtDepth hR,
      ← ENNReal.ofReal_natCast s.card, ← ENNReal.ofReal_div_of_pos hc0, hcard, ← Real.rpow_sub (by norm_num)]
    congr 2
    simp only [originCube]
    push_cast
    ring
  have hsum : ∑ R ∈ s, m (cube (c + latticePt R.scale R.index) R.scale) ≤ m (cube c i) := by
    have hdisj : (s : Set (TriadicCube d)).PairwiseDisjoint fun R ↦ cube (c + latticePt R.scale R.index) R.scale :=
      fun R hR R' hR' hne ↦ by
        change Disjoint _ _
        beta_reduce
        rw [hcube, hcube]
        exact (Set.disjoint_vadd_set).2 (pairwiseDisjoint_openCubeSet_descendantsAtDepth _ n hR hR' hne)
    rw [← measure_biUnion_finset hdisj fun R _ ↦ (hcube R) ▸ (measurableSet_openCubeSet R).const_vadd c]
    exact measure_mono (Set.iUnion₂_subset fun R hR ↦ subcube_subset c hR)
  have e : ENNReal.ofReal (exoscMoment u c i 2 n) = (s.card : ℝ≥0∞)⁻¹ * ∑ R ∈ s,
      ENNReal.ofReal (vecNormSq (cubeFaceGrad (c + latticePt R.scale R.index) R.scale u)) := by
    have hsq (v : Vec d) : vecNorm v ^ (2 : ℝ) = vecNormSq v := by
      rw [Real.rpow_two, vecNorm_sq_eq_vecNormSq]
    simp only [exoscMoment, descendantsAverage, hsq]
    rw [ENNReal.ofReal_mul (inv_nonneg.2 hc0.le), ENNReal.ofReal_inv_of_pos hc0, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun R _ ↦ vecNormSq_nonneg _]
  have hn0 : (s.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc0.ne'
  rw [e]
  calc (s.card : ℝ≥0∞)⁻¹ * ∑ R ∈ s, ENNReal.ofReal (vecNormSq (cubeFaceGrad (c + latticePt R.scale R.index) R.scale u))
      ≤ (s.card : ℝ≥0∞)⁻¹ * ∑ R ∈ s, a * (m (cube (c + latticePt R.scale R.index) R.scale) *
          (s.card * (volume (cube c i))⁻¹)) := by
        gcongr with R hR
        refine (h R hR).trans_eq ?_
        rw [hvol R hR, div_eq_mul_inv, ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top _)) (Or.inl hn0),
          div_eq_mul_inv]
    _ = a * ((∑ R ∈ s, m (cube (c + latticePt R.scale R.index) R.scale)) *
          (((s.card : ℝ≥0∞)⁻¹ * s.card) * (volume (cube c i))⁻¹)) := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring
    _ ≤ a * (m (cube c i) / volume (cube c i)) := by
        rw [ENNReal.inv_mul_cancel hn0 (ENNReal.natCast_ne_top _), one_mul, div_eq_mul_inv]
        gcongr

/-- The series of the polynomial weights of the depths. -/
private theorem summable_weight (e : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ e * r ^ n := by
  have h : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ e * r ^ (n + 1) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ e * r ^ n) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one e (by rwa [Real.norm_of_nonneg hr0.le]))
  refine (h.mul_left r⁻¹).congr fun n ↦ ?_
  rw [Nat.cast_add_one, pow_succ r n]
  field_simp

/-- The weights of the depths `n ≥ k + j`. -/
private theorem weight_le {A γ : ℝ} (hA : 0 ≤ A) (hγ : 0 ≤ γ) (hγ4 : γ ≤ 1 / 4) {N j k n l : ℕ} (hn : k + j ≤ n)
    (hl : l + j = N + n) :
    ((3 : ℝ) ^ (-((2 + 1) / 2 : ℝ))) ^ n * (A * ((l : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * l)) ≤
      (((n : ℝ) + 1) ^ 24 * ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n) *
        (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-(k : ℝ))) := by
  have hl' : (l : ℝ) ≤ N + n := by exact_mod_cast (by omega : l ≤ N + n)
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
  have hN := Nat.cast_nonneg (α := ℝ) N
  have hn0 := Nat.cast_nonneg (α := ℝ) n
  have h1 : ((l : ℝ) + 3) ^ 24 ≤ (((n : ℝ) + 1) * ((N : ℝ) + 3)) ^ 24 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg hn0 hN]) 24
  have h2 : ((3 : ℝ) ^ (-((2 + 1) / 2 : ℝ))) ^ n * (3 : ℝ) ^ (γ * l) ≤
      ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n * ((3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-(k : ℝ))) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h3 := mul_le_mul_of_nonneg_left hl' hγ
    have h4 := mul_le_mul_of_nonneg_right hγ4 hn0
    linarith
  calc _ = A * ((l : ℝ) + 3) ^ 24 * (((3 : ℝ) ^ (-((2 + 1) / 2 : ℝ))) ^ n * (3 : ℝ) ^ (γ * l)) := by ring
    _ ≤ A * (((n : ℝ) + 1) * ((N : ℝ) + 3)) ^ 24 *
          (((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n * ((3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-(k : ℝ)))) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- **The main inequality on one cube.** The constant depends only on the dimension. -/
theorem exists_sq_cubeOscillation_le (d : ℕ) [NeZero d] : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {u : Vec d → ℝ}, Continuous u →
    ∀ (m : Measure (Vec d)) {A γ : ℝ}, 0 ≤ A → 0 ≤ γ → γ ≤ 1 / 4 → ∀ (N j k : ℕ) (w : Fin d → ℤ),
      cube (latticePt (-(N : ℤ)) w) (-(N : ℤ) + j) ⊆ cube 0 0 →
      (∀ l : ℕ, N + k ≤ l → ∀ z : Fin d → ℤ, cube (latticePt (-(l : ℤ)) z) (-(l : ℤ)) ⊆ cube 0 0 →
        ENNReal.ofReal (vecNormSq (cubeFaceGrad (latticePt (-(l : ℤ)) z) (-(l : ℤ)) u)) ≤
          ENNReal.ofReal (A * ((l : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * l)) *
            (m (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) / volume (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))))) →
      ENNReal.ofReal (cubeOscillation (cube (latticePt (-(N : ℤ)) w) (-(N : ℤ) + j)) (-(N : ℤ) + j) u) ^ (2 : ℝ) ≤
        ENNReal.ofReal C₀ * (ENNReal.ofReal (exoscMoment u (latticePt (-(N : ℤ)) w) (-(N : ℤ) + j) 2 (k + j)) +
          ENNReal.ofReal (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-(k : ℝ))) *
            (m (cube (latticePt (-(N : ℤ)) w) (-(N : ℤ) + j)) /
              volume (cube (latticePt (-(N : ℤ)) w) (-(N : ℤ) + j)))) := by
  obtain ⟨C₁, hC₁, H⟩ := exosc_osc_pow_le d
  set ρ : ℝ := (3 : ℝ) ^ (-((2 + 1) / 2 : ℝ)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  set a : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) ^ 24 * ((3 : ℝ) ^ (-(1 / 4 : ℝ))) ^ n with ha
  have ha0 (n : ℕ) : 0 ≤ a n := by positivity
  set K₀ : ℝ := C₁ ^ (2 : ℝ) * ((1 - (3 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ^ ((2 : ℝ) - 1) with hK₀
  have hK0 : 0 < K₀ := by
    have h1 : (3 : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    exact mul_pos (Real.rpow_pos_of_pos hC₁ _) (Real.rpow_pos_of_pos (inv_pos.2 (by linarith)) _)
  have hS := summable_geometric_of_lt_one hρ0.le hρ1
  set T : ℝ := ∑' n, ρ ^ n + ∑' n, a n with hT
  have hT1 : 0 < ∑' n, ρ ^ n := by rw [tsum_geometric_of_lt_one hρ0.le hρ1]; exact inv_pos.2 (by linarith)
  have hT2 : 0 ≤ ∑' n, a n := tsum_nonneg ha0
  refine ⟨K₀ * T, by positivity, fun {u} hu m {A γ} hA hγ hγ4 N j k w hV h ↦ ?_⟩
  set c := latticePt (-(N : ℤ)) w with hc
  set i : ℤ := -(N : ℤ) + j with hi
  set Mo := ENNReal.ofReal (exoscMoment u c i 2 (k + j)) with hMo
  set X := ENNReal.ofReal (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-(k : ℝ))) *
    (m (cube c i) / volume (cube c i)) with hX
  have hterm (n : ℕ) : ENNReal.ofReal (ρ ^ n * exoscMoment u c i 2 (max n (k + j))) ≤
      ENNReal.ofReal (ρ ^ n) * Mo + ENNReal.ofReal (a n) * X := by
    rw [ENNReal.ofReal_mul (by positivity)]
    rcases le_total n (k + j) with hn | hn
    · rw [max_eq_right hn]
      exact le_self_add
    · rw [max_eq_left hn]
      refine le_add_left ?_
      obtain ⟨l, hl⟩ : ∃ l : ℕ, l + j = N + n := ⟨N + n - j, by omega⟩
      have hm := ofReal_moment_le (u := u) (m := m) (c := c) (i := i) (n := n)
        (a := ENNReal.ofReal (A * ((l : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * l))) fun R hR ↦ by
          obtain ⟨hs, hz⟩ := subcube_index hl (by omega) w hR
          have hsub := (subcube_subset c hR).trans hV
          rw [hz, hs] at hsub ⊢
          exact h l (by omega) _ hsub
      calc ENNReal.ofReal (ρ ^ n) * ENNReal.ofReal (exoscMoment u c i 2 n)
          ≤ ENNReal.ofReal (ρ ^ n) * (ENNReal.ofReal (A * ((l : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * l)) *
              (m (cube c i) / volume (cube c i))) := by gcongr
        _ ≤ _ := by
            rw [hX, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (ha0 n)]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (weight_le hA hγ hγ4 hn hl)) _
  calc ENNReal.ofReal (cubeOscillation (cube c i) i u) ^ (2 : ℝ)
      ≤ ENNReal.ofReal K₀ * ∑' n : ℕ, ENNReal.ofReal (ρ ^ n * exoscMoment u c i 2 (max n (k + j))) :=
        H 2 le_rfl i c u hu (k + j)
    _ ≤ ENNReal.ofReal K₀ * ∑' n : ℕ, (ENNReal.ofReal (ρ ^ n) * Mo + ENNReal.ofReal (a n) * X) := by
        gcongr with n
        exact hterm n
    _ = ENNReal.ofReal K₀ * (ENNReal.ofReal (∑' n, ρ ^ n) * Mo + ENNReal.ofReal (∑' n, a n) * X) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
          ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hS, ENNReal.ofReal_tsum_of_nonneg ha0
            (summable_weight 24 (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)))]
    _ ≤ ENNReal.ofReal K₀ * (ENNReal.ofReal T * Mo + ENNReal.ofReal T * X) := by
        gcongr
        · exact le_add_of_nonneg_right hT2
        · exact le_add_of_nonneg_left hT1.le
    _ = _ := by rw [ENNReal.ofReal_mul hK0.le, ← mul_add, mul_assoc]

/-- The oscillation of a cube of scale `j - N` centred at a lattice point of scale `-N`, from its mass alone. -/
theorem exists_sq_cubeOscillation_le_mass (d : ℕ) [NeZero d] : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {u : Vec d → ℝ}, Continuous u →
    ∀ (m : Measure (Vec d)) {A γ : ℝ}, 0 ≤ A → 0 ≤ γ → γ ≤ 1 / 4 → ∀ (N j : ℕ) (w : Fin d → ℤ),
      cube (latticePt (-(N : ℤ)) w) (-(N : ℤ) + j) ⊆ cube 0 0 →
      (∀ l : ℕ, N ≤ l → ∀ z : Fin d → ℤ, cube (latticePt (-(l : ℤ)) z) (-(l : ℤ)) ⊆ cube 0 0 →
        ENNReal.ofReal (vecNormSq (cubeFaceGrad (latticePt (-(l : ℤ)) z) (-(l : ℤ)) u)) ≤
          ENNReal.ofReal (A * ((l : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * l)) *
            (m (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))) / volume (cube (latticePt (-(l : ℤ)) z) (-(l : ℤ))))) →
      ENNReal.ofReal (cubeOscillation (cube (latticePt (-(N : ℤ)) w) (-(N : ℤ) + j)) (-(N : ℤ) + j) u) ^ (2 : ℝ) ≤
        ENNReal.ofReal (C₀ * (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * N))) *
          (m (cube (latticePt (-(N : ℤ)) w) (-(N : ℤ) + j)) / volume (cube (latticePt (-(N : ℤ)) w) (-(N : ℤ) + j))) := by
  obtain ⟨C₀, hC₀, H⟩ := exists_sq_cubeOscillation_le d
  refine ⟨2 * C₀, by positivity, fun {u} hu m {A γ} hA hγ hγ4 N j w hV h ↦ ?_⟩
  refine (H hu m hA hγ hγ4 N j 0 w hV h).trans ?_
  set X := m (cube (latticePt (-(N : ℤ)) w) (-(N : ℤ) + j)) / volume (cube (latticePt (-(N : ℤ)) w) (-(N : ℤ) + j))
  have h1 : ENNReal.ofReal (exoscMoment u (latticePt (-(N : ℤ)) w) (-(N : ℤ) + j) 2 (0 + j)) ≤
      ENNReal.ofReal (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * N)) * X := by
    refine ofReal_moment_le fun R hR ↦ ?_
    obtain ⟨hs, hz⟩ := subcube_index (l := N) (by omega) le_rfl w hR
    have hsub := (subcube_subset (latticePt (-(N : ℤ)) w) hR).trans hV
    rw [hz, hs] at hsub ⊢
    exact h N le_rfl _ hsub
  calc _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * N)) * X +
        ENNReal.ofReal (A * ((N : ℝ) + 3) ^ 24 * (3 : ℝ) ^ (γ * N) * (3 : ℝ) ^ (-((0 : ℕ) : ℝ))) * X) := by
        gcongr
    _ = _ := by
        rw [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C₀),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        ring

/-- The powers `q ≤ 1` of the means of the squared gradients at depth `k + 2` of the enlarged cells `9Q ⊆ A_*`, against
those of all cells of `A_*` of scale `-(N + k)`. -/
theorem sum_moment_rpow_le (u : Vec d → ℝ) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (N k : ℕ) (S : Finset (Fin d → ℤ))
    (hS : ∀ z ∈ S, cube (latticePt (-(N : ℤ)) z) (-(N : ℤ) + (2 : ℕ)) ⊆ cube 0 (-2)) :
    ∑ z ∈ S, ENNReal.ofReal (exoscMoment u (latticePt (-(N : ℤ)) z) (-(N : ℤ) + (2 : ℕ)) 2 (k + 2)) ^ q ≤
      ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * (k + 2))) *
        ∑ y ∈ (finite_cellIndex d (-((N + k : ℕ) : ℤ)) (-2)).toFinset, ENNReal.ofReal
          (vecNormSq (cubeFaceGrad (latticePt (-((N + k : ℕ) : ℤ)) y) (-((N + k : ℕ) : ℤ)) u)) ^ q := by
  classical
  set D := descendantsAtDepth (originCube d (-(N : ℤ) + (2 : ℕ))) (k + 2) with hD
  set g : (Fin d → ℤ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal
    (vecNormSq (cubeFaceGrad (latticePt (-((N + k : ℕ) : ℤ)) y) (-((N + k : ℕ) : ℤ)) u)) with hg
  have hcard : (D.card : ℝ≥0∞) = ENNReal.ofReal ((3 : ℝ) ^ ((d : ℝ) * (k + 2))) := by
    rw [← ENNReal.ofReal_natCast]
    congr 1
    rw [hD, descendantsAtDepth_card, show (d : ℝ) * (k + 2) = ((d * (k + 2) : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul]
    push_cast
    ring
  have hc1 : (1 : ℝ) ≤ D.card := by exact_mod_cast (descendantsAtDepth_nonempty _ _).card_pos
  have h1 (z : Fin d → ℤ) : ENNReal.ofReal (exoscMoment u (latticePt (-(N : ℤ)) z) (-(N : ℤ) + (2 : ℕ)) 2 (k + 2)) ^ q ≤
      ∑ R ∈ D, g ((fun b ↦ (3 : ℤ) ^ (N + k - N) * z b) + R.index) ^ q := by
    refine le_trans (ENNReal.rpow_le_rpow ?_ hq.le) (rpow_sum_le D _ hq hq1)
    simp only [exoscMoment, descendantsAverage, Real.rpow_two, vecNorm_sq_eq_vecNormSq]
    rw [← ENNReal.ofReal_sum_of_nonneg fun R _ ↦ vecNormSq_nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    have h0 : ∑ R ∈ D, vecNormSq (cubeFaceGrad (latticePt (-(N : ℤ)) z + latticePt R.scale R.index) R.scale u) =
        ∑ R ∈ D, vecNormSq (cubeFaceGrad (latticePt (-((N + k : ℕ) : ℤ))
          ((fun b ↦ (3 : ℤ) ^ (N + k - N) * z b) + R.index)) (-((N + k : ℕ) : ℤ)) u) :=
      Finset.sum_congr rfl fun R hR ↦ by
        obtain ⟨hs, hz⟩ := subcube_index (l := N + k) (by omega) (by omega) z hR
        rw [hz, hs]
    rw [← hD, h0]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun R _ ↦ vecNormSq_nonneg _) (inv_le_one_of_one_le₀ hc1)
  calc _ ≤ ∑ z ∈ S, ∑ R ∈ D, g ((fun b ↦ (3 : ℤ) ^ (N + k - N) * z b) + R.index) ^ q :=
        Finset.sum_le_sum fun z _ ↦ h1 z
    _ = ∑ R ∈ D, ∑ z ∈ S, g ((fun b ↦ (3 : ℤ) ^ (N + k - N) * z b) + R.index) ^ q := Finset.sum_comm
    _ ≤ ∑ _R ∈ D, ∑ y ∈ (finite_cellIndex d (-((N + k : ℕ) : ℤ)) (-2)).toFinset, g y ^ q := by
        refine Finset.sum_le_sum fun R hR ↦ ?_
        have hinj : Function.Injective fun z : Fin d → ℤ ↦ (fun b ↦ (3 : ℤ) ^ (N + k - N) * z b) + R.index :=
          fun z z' h ↦ funext fun b ↦ mul_left_cancel₀ (pow_ne_zero _ three_ne_zero) (congrFun (add_right_cancel h) b)
        refine (Finset.sum_map S ⟨_, hinj⟩ fun y ↦ g y ^ q).symm.trans_le (Finset.sum_le_sum_of_subset fun y hy ↦ ?_)
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
        rw [Set.Finite.mem_toFinset]
        obtain ⟨hs, hz'⟩ := subcube_index (l := N + k) (by omega) (by omega) z hR
        refine IntermittentField.mem_cellIndex_iff_cube.2 (hS z hz (subcube_subset _ hR ?_))
        rw [hz', hs]
        exact Cells.latticePt_mem_cube _ _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]

end ScalarMultifractal.Points
