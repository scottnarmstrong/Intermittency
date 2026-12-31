module

public import AZCondensed.Defs.Interface.ShellTensor
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Algsuperdiff.Assumptions.ShellField.SequenceLaw
import AZCondensed.Fresh.Covariance2.Translation
import AZCondensed.Fresh.Covariance.CubeGeometry
import Algsuperdiff.Section3.Cutoff.Symmetry
import AZCondensed.Prelim.Cubes.Geometry

/-! Pointwise comparison of the infinite-volume unit shell and translated
Dirichlet problems. -/

public section

open MeasureTheory Homogenization Book.Ch02 Filter Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AZCondensed.Fresh.Covariance (mem_cube_and_margin_of_norm_le)
open scoped ENNReal Topology Matrix.Norms.Elementwise

namespace AZCondensed

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem covariance_eventually_cube_subset (z : Vec d) (m : ℤ) :
    ∀ᶠ n : ℕ in atTop, cube z m ⊆ cube (0 : Vec d) (n : ℤ) := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 3 by norm_num)
  filter_upwards [eventually_ge_atTop m.toNat,
    ht.eventually_ge_atTop (2 * ‖z‖ + (3 : ℝ) ^ m)] with n hn hr
  have hmn : m ≤ (n : ℤ) := (Int.self_le_toNat m).trans (Int.ofNat_le.mpr hn)
  apply (Prelim.cube_subset_cube_iff hmn z 0).2
  rw [sub_zero, zpow_natCast]
  linarith only [hr]

omit [NeZero d] in
private theorem covariance_continuous_operator_norm :
    Continuous (matrixOperatorNorm (d := d)) := by
  change Continuous (fun A : Mat d ↦ ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A‖)
  exact ((Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional).norm

/-- Equation (4.23). The locally uniform unit-shell limit is within the nested-cube error of the
unit-shell solution on any translated cube. -/
theorem one_shell_limit_comparison_of_inputs
    (e_g_fm_nested :
      ∃ C : ℝ, 0 < C ∧
      ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m k : ℤ), k ≤ m →
      ∀ x : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      ∀ (N : ℤ) (hQ : cube z m ⊆ cube (0 : Vec d) N),
      ∀ q : ℝ, 1 ≤ q →
      AEStronglyMeasurable (fun ω ↦ oneShellTensorAt 0 N (ω k) ⟨x.1, hQ x.2⟩ - oneShellTensorAt z m (ω k) x) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (oneShellTensorAt 0 N (ω k) ⟨x.1, hQ x.2⟩ - oneShellTensorAt z m (ω k) x))
        (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k) *
          (3 : ℝ) ^ (-(d : ℝ) * ((m : ℝ) - k) / 2))) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (W : (ℤ → ShellField d) → Vec d → Mat d),
    (∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
          dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε) →
    ∀ (z : Vec d) (m : ℤ), 0 ≤ m → ∀ x : Vec d, ‖x - z‖ ≤ (3 : ℝ) ^ m / 4 →
    ∀ hx : x ∈ cube z m,
    MemLp (fun ω ↦ matrixOperatorNorm (W ω x - oneShellTensorAt z m (ω 0) ⟨x, hx⟩)) 2
      M.P.toMeasure ∧
    eLpNorm (fun ω ↦ matrixOperatorNorm (W ω x - oneShellTensorAt z m (ω 0) ⟨x, hx⟩)) 2
      M.P.toMeasure ≤ ENNReal.ofReal (C * (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2)) := by
  obtain ⟨C, hC, hNested⟩ := e_g_fm_nested
  refine ⟨C * Real.sqrt 2, by positivity, ?_⟩
  intro γ cstar M hM hR W hW z m hm x hx hxQ
  obtain ⟨N, hN⟩ := eventually_atTop.1 (covariance_eventually_cube_subset z m)
  let A (n : ℕ) (ω : ℤ → ShellField d) : Mat d :=
    oneShellTensorAt 0 (n + N : ℕ) (ω 0)
      ⟨x, hN (n + N) (Nat.le_add_left N n) hxQ⟩ - oneShellTensorAt z m (ω 0) ⟨x, hxQ⟩
  let B (ω : ℤ → ShellField d) := W ω x - oneShellTensorAt z m (ω 0) ⟨x, hxQ⟩
  have hmargin := (mem_cube_and_margin_of_norm_le z x m hx).2
  have hA (n : ℕ) := hNested γ cstar M hM hR z m 0 hm ⟨x, hxQ⟩ hmargin
    (n + N : ℕ) (hN (n + N) (Nat.le_add_left N n)) 2 (by norm_num)
  have hlim : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun n ↦ A n ω) atTop (𝓝 (B ω)) := by
    filter_upwards [hW] with ω hω
    dsimp [A, B]
    apply Tendsto.sub _ tendsto_const_nhds
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨T, hT⟩ := eventually_atTop.1
      (hω.2 {x} isCompact_singleton ε hε)
    exact ⟨T, fun n hn ↦ hT (n + N) (hn.trans (Nat.le_add_right n N)) _ (mem_singleton x)⟩
  let f (n : ℕ) := fun ω ↦ matrixOperatorNorm (A n ω)
  let g := fun ω ↦ matrixOperatorNorm (B ω)
  have hf (n : ℕ) : AEStronglyMeasurable (f n) M.P.toMeasure :=
    covariance_continuous_operator_norm.comp_aestronglyMeasurable (hA n).1
  have hg_lim : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)) :=
    hlim.mono fun ω hω ↦ (covariance_continuous_operator_norm.continuousAt (x := B ω)).tendsto.comp hω
  have hg := aestronglyMeasurable_of_tendsto_ae atTop hf hg_lim
  have hbound : eLpNorm g 2 M.P.toMeasure ≤
      ENNReal.ofReal (C * Real.sqrt 2 * (3 : ℝ) ^ (-(d : ℝ) * (m : ℝ) / 2)) := by
    refine Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n ↦ ?_) hf hg hg_lim
    simpa only [ENNReal.ofReal_ofNat, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one, sub_zero]
      using (hA n).2
  have hmem : MemLp g 2 M.P.toMeasure := hbound.trans_lt ENNReal.ofReal_lt_top
  exact And.intro hmem hbound

private theorem covariance_rate_tendsto_zero (C : ℝ) :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C * (3 : ℝ) ^ (-(d : ℝ) * (n : ℝ) / 2)))
      atTop (𝓝 0) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let r : ℝ := (3 : ℝ) ^ (-(d : ℝ) / 2)
  have hr₀ : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul C
  have he (n : ℕ) : (3 : ℝ) ^ (-(d : ℝ) * (n : ℝ) / 2) = r ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  simpa only [he, mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht

/-- Lemma 4.3 (limit L2). The unit-shell solutions converge to the continuous limit in pointwise
`L²`, uniformly on each compact spatial set. -/
theorem one_shell_tendsto_l2_uniformly_on_compact_of_inputs
    (e_g_fm_nested :
      ∃ C : ℝ, 0 < C ∧
      ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m k : ℤ), k ≤ m →
      ∀ x : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      ∀ (N : ℤ) (hQ : cube z m ⊆ cube (0 : Vec d) N),
      ∀ q : ℝ, 1 ≤ q →
      AEStronglyMeasurable (fun ω ↦ oneShellTensorAt 0 N (ω k) ⟨x.1, hQ x.2⟩ - oneShellTensorAt z m (ω k) x) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (oneShellTensorAt 0 N (ω k) ⟨x.1, hQ x.2⟩ - oneShellTensorAt z m (ω k) x))
        (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k) *
          (3 : ℝ) ^ (-(d : ℝ) * ((m : ℝ) - k) / 2))) :
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (W : (ℤ → ShellField d) → Vec d → Mat d),
    (∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
          dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε) →
    ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ≥0∞),
      ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
        MemLp (fun ω ↦ matrixOperatorNorm (W ω x.1 - oneShellTensorAt 0 n (ω 0) x)) 2
          M.P.toMeasure ∧
        eLpNorm (fun ω ↦ matrixOperatorNorm (W ω x.1 - oneShellTensorAt 0 n (ω 0) x)) 2
          M.P.toMeasure < ε := by
  obtain ⟨C, _, h⟩ := one_shell_limit_comparison_of_inputs e_g_fm_nested
  intro γ cstar M hM hR W hW K hK ε hε
  have ht := covariance_rate_tendsto_zero (d := d) C
  filter_upwards [Fresh.Covariance.eventually_norm_le_cube_quarter_radius hK.isBounded,
    ht.eventually (gt_mem_nhds hε)] with n hn hnε x hx
  have hcomp := h γ cstar M hM hR W hW 0 n (Int.natCast_nonneg n) x.1
    (by simpa only [sub_zero] using hn x.1 hx) x.2
  exact ⟨hcomp.1, hcomp.2.trans_lt (by simpa only [Int.cast_natCast] using hnε)⟩

/-- Lemma 4.3 (limit increments). The infinite-volume unit-shell field is Lipschitz in spatial
displacement in the probability-space `L²` norm. -/
theorem one_shell_limit_increment_of_inputs
    (e_g_fresh_one_shell_increment :
      ∃ C : ℝ, 0 < C ∧
      ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m k : ℤ), k ≤ m →
      ∀ x y : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (y.1 - a)) →
      ∀ q : ℝ, 1 ≤ q →
      AEStronglyMeasurable (fun ω ↦ oneShellTensorAt z m (ω k) x - oneShellTensorAt z m (ω k) y) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (oneShellTensorAt z m (ω k) x - oneShellTensorAt z m (ω k) y))
        (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k) * (3 : ℝ) ^ (-k) *
          Book.Ch02.vecNorm (x.1 - y.1))) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (W : (ℤ → ShellField d) → Vec d → Mat d),
    (∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
          dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε) →
    ∀ x y : Vec d,
      MemLp (fun ω ↦ matrixOperatorNorm (W ω x - W ω y)) 2 M.P.toMeasure ∧
      eLpNorm (fun ω ↦ matrixOperatorNorm (W ω x - W ω y)) 2 M.P.toMeasure ≤
        ENNReal.ofReal (C * vecNorm (x - y)) := by
  obtain ⟨C, hC, hInc⟩ := e_g_fresh_one_shell_increment
  refine ⟨C * Real.sqrt 2, by positivity, ?_⟩
  intro γ cstar M hM hR W hW x y
  have K : IsCompact ({x, y} : Set (Vec d)) := isCompact_singleton.insert x
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Fresh.Covariance.eventually_norm_le_cube_quarter_radius K.isBounded)
  have hmargin (n : ℕ) (u : Vec d) (hu : u ∈ ({x, y} : Set (Vec d))) :=
    mem_cube_and_margin_of_norm_le (0 : Vec d) u (n + N : ℕ)
      (by simpa only [sub_zero] using hN (n + N) (Nat.le_add_left N n) u hu)
  have hx : x ∈ ({x, y} : Set (Vec d)) := mem_insert x _
  have hy : y ∈ ({x, y} : Set (Vec d)) := mem_insert_of_mem _ (mem_singleton y)
  let A (n : ℕ) (u : Vec d) (hu : u ∈ ({x, y} : Set (Vec d))) (ω : ℤ → ShellField d) :=
    oneShellTensorAt 0 (n + N : ℕ) (ω 0) ⟨u, (hmargin n u hu).1⟩
  have hA (n : ℕ) := hInc γ cstar M hM hR 0 (n + N : ℕ) 0 (Int.natCast_nonneg _)
    ⟨x, (hmargin n x hx).1⟩ ⟨y, (hmargin n y hy).1⟩
    (hmargin n x hx).2 (hmargin n y hy).2 2 (by norm_num)
  let f (n : ℕ) := fun ω ↦ matrixOperatorNorm (A n x hx ω - A n y hy ω)
  let g := fun ω ↦ matrixOperatorNorm (W ω x - W ω y)
  have hf (n : ℕ) : AEStronglyMeasurable (f n) M.P.toMeasure :=
    covariance_continuous_operator_norm.comp_aestronglyMeasurable (hA n).1
  have hlim : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hW] with ω hω
    have hu (u : Vec d) (hu : u ∈ ({x, y} : Set (Vec d))) :
        Tendsto (fun n ↦ A n u hu ω) atTop (𝓝 (W ω u)) := by
      refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
      obtain ⟨T, hT⟩ := eventually_atTop.1 (hω.2 _ K ε hε)
      exact ⟨T, fun n hn ↦ hT (n + N) (hn.trans (Nat.le_add_right n N)) _ hu⟩
    exact (covariance_continuous_operator_norm.continuousAt
      (x := W ω x - W ω y)).tendsto.comp ((hu x hx).sub (hu y hy))
  have hg := aestronglyMeasurable_of_tendsto_ae atTop hf hlim
  have hbound : eLpNorm g 2 M.P.toMeasure ≤
      ENNReal.ofReal (C * Real.sqrt 2 * vecNorm (x - y)) := by
    refine Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun n ↦ ?_) hf hg hlim
    simpa only [ENNReal.ofReal_ofNat, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one,
      neg_zero, zpow_zero] using (hA n).2
  have hmem : MemLp g 2 M.P.toMeasure := hbound.trans_lt ENNReal.ofReal_lt_top
  exact And.intro hmem hbound

/-- Lemma 4.3 (stationary W). At every point, the infinite-volume unit-shell field is the
sample-translated value of the field at the origin, almost surely. -/
theorem one_shell_limit_stationary_of_inputs
    (e_g_fm_nested :
      ∃ C : ℝ, 0 < C ∧
      ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (z : Vec d) (m k : ℤ), k ≤ m →
      ∀ x : cube z m,
      (∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x.1 - a)) →
      ∀ (N : ℤ) (hQ : cube z m ⊆ cube (0 : Vec d) N),
      ∀ q : ℝ, 1 ≤ q →
      AEStronglyMeasurable (fun ω ↦ oneShellTensorAt 0 N (ω k) ⟨x.1, hQ x.2⟩ - oneShellTensorAt z m (ω k) x) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (oneShellTensorAt 0 N (ω k) ⟨x.1, hQ x.2⟩ - oneShellTensorAt z m (ω k) x))
        (ENNReal.ofReal q) M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt q * (3 : ℝ) ^ (γ * k) *
          (3 : ℝ) ^ (-(d : ℝ) * ((m : ℝ) - k) / 2))) :
    ∀ (γ cstar : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (W : (ℤ → ShellField d) → Vec d → Mat d),
    (∀ᵐ ω ∂M.P.toMeasure, Continuous (W ω) ∧
      ∀ K : Set (Vec d), IsCompact K → ∀ ε > (0 : ℝ),
        ∀ᶠ n : ℕ in atTop, ∀ x : cube (0 : Vec d) (n : ℤ), x.1 ∈ K →
          dist (oneShellTensorAt 0 n (ω 0) x) (W ω x.1) < ε) →
    ∀ x : Vec d, ∀ᵐ ω ∂M.P.toMeasure,
      W ω x = W (ShellField.translateSequence x ω) 0 := by
  obtain ⟨C, _, hcomp⟩ := one_shell_limit_comparison_of_inputs e_g_fm_nested
  intro γ cstar M hM hR W hW x
  let T := ShellField.translateSequence x
  have hT : MeasurePreserving T M.P.toMeasure M.P.toMeasure :=
    ⟨ShellField.measurable_translateSequence x, Cutoff.sequenceLaw_stationary M x⟩
  have hc (z : Vec d) (n : ℕ) : z ∈ cube z (n : ℤ) :=
    (mem_cube_and_margin_of_norm_le z z n (by rw [sub_self, norm_zero]; positivity)).1
  let F (n : ℕ) (ω : ℤ → ShellField d) :=
    oneShellTensorAt x (n : ℤ) (ω 0) ⟨x, hc x n⟩
  let f (n : ℕ) (ω : ℤ → ShellField d) := matrixOperatorNorm (W ω x - F n ω)
  let g (ω : ℤ → ShellField d) := matrixOperatorNorm (W ω x - W (T ω) 0)
  have he (n : ℕ) := hcomp γ cstar M hM hR W hW x n (Int.natCast_nonneg n) x
    (by rw [sub_self, norm_zero]; positivity) (hc x n)
  have hf (n : ℕ) : AEStronglyMeasurable (f n) M.P.toMeasure :=
    (he n).1.aestronglyMeasurable
  have hlim : ∀ᵐ ω ∂M.P.toMeasure, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hT.quasiMeasurePreserving.ae hW] with ω hω
    have hu : Tendsto (fun n ↦ F n ω) atTop (𝓝 (W (T ω) 0)) := by
      refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hω.2 {0} isCompact_singleton ε hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [show F n ω = oneShellTensorAt 0 (n : ℤ) (T ω 0) ⟨0, hc 0 n⟩
        from one_shell_tensor_at_translate_center x n (ω 0)]
      exact hN n hn _ (mem_singleton 0)
    exact (covariance_continuous_operator_norm.continuousAt
      (x := W ω x - W (T ω) 0)).tendsto.comp (tendsto_const_nhds.sub hu)
  have hg := aestronglyMeasurable_of_tendsto_ae atTop hf hlim
  have hz : eLpNorm g 2 M.P.toMeasure = 0 := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_) zero_le
    apply Lp.eLpNorm_le_of_ae_tendsto _ hf hg hlim
    filter_upwards [(covariance_rate_tendsto_zero (d := d) C).eventually (gt_mem_nhds hε)]
      with n hn
    exact (he n).2.trans (by simpa only [Int.cast_natCast] using hn.le)
  filter_upwards [(eLpNorm_eq_zero_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)).1 hz] with ω hω
  have hzero : matrixOperatorNorm (W ω x - W (T ω) 0) = 0 := hω
  let L := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
  change ‖L (W ω x - W (T ω) 0)‖ = 0 at hzero
  have hmap : L (W ω x - W (T ω) 0) = L 0 :=
    (norm_eq_zero.mp hzero).trans (map_zero L).symm
  exact sub_eq_zero.mp (EquivLike.injective L hmap)

end AZCondensed
