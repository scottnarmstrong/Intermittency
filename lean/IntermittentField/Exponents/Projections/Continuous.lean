module

public import IntermittentField.Exponents.Projections.Face
public import IntermittentField.Exponents.Projections.FaceSeminorm
import IntermittentField.Exponents.Projections.Approx
import IntermittentField.Exponents.Projections.Sobolev
import AnomalousScaling.TwoLevel.Defs.Box

/-!
# Projection Poincaré inequality for continuous functions

Lemma 8.1 (08:43–49) for `f ∈ C(T̄)`: `exproj_poincare_cont`. The proof approximates `f` on the closed
cube by the face-exact `C¹` function `g_K` of `exists_contDiff_faceExact` (same `P_k∇` for `k ≤ K`,
`|∇g_K| ≤ ε 3^{K-i}`), applies the Sobolev case `exproj_poincare_h1` to `g_K`, and compares both
sides: the left side moves by `2ε` (the oscillation is `1`-Lipschitz for the sup norm, then Minkowski
over the descendants), the right side has equal terms up to depth `K` and a geometric tail
`≤ √d ε 3^{-i}/2` after it. `exproj_poincare_inviscid` reads the right side as cell-matrix averages
for the inviscid correctors.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

private theorem ae_normalizedCubeMeasure_of_openCubeSet {R : TriadicCube d} {p : Vec d → Prop}
    (h : ∀ x ∈ openCubeSet R, p x) : ∀ᵐ x ∂normalizedCubeMeasure R, p x := by
  have h1 : ∀ᵐ x ∂volume.restrict (openCubeSet R), p x :=
    (ae_restrict_iff' (isOpen_openCubeSet R).measurableSet).2 (Filter.Eventually.of_forall h)
  rw [← volume_restrict_cubeSet_eq_volume_restrict_openCubeSet] at h1
  exact Measure.ae_smul_measure h1 _

private theorem memLp_normalizedCubeMeasure_of_bound {R : TriadicCube d} {u : Vec d → ℝ} {B : ℝ}
    (hu : Continuous u) (h : ∀ x ∈ openCubeSet R, |u x| ≤ B) :
    MemLp u 2 (normalizedCubeMeasure R) :=
  MemLp.of_bound hu.aestronglyMeasurable B
    (ae_normalizedCubeMeasure_of_openCubeSet fun x hx ↦ by simpa using h x hx)


private theorem cubeBesovOscillation_two_le_add {R : TriadicCube d} {u v : Vec d → ℝ} {ε : ℝ}
    (hu : MemLp u 2 (normalizedCubeMeasure R)) (hv : MemLp v 2 (normalizedCubeMeasure R))
    (h : ∀ x ∈ openCubeSet R, |u x - v x| ≤ ε) :
    cubeBesovOscillation R 2 u ≤ cubeBesovOscillation R 2 v + 2 * ε := by
  have : IsProbabilityMeasure (normalizedCubeMeasure R) := ⟨by simp [normalizedCubeMeasure_apply_univ R]⟩
  have hae : ∀ᵐ x ∂normalizedCubeMeasure R, |u x - v x| ≤ ε :=
    ae_normalizedCubeMeasure_of_openCubeSet h
  have hw : MemLp (fun x ↦ u x - v x) 2 (normalizedCubeMeasure R) := hu.sub hv
  have hε : 0 ≤ ε := by
    obtain ⟨x, hx⟩ := hae.exists
    exact (abs_nonneg _).trans hx
  have havg : |cubeAverage R (fun x ↦ u x - v x)| ≤ ε := by
    rw [cubeAverage_eq_integral_normalizedCubeMeasure]
    have := norm_integral_le_of_norm_le_const (μ := normalizedCubeMeasure R) (f := fun x ↦ u x - v x)
      (C := ε) (by simpa using hae)
    simpa using this
  have hlin : cubeAverage R u = cubeAverage R v + cubeAverage R (fun x ↦ u x - v x) := by
    simp only [cubeAverage_eq_integral_normalizedCubeMeasure]
    rw [← integral_add (hv.integrable one_le_two) (hw.integrable one_le_two)]
    simp
  have hdec : (fun x ↦ u x - cubeAverage R u) = fun x ↦ (v x - cubeAverage R v) +
      ((u x - v x) - cubeAverage R (fun x ↦ u x - v x)) := by
    funext x; rw [hlin]; ring
  have hF : MemLp (fun x ↦ v x - cubeAverage R v) 2 (normalizedCubeMeasure R) :=
    hv.sub (memLp_const _)
  have hG : MemLp (fun x ↦ (u x - v x) - cubeAverage R (fun x ↦ u x - v x)) 2
      (normalizedCubeMeasure R) := hw.sub (memLp_const _)
  have hGb : eLpNorm (fun x ↦ (u x - v x) - cubeAverage R (fun x ↦ u x - v x)) 2
      (normalizedCubeMeasure R) ≤ ENNReal.ofReal (2 * ε) := by
    have := eLpNorm_le_of_ae_bound (μ := normalizedCubeMeasure R) (p := 2) (C := 2 * ε)
      (f := fun x ↦ (u x - v x) - cubeAverage R (fun x ↦ u x - v x)) hG.aestronglyMeasurable (by
        filter_upwards [hae] with x hx
        rw [Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith))
    simpa using this
  have hsum := eLpNorm_add_le (p := 2) (μ := normalizedCubeMeasure R)
    (f := fun x ↦ v x - cubeAverage R v)
    (g := fun x ↦ (u x - v x) - cubeAverage R (fun x ↦ u x - v x)) one_le_two
  show (eLpNorm (fun x ↦ u x - cubeAverage R u) 2 (normalizedCubeMeasure R)).toReal ≤
    (eLpNorm (fun x ↦ v x - cubeAverage R v) 2 (normalizedCubeMeasure R)).toReal + 2 * ε
  rw [hdec]
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hF.eLpNorm_ne_top, ENNReal.ofReal_ne_top⟩)
    (hsum.trans (add_le_add_right hGb _))
  rw [ENNReal.toReal_add hF.eLpNorm_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at h1
  exact h1


private theorem abs_volumeAverage_cube_le {c : Vec d} {n : ℤ} {h : Vec d → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hh : ∀ x ∈ cube c n, |h x| ≤ B) : |volumeAverage (cube c n) h| ≤ B := by
  have hfin : volume (cube c n) < ⊤ := by
    rw [TwoLevel.chain_cube_eq_pi, Real.volume_pi_Ioo]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top
  unfold volumeAverage
  rcases (ENNReal.toReal_nonneg (a := volume (cube c n))).eq_or_lt with h0 | hpos
  · rw [← h0]; simpa using hB
  · rw [abs_mul, abs_inv, abs_of_pos hpos]
    have := norm_setIntegral_le_of_norm_le_const (f := h) hfin (by simpa only [Real.norm_eq_abs] using hh)
    rw [Real.norm_eq_abs] at this
    calc _ ≤ (volume (cube c n)).toReal⁻¹ * (B * volume.real (cube c n)) := by gcongr
      _ = B := by rw [Measure.real]; field_simp

private theorem descendantsAverage_le_const (Q : TriadicCube d) (j : ℕ) {F : TriadicCube d → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ R ∈ descendantsAtDepth Q j, F R ≤ c) :
    descendantsAverage Q j F ≤ c := by
  unfold descendantsAverage
  rcases (descendantsAtDepth Q j).card.eq_zero_or_pos with h0 | hpos
  · simp [h0, hc]
  · have := Finset.sum_le_card_nsmul _ _ c h
    rw [nsmul_eq_mul] at this
    dsimp only
    rw [inv_mul_le_iff₀ (by exact_mod_cast hpos)]
    exact this

private theorem cubeFaceDepthSeminorm_def (Q : TriadicCube d) (f : Vec d → ℝ) (k : ℕ) :
    cubeFaceDepthSeminorm Q f k = Real.rpow 3 (-(k : ℝ)) * √(descendantsAverage Q k fun R ↦
      vecNormSq (cubeFaceGrad (latticePt R.scale R.index) R.scale f)) := by
  rw [cubeFaceDepthSeminorm]

/-- The face seminorm of a `C¹` function with `|∂_a g| ≤ B` in the cube. -/
private theorem cubeFaceDepthSeminorm_le {Q : TriadicCube d} {g : Vec d → ℝ}
    (hg : ContDiff ℝ 1 g) {B : ℝ} (hB : 0 ≤ B)
    (hgrad : ∀ y ∈ openCubeSet Q, ∀ a, |fderiv ℝ g y (Pi.single a 1)| ≤ B) (k : ℕ) :
    cubeFaceDepthSeminorm Q g k ≤ Real.rpow 3 (-(k : ℝ)) * (√d * B) := by
  rw [cubeFaceDepthSeminorm_def]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) _)
  rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt (descendantsAverage_le_const Q k (by positivity) fun R hR ↦ ?_)
  have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hR
  have ha : ∀ a, |cubeFaceGrad (latticePt R.scale R.index) R.scale g a| ≤ B := fun a ↦ by
    rw [cubeFaceGrad_eq_average_grad _ _ hg]
    refine abs_volumeAverage_cube_le hB fun x hx ↦ hgrad x (hsub ?_) a
    rw [openCubeSet_eq_cube]
    exact hx
  calc vecNormSq (cubeFaceGrad (latticePt R.scale R.index) R.scale g)
      = ∑ a, cubeFaceGrad (latticePt R.scale R.index) R.scale g a ^ 2 := by
        simp [vecNormSq, vecDot, sq]
    _ ≤ ∑ _a : Fin d, B ^ 2 := Finset.sum_le_sum fun a _ ↦ sq_le_sq' (abs_le.1 (ha a)).1 (abs_le.1 (ha a)).2
    _ = d * B ^ 2 := by simp


private theorem memLp_normalizedCubeMeasure_of_continuous (R : TriadicCube d) {u : Vec d → ℝ}
    (hu : Continuous u) : MemLp u 2 (normalizedCubeMeasure R) := by
  obtain ⟨B, hB⟩ := (isBounded_openCubeSet R).isCompact_closure.exists_bound_of_continuousOn
    hu.continuousOn
  exact memLp_normalizedCubeMeasure_of_bound hu fun x hx ↦ by
    simpa only [Real.norm_eq_abs] using hB x (subset_closure hx)

/-- `cubeBesovOscillation` is `1`-Lipschitz for the sup norm up to the factor `2`: the depth average
of the squared oscillation changes by at most `2ε` in the `L²` sense when `u` moves by `ε`. -/
private theorem depthAverage_rpow_le_add {Q : TriadicCube d} {u v : Vec d → ℝ} (j : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (hu : Continuous u) (hv : Continuous v)
    (h : ∀ y ∈ openCubeSet Q, |u y - v y| ≤ ε) :
    (cubeBesovDepthAverage Q 2 u j) ^ (1 / 2 : ℝ) ≤
      (cubeBesovDepthAverage Q 2 v j) ^ (1 / 2 : ℝ) + 2 * ε := by
  unfold cubeBesovDepthAverage
  rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num]
  simp only [Real.rpow_two]
  have h1 : descendantsAverage Q j (fun R ↦ cubeBesovOscillation R 2 u ^ 2) ≤
      descendantsAverage Q j (fun R ↦ (cubeBesovOscillation R 2 v + 2 * ε) ^ 2) := by
    refine descendantsAverage_le_descendantsAverage Q j fun R hR ↦ ?_
    exact pow_le_pow_left₀ (cubeBesovOscillation_nonneg _ _ _)
      (cubeBesovOscillation_two_le_add (memLp_normalizedCubeMeasure_of_continuous R hu)
        (memLp_normalizedCubeMeasure_of_continuous R hv) fun x hx ↦
          h x (openCubeSet_subset_of_mem_descendantsAtDepth hR hx)) 2
  have h2 := descendantsAverage_L2_sum_le_sum_descendantsAverage_L2 Q j (Finset.univ : Finset (Fin 2))
    (fun R i ↦ ![cubeBesovOscillation R 2 v, 2 * ε] i) (fun R _ i _ ↦ by
      fin_cases i
      · exact cubeBesovOscillation_nonneg _ _ _
      · simpa using hε)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  have h3 : (descendantsAverage Q j fun _ : TriadicCube d ↦ (2 * ε) ^ 2) ^ (1 / 2 : ℝ) ≤ 2 * ε := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt (descendantsAverage_le_const Q j (by positivity) fun _ _ ↦ le_rfl)).trans_eq
      (Real.sqrt_sq (by positivity))
  exact (Real.rpow_le_rpow (descendantsAverage_nonneg _ _ _ fun _ _ ↦ sq_nonneg _) h1
    (by norm_num)).trans (h2.trans (add_le_add_right h3 _))


private theorem rpow_neg_natCast (k : ℕ) : Real.rpow 3 (-(k : ℝ)) = (1 / 3 : ℝ) ^ k := by
  rw [Real.rpow_eq_pow, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]

/-- The face seminorms at depths `≤ K` only depend on the face gradients there. -/
private theorem cubeFaceDepthSeminorm_congr {Q : TriadicCube d} {f g : Vec d → ℝ} {k : ℕ}
    (h : ∀ R ∈ descendantsAtDepth Q k,
      cubeFaceGrad (latticePt R.scale R.index) R.scale f =
        cubeFaceGrad (latticePt R.scale R.index) R.scale g) :
    cubeFaceDepthSeminorm Q f k = cubeFaceDepthSeminorm Q g k := by
  rw [cubeFaceDepthSeminorm_def, cubeFaceDepthSeminorm_def]
  have : descendantsAverage Q k
        (fun R ↦ vecNormSq (cubeFaceGrad (latticePt R.scale R.index) R.scale f)) =
      descendantsAverage Q k
        (fun R ↦ vecNormSq (cubeFaceGrad (latticePt R.scale R.index) R.scale g)) :=
    le_antisymm (descendantsAverage_le_descendantsAverage Q k fun R hR ↦ (congrArg vecNormSq (h R hR)).le)
      (descendantsAverage_le_descendantsAverage Q k fun R hR ↦ (congrArg vecNormSq (h R hR)).ge)
  rw [this]

/-- Split the sum of the face seminorms of `gK` at depth `K`: the terms up to `K` equal those of
`g`, and the tail is a geometric series. -/
private theorem tsum_cubeFaceDepthSeminorm_le {Q : TriadicCube d} {g gK : Vec d → ℝ}
    (hgK : ContDiff ℝ 1 gK) {B : ℝ} (hB : 0 ≤ B) {K j : ℕ} (hjK : j ≤ K)
    (hgrad : ∀ y ∈ openCubeSet Q, ∀ a, |fderiv ℝ gK y (Pi.single a 1)| ≤ B)
    (hface : ∀ k ≤ K, ∀ R ∈ descendantsAtDepth Q k,
      cubeFaceGrad (latticePt R.scale R.index) R.scale gK =
        cubeFaceGrad (latticePt R.scale R.index) R.scale g) :
    ∑' n : ℕ, ENNReal.ofReal (cubeFaceDepthSeminorm Q gK (j + n)) ≤
      ∑' n : ℕ, ENNReal.ofReal (cubeFaceDepthSeminorm Q g (j + n)) +
        ENNReal.ofReal (√d * B * (1 / 3 : ℝ) ^ K / 2) := by
  set N := K - j + 1 with hN
  set F : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (cubeFaceDepthSeminorm Q gK (j + n)) with hF
  set G : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (cubeFaceDepthSeminorm Q g (j + n)) with hG
  have hhead : ∑ n ∈ Finset.range N, F n = ∑ n ∈ Finset.range N, G n :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [hF, hG]
      dsimp only
      rw [cubeFaceDepthSeminorm_congr (hface (j + n) (by have := Finset.mem_range.1 hn; omega))]
  have htail : ∑' m : ℕ, F (m + N) ≤ ENNReal.ofReal (√d * B * (1 / 3 : ℝ) ^ K / 2) := by
    have hterm : ∀ m : ℕ,
        F (m + N) ≤ ENNReal.ofReal (√d * B * (1 / 3 : ℝ) ^ (K + 1) * (1 / 3 : ℝ) ^ m) :=
      fun m ↦ by
        refine ENNReal.ofReal_le_ofReal ((cubeFaceDepthSeminorm_le hgK hB hgrad _).trans_eq ?_)
        rw [rpow_neg_natCast, show j + (m + N) = K + 1 + m by omega, pow_add]
        ring
    refine (ENNReal.tsum_le_tsum hterm).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _),
      tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    congr 1
    rw [pow_succ]
    norm_num
    ring
  calc ∑' n, F n = ∑ n ∈ Finset.range N, F n + ∑' m, F (m + N) :=
        (Summable.sum_add_tsum_nat_add' (f := F) (k := N) ENNReal.summable).symm
    _ ≤ ∑' n, G n + ENNReal.ofReal (√d * B * (1 / 3 : ℝ) ^ K / 2) := by
        rw [hhead]
        exact add_le_add (ENNReal.sum_le_tsum _) htail


private theorem matVecMul_one' (x : Vec d) : matVecMul (1 : Mat d) x = x := by
  funext i
  simp [matVecMul, Matrix.one_apply]

private theorem matTranspose_one' : matTranspose (1 : Mat d) = 1 := by
  ext i j
  simp [matTranspose, Matrix.one_apply, eq_comm]

private theorem rotCube_one_zero (i : ℤ) : rotCube (1 : Mat d) 0 i = openCubeSet (originCube d i) := by
  rw [rotCube, ← cube_zero_eq]
  ext y
  simp [matVecMul_one']

private theorem rigidPull_one_zero (i : ℤ) (w : H1Function (rotCube (1 : Mat d) 0 i)) :
    (H1Function.rigidPull (R := 1) (one_mem _) 0 i w).toFun = w.toFun ∧
    (H1Function.rigidPull (R := 1) (one_mem _) 0 i w).grad = w.grad := by
  constructor
  · funext y
    simp [matVecMul_one']
  · funext y
    simp [rigidPullVec, matVecMul_one', matTranspose_one']


/-- Lemma 8.1 for a continuous function on a translated triadic cube (08:43–49): after translating
to the origin, the depth-`j` average of the squared normalized oscillation is controlled by the sum of
the face seminorms `P_{j+n}∇f` from depth `j` on. -/
theorem exproj_poincare_cont (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (i : ℤ) (f : Vec d → ℝ), Continuous f → ∀ j : ℕ,
      let Q := originCube d i
      let g := fun y ↦ f (x + y)
      ENNReal.ofReal ((cubeBesovDepthAverage Q 2 g j) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (C * cubeScaleFactor Q) *
          ∑' n : ℕ, ENNReal.ofReal (cubeFaceDepthSeminorm Q g (j + n)) := by
  obtain ⟨C, hC0, hC⟩ := exproj_poincare_h1 d
  refine ⟨C, hC0, fun x i f hf j ↦ ?_⟩
  intro Q g
  have hg : Continuous g := hf.comp (by fun_prop)
  have hs : cubeScaleFactor Q = (3 : ℝ) ^ i := rfl
  have hd : (0 : ℝ) ≤ √d := Real.sqrt_nonneg _
  have hc0 : 0 < C * √d / 2 + 2 := by positivity
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  set ε : ℝ := δ / (C * √d / 2 + 2) with hεdef
  have hε : 0 < ε := div_pos (by exact_mod_cast hδ) hc0
  obtain ⟨K₀, hK₀⟩ := exists_contDiff_faceExact i hg hε
  obtain ⟨gK, hgK1, hclose, hgrad, hface⟩ := hK₀ (max K₀ j) (le_max_left _ _)
  have hU : IsOpenBoundedConvexDomain (rotCube (1 : Mat d) 0 i) := by
    rw [rotCube_one_zero]
    exact isOpenBoundedConvexDomain_openCubeSet_originCube_scale d i
  set w := H1Function.ofContDiffOnIsOpenBoundedConvexDomain hU hgK1 with hw
  have h1 : ENNReal.ofReal ((cubeBesovDepthAverage Q 2 gK j) ^ (1 / 2 : ℝ)) ≤
      ENNReal.ofReal (C * cubeScaleFactor Q) *
        ∑' n : ℕ, ENNReal.ofReal (cubeFaceDepthSeminorm Q gK (j + n)) := by
    have h := hC 0 i w j
    obtain ⟨ht, hgr⟩ := rigidPull_one_zero i w
    dsimp only at h
    rw [ht, hgr] at h
    simp only [cubeFaceDepthSeminorm_eq Q hgK1]
    exact h
  set Kk := max K₀ j with hKk
  have hB : 0 ≤ ε * 3 ^ Kk * (3 : ℝ) ^ (-i) := by positivity
  have h2 := tsum_cubeFaceDepthSeminorm_le (Q := Q) (g := g) hgK1 hB (le_max_right K₀ j)
    (fun y hy a ↦ hgrad y hy a) hface
  have hL := depthAverage_rpow_le_add (Q := Q) j (by positivity : 0 ≤ ε) hg hgK1.continuous
    (fun y hy ↦ by rw [abs_sub_comm]; exact hclose y (subset_closure hy))
  have hτ : √d * (ε * 3 ^ Kk * (3 : ℝ) ^ (-i)) * (1 / 3 : ℝ) ^ Kk / 2 = √d * ε * (3 : ℝ) ^ (-i) / 2 := by
    have : (3 : ℝ) ^ Kk * (1 / 3 : ℝ) ^ Kk = 1 := by rw [← mul_pow]; norm_num
    calc _ = √d * ε * (3 : ℝ) ^ (-i) * ((3 : ℝ) ^ Kk * (1 / 3 : ℝ) ^ Kk) / 2 := by ring
      _ = _ := by rw [this, mul_one]
  rw [hτ] at h2
  have hCs : 0 ≤ C * cubeScaleFactor Q := by rw [hs]; positivity
  have hmul : C * cubeScaleFactor Q * (√d * ε * (3 : ℝ) ^ (-i) / 2) = C * √d * ε / 2 := by
    rw [hs, zpow_neg]
    field_simp
  calc ENNReal.ofReal ((cubeBesovDepthAverage Q 2 g j) ^ (1 / 2 : ℝ))
      ≤ ENNReal.ofReal ((cubeBesovDepthAverage Q 2 gK j) ^ (1 / 2 : ℝ) + 2 * ε) :=
        ENNReal.ofReal_le_ofReal hL
    _ ≤ ENNReal.ofReal ((cubeBesovDepthAverage Q 2 gK j) ^ (1 / 2 : ℝ)) + ENNReal.ofReal (2 * ε) :=
        ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal (C * cubeScaleFactor Q) * (∑' n : ℕ, ENNReal.ofReal
          (cubeFaceDepthSeminorm Q g (j + n)) + ENNReal.ofReal (√d * ε * (3 : ℝ) ^ (-i) / 2)) +
        ENNReal.ofReal (2 * ε) := add_le_add (h1.trans (mul_le_mul' le_rfl h2)) le_rfl
    _ = ENNReal.ofReal (C * cubeScaleFactor Q) * ∑' n : ℕ, ENNReal.ofReal
          (cubeFaceDepthSeminorm Q g (j + n)) + ENNReal.ofReal (δ : ℝ) := by
        rw [mul_add, ← ENNReal.ofReal_mul hCs, hmul, add_assoc,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        rw [hεdef]
        field_simp
    _ = _ := by rw [ENNReal.ofReal_coe_nnreal]


/-- Lemma 8.1 for the inviscid correctors: the face seminorm of the translated corrector is the
`ℓ²` average of the cell matrices
`inviscidCellMatrix 0 (x + latticePt R.scale R.index) R.scale ω · k`. -/
theorem exproj_poincare_inviscid (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (i : ℤ) (k : Fin d) (ω : ℤ → ShellField d) (j : ℕ),
      let Q := originCube d i
      ENNReal.ofReal ((cubeBesovDepthAverage Q 2
          (fun y ↦ inviscidSolution 0 (Pi.single k 1) ω (x + y)) j) ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (C * cubeScaleFactor Q) *
          ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-((j + n : ℕ) : ℝ)) *
            √(descendantsAverage Q (j + n) fun R ↦
              vecNormSq fun a ↦
                inviscidCellMatrix 0 (x + latticePt R.scale R.index) R.scale ω a k)) := by
  obtain ⟨C, hC0, hC⟩ := exproj_poincare_cont d
  refine ⟨C, hC0, fun x i k ω j ↦ ?_⟩
  intro Q
  have h := hC x i (inviscidSolution 0 (Pi.single k 1) ω)
    (continuous_inviscidSolution 0 (Pi.single k 1) ω) j
  refine h.trans (le_of_eq ?_)
  congr 2
  funext n
  have hfun : (fun R : TriadicCube d ↦ vecNormSq (cubeFaceGrad (latticePt R.scale R.index) R.scale
      fun y ↦ inviscidSolution 0 (Pi.single k 1) ω (x + y))) =
      fun R ↦ vecNormSq fun a ↦
        inviscidCellMatrix 0 (x + latticePt R.scale R.index) R.scale ω a k := by
    funext R
    congr 1
    funext a
    rw [cubeFaceGrad_translate, inviscidCellMatrix_apply]
  rw [cubeFaceDepthSeminorm_def, Real.rpow_eq_pow, hfun]

end IntermittentField
