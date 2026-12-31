module

public import IntermittentField.Exponents.Projections.Face
public import IntermittentField.Exponents.Projections.Bubble
import AnomalousScaling.Prelim.HomogDet.Besov
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import AnomalousScaling.TwoLevel.Defs.Box

/-!
# Face-exact smooth approximation of a continuous function

`exists_contDiff_faceExact`: for `f` continuous and `ε > 0`, for all large `K` there is a `C¹`
function `g` within `ε` of `f` on the closed cube, with `|∇g| ≤ ε 3^K 3^{-i}` in the cube,
whose face averages over every depth-`K` cube of `originCube d i` agree with those of `f`, so
that `P_k∇g = P_k∇f` for `k ≤ K`. Construction: a mollification `h` of `f`, corrected by the
face bubbles of the depth-`K` grid with the coefficients `c_F = ⟨f - h⟩_F`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Set
open scoped ContDiff Pointwise

namespace IntermittentField

noncomputable section

/-- Smooth functions approximate a continuous function uniformly on a compact set. -/
theorem exists_contDiff_dist_le_on_compact {d : ℕ} {f : Vec d → ℝ} (hf : Continuous f)
    {S : Set (Vec d)} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : Vec d → ℝ, ContDiff ℝ ∞ h ∧ ∀ y ∈ S, |h y - f y| ≤ ε := by
  have hU : UniformContinuousOn f (Metric.cthickening 1 S) :=
    hS.cthickening.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff.mp hU ε hε
  obtain ⟨g, hgc, hg⟩ := hf.exists_contDiff_dist_le_of_forall_mem_ball_dist_le (lt_min one_pos hδ)
  refine ⟨g, hgc, fun y hy ↦ ?_⟩
  rw [← Real.dist_eq]
  refine (hg y ε fun x hx ↦ ?_)
  rw [Metric.mem_ball, lt_min_iff] at hx
  exact (hfδ _ (Metric.mem_cthickening_of_dist_le _ y _ _ hy hx.1.le) _
    (Metric.self_subset_cthickening _ hy) hx.2).le

/-- The faces of the depth-`K` grid of a cube: a direction `a` and corner coordinates
`w ∈ [0, 3^K]` (`w b < 3^K` for `b ≠ a`), `3^K = 2 q + 1`. -/
private def faceIdx (d : ℕ) (q : ℤ) : Finset (Fin d × (Fin d → ℤ)) :=
  (Finset.univ ×ˢ Fintype.piFinset fun _ ↦ Finset.Icc (0 : ℤ) (2 * q + 1)).filter
    fun p ↦ ∀ b, b ≠ p.1 → p.2 b ≤ 2 * q

/-- The plane, the lower corner and the centre of the face cell `p` (mesh `ℓ`, `3^K = 2q + 1`). -/
private def facePlane {d : ℕ} (ℓ : ℝ) (q : ℤ) (p : Fin d × (Fin d → ℤ)) : ℝ :=
  ℓ * ((p.2 p.1 : ℝ) - q - 1 / 2)

private def faceLo {d : ℕ} (ℓ : ℝ) (q : ℤ) (p : Fin d × (Fin d → ℤ)) : Vec d :=
  fun b ↦ ℓ * ((p.2 b : ℝ) - q - 1 / 2)

private def faceCen {d : ℕ} (ℓ : ℝ) (q : ℤ) (p : Fin d × (Fin d → ℤ)) : Vec d :=
  fun b ↦ ℓ * ((p.2 b : ℝ) - q)

/-- The closed cube of scale `i` is `[-3^i/2, 3^i/2]^d`. -/
private theorem mem_closure_originCube {d : ℕ} (i : ℤ) (y : Vec d) :
    y ∈ closure (openCubeSet (originCube d i)) ↔ ∀ b, |y b| ≤ (3 : ℝ) ^ i / 2 := by
  have h0 : openCubeSet (originCube d i) = cube 0 i := by rw [cube, zero_vadd]
  have hl : (0 : ℝ) < (3 : ℝ) ^ i := zpow_pos (by norm_num) _
  rw [h0, TwoLevel.chain_cube_eq_pi, closure_pi_set]
  simp only [mem_pi, mem_univ, true_implies]
  refine forall_congr' fun b ↦ ?_
  rw [closure_Ioo (by linarith), mem_Icc, abs_le]
  simp only [Pi.zero_apply, zero_sub, zero_add]

section Grid

variable {d : ℕ} {ℓ : ℝ} {q : ℤ}

private theorem facePlane_grid (p : Fin d × (Fin d → ℤ)) :
    ∃ m : ℤ, facePlane ℓ q p = (m + 1 / 2) * ℓ :=
  ⟨p.2 p.1 - q - 1, by unfold facePlane; push_cast; ring⟩

private theorem faceLo_grid (p : Fin d × (Fin d → ℤ)) (b : Fin d) :
    ∃ m : ℤ, faceLo ℓ q p b = (m + 1 / 2) * ℓ :=
  ⟨p.2 b - q - 1, by unfold faceLo; push_cast; ring⟩

private theorem face_inj (hℓ : ℓ ≠ 0) (p p' : Fin d × (Fin d → ℤ)) (h1 : p.1 = p'.1)
    (h2 : facePlane ℓ q p = facePlane ℓ q p') (h3 : ∀ b, b ≠ p.1 → faceLo ℓ q p b = faceLo ℓ q p' b) :
    p = p' := by
  obtain ⟨a, w⟩ := p
  obtain ⟨a', w'⟩ := p'
  simp only at h1 h2 h3
  subst h1
  have hw : ∀ b, ((w b : ℤ) : ℝ) = (w' b : ℤ) → w b = w' b := fun b h ↦ by exact_mod_cast h
  refine Prod.ext rfl (funext fun b ↦ hw b ?_)
  by_cases hb : b = a
  · subst hb
    have := mul_left_cancel₀ hℓ h2
    simpa [facePlane] using this
  · have := mul_left_cancel₀ hℓ (h3 b hb)
    simp only at this
    linarith

/-- The face of the cell `p` of the grid lies in the closed cube `[-(2q+1)ℓ/2, (2q+1)ℓ/2]^d`
(points of a cell of the face, with the normal coordinate set to the plane). -/
private theorem update_mem_closure {i n : ℤ} (hn : (3 : ℝ) ^ n = ℓ) (hL : (3 : ℝ) ^ i = (2 * q + 1) * ℓ)
    (hℓ : 0 < ℓ) {p : Fin d × (Fin d → ℤ)} (hp : p ∈ faceIdx d q) {x : Vec d}
    (hx : x ∈ cube (faceCen ℓ q p) n) :
    Function.update x p.1 (facePlane ℓ q p) ∈ closure (openCubeSet (originCube d i)) := by
  obtain ⟨a, w⟩ := p
  rw [mem_closure_originCube, hL]
  simp only [faceIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
    Fintype.mem_piFinset, Finset.mem_Icc] at hp
  rw [TwoLevel.chain_cube_eq_pi, hn] at hx
  intro b
  have h0 : (0 : ℝ) ≤ w b := by exact_mod_cast (hp.1 b).1
  by_cases hb : b = a
  · subst hb
    have h1 : (w b : ℝ) ≤ 2 * q + 1 := by exact_mod_cast (hp.1 b).2
    rw [Function.update_self, facePlane, abs_le]
    constructor <;> nlinarith [mul_nonneg hℓ.le h0, mul_nonneg hℓ.le (sub_nonneg.2 h1)]
  · have h1 : (w b : ℝ) ≤ 2 * q := by exact_mod_cast hp.2 b hb
    obtain ⟨hx1, hx2⟩ := hx b trivial
    rw [Function.update_of_ne hb, abs_le]
    simp only [faceCen] at hx1 hx2
    constructor <;> nlinarith [mul_nonneg hℓ.le h0, mul_nonneg hℓ.le (sub_nonneg.2 h1)]

private theorem volume_cube_lt_top (c : Vec d) (n : ℤ) : volume (cube c n) < ⊤ := by
  rw [TwoLevel.chain_cube_eq_pi, Real.volume_pi_Ioo]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

/-- A bound for the integrand on the plane bounds the face average. -/
private theorem abs_cubeFaceAvg_le {c : Vec d} {n : ℤ} {a : Fin d} {s : ℝ} {F : Vec d → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ x ∈ cube c n, |F (Function.update x a s)| ≤ δ) :
    |cubeFaceAvg c n a s F| ≤ δ := by
  unfold cubeFaceAvg volumeAverage
  rcases (ENNReal.toReal_nonneg (a := volume (cube c n))).eq_or_lt with h0 | hpos
  · rw [← h0]; simpa using hδ
  · rw [abs_mul, abs_inv, abs_of_pos hpos]
    have := norm_setIntegral_le_of_norm_le_const (f := fun x ↦ F (Function.update x a s))
      (volume_cube_lt_top c n) (by simpa only [Real.norm_eq_abs] using h)
    rw [Real.norm_eq_abs] at this
    calc _ ≤ (volume (cube c n)).toReal⁻¹ * (δ * volume.real (cube c n)) := by gcongr
      _ = δ := by rw [Measure.real]; field_simp

/-- The coefficient of the bubble of the face cell `p`: the face average of `f - h`. -/
private def faceCoef (f h : Vec d → ℝ) (ℓ : ℝ) (n q : ℤ) (p : Fin d × (Fin d → ℤ)) : ℝ :=
  cubeFaceAvg (faceCen ℓ q p) n p.1 (facePlane ℓ q p) fun y ↦ f y - h y

/-- The bubble of the face cell `p`. -/
private def faceB (ℓ : ℝ) (q : ℤ) (p : Fin d × (Fin d → ℤ)) : Vec d → ℝ :=
  faceBubble ℓ p.1 (facePlane ℓ q p) (faceLo ℓ q p)

private theorem continuous_faceB (p : Fin d × (Fin d → ℤ)) : Continuous (faceB ℓ q p) :=
  (contDiff_faceBubble _ _ _ _).continuous

/-- The correction `∑_F c_F B_F` of the smooth approximant `h` of `f`. -/
private def faceCorr (f h : Vec d → ℝ) (ℓ : ℝ) (n q : ℤ) (x : Vec d) : ℝ :=
  ∑ p ∈ faceIdx d q, faceCoef f h ℓ n q p * faceB ℓ q p x

private theorem continuous_faceCorr (f h : Vec d → ℝ) (n : ℤ) : Continuous (faceCorr f h ℓ n q) :=
  continuous_finsetSum _ fun p _ ↦ continuous_const.mul (continuous_faceB p)

private theorem cubeFaceAvg_add_faceCorr {h : Vec d → ℝ} (f : Vec d → ℝ) (hh : Continuous h)
    (c : Vec d) (n : ℤ) (a : Fin d) (s : ℝ) :
    cubeFaceAvg c n a s (fun x ↦ h x + faceCorr f h ℓ n q x) = cubeFaceAvg c n a s h +
      ∑ p ∈ faceIdx d q, faceCoef f h ℓ n q p * cubeFaceAvg c n a s (faceB ℓ q p) := by
  have hu : ∀ {F : Vec d → ℝ}, Continuous F →
      IntegrableOn (fun x ↦ F (Function.update x a s)) (cube c n) volume := fun hF ↦
    integrableOn_cube (hF.comp (by fun_prop))
  have hi : ∀ p ∈ faceIdx d q, Integrable (fun x ↦ faceCoef f h ℓ n q p *
      faceB ℓ q p (Function.update x a s)) (volume.restrict (cube c n)) :=
    fun p _ ↦ (hu (continuous_faceB p)).const_mul _
  simp only [cubeFaceAvg, volumeAverage, faceCorr]
  rw [integral_add (hu hh) (integrable_finsetSum _ hi), integral_finsetSum _ hi, mul_add,
    Finset.mul_sum]
  simp only [integral_const_mul]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- **The face clause on the grid.** On a depth-`K` cube `∏ (ℓ r_b ± ℓ/2)` of the cube of scale `i`
and a grid plane `s = ℓ(z + 1/2)`, the face averages of `h + ∑ c_F B_F` and `f` agree. -/
private theorem cubeFaceAvg_g_sub {f h : Vec d → ℝ} (hf : Continuous f) (hh : Continuous h)
    {n : ℤ} (hn : (3 : ℝ) ^ n = ℓ) (hℓ : 0 < ℓ)
    (r : Fin d → ℤ) (hr : ∀ b, -q ≤ r b ∧ r b ≤ q) (a : Fin d) (z : ℤ) (hz : -q - 1 ≤ z ∧ z ≤ q) :
    cubeFaceAvg (fun b ↦ ℓ * r b) n a (ℓ * (z + 1 / 2))
      (fun x ↦ (h x + faceCorr f h ℓ n q x) - f x) = 0 := by
  classical
  set c : Vec d := fun b ↦ ℓ * r b with hc
  set s : ℝ := ℓ * (z + 1 / 2) with hs
  have hgc : Continuous fun x ↦ h x + faceCorr f h ℓ n q x := hh.add (continuous_faceCorr f h n)
  rw [cubeFaceAvg_sub hgc hf, cubeFaceAvg_add_faceCorr f hh]
  set p0 : Fin d × (Fin d → ℤ) :=
    (a, Function.update (fun b ↦ r b + q) a (z + q + 1)) with hp0
  have hp0S : p0 ∈ faceIdx d q := by
    simp only [faceIdx, hp0, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨fun b ↦ ?_, fun b hb ↦ ?_⟩
    · by_cases hba : b = a
      · subst hba; simp only [Function.update_self]; omega
      · simp only [Function.update_of_ne hba]; have := hr b; omega
    · simp only [Function.update_of_ne hb]; have := hr b; omega
  have hcond : ∀ p : Fin d × (Fin d → ℤ), (a = p.1 ∧ s = facePlane ℓ q p ∧
      ∀ b, b ≠ p.1 → faceLo ℓ q p b = c b - ℓ / 2) ↔ p = p0 := by
    intro p
    have h0 : a = p0.1 ∧ s = facePlane ℓ q p0 ∧ ∀ b, b ≠ p0.1 → faceLo ℓ q p0 b = c b - ℓ / 2 := by
      refine ⟨rfl, ?_, fun b hb ↦ ?_⟩
      · simp only [facePlane, hp0, Function.update_self, hs]; push_cast; ring
      · have hb' : b ≠ a := hb
        simp only [faceLo, hp0, Function.update_of_ne hb', hc]; push_cast; ring
    constructor
    · rintro ⟨h1, h2, h3⟩
      subst h1
      refine face_inj hℓ.ne' p p0 rfl (h2.symm.trans h0.2.1) fun b hb ↦ ?_
      rw [h3 b hb, h0.2.2 b hb]
    · rintro rfl; exact h0
  have havg : ∀ p : Fin d × (Fin d → ℤ), cubeFaceAvg c n a s (faceB ℓ q p) =
      if p = p0 then 1 else 0 := fun p ↦ by
    rw [faceB, cubeFaceAvg, volumeAverage_faceBubble_update hn (fun b ↦ ⟨r b, by simp [hc, mul_comm]⟩) p.1 a
      (facePlane_grid p) ⟨z, by rw [hs]; ring⟩ (faceLo_grid p)]
    simp only [hcond]
  have hcen : faceCen ℓ q p0 = c + (ℓ * (z + 1 - r a)) • Pi.single a 1 := by
    funext b
    by_cases hb : b = a
    · subst hb; simp [faceCen, hp0, hc]; ring
    · simp [faceCen, hp0, hc, Function.update_of_ne hb, Pi.single_eq_of_ne hb]
  have hpl : facePlane ℓ q p0 = s := by
    simp only [facePlane, hp0, Function.update_self, hs]; push_cast; ring
  have hcoef : faceCoef f h ℓ n q p0 = cubeFaceAvg c n a s (fun y ↦ f y - h y) := by
    rw [faceCoef, hcen, cubeFaceAvg_shift, hp0, hpl]
  simp only [havg, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hp0S, ite_true, hcoef,
    cubeFaceAvg_sub hf hh]
  ring

/-- The overlap bound for the faces of the grid. -/
private theorem sum_abs_faceB_le (hℓ : 0 < ℓ) (x : Vec d) :
    ∑ p ∈ faceIdx d q, |faceB ℓ q p x| ≤ d * (2 * 4 ^ (d - 1)) :=
  faceBubble_sum_le hℓ (faceIdx d q) Prod.fst (facePlane ℓ q) (faceLo ℓ q)
    (fun p _ ↦ facePlane_grid p) (fun p _ b ↦ faceLo_grid p b)
    (fun p _ p' _ h1 h2 h3 ↦ face_inj hℓ.ne' p p' h1 h2 h3) x

private theorem abs_faceCoef_le {f h : Vec d → ℝ} {i n : ℤ} (hn : (3 : ℝ) ^ n = ℓ)
    (hL : (3 : ℝ) ^ i = (2 * q + 1) * ℓ) (hℓ : 0 < ℓ) {ε' : ℝ} (hε' : 0 ≤ ε')
    (hfh : ∀ y ∈ closure (openCubeSet (originCube d i)), |h y - f y| ≤ ε') {p : Fin d × (Fin d → ℤ)}
    (hp : p ∈ faceIdx d q) : |faceCoef f h ℓ n q p| ≤ ε' :=
  abs_cubeFaceAvg_le hε' fun x hx ↦ by
    rw [abs_sub_comm]; exact hfh _ (update_mem_closure hn hL hℓ hp hx)

/-- The correction is `≤ ε' · M` when `h` is `ε'`-close to `f` on the closed cube. -/
private theorem abs_faceCorr_le {f h : Vec d → ℝ} {i n : ℤ} (hn : (3 : ℝ) ^ n = ℓ)
    (hL : (3 : ℝ) ^ i = (2 * q + 1) * ℓ) (hℓ : 0 < ℓ) {ε' : ℝ} (hε' : 0 ≤ ε')
    (hfh : ∀ y ∈ closure (openCubeSet (originCube d i)), |h y - f y| ≤ ε') (x : Vec d) :
    |faceCorr f h ℓ n q x| ≤ ε' * (d * (2 * 4 ^ (d - 1))) := by
  calc |faceCorr f h ℓ n q x| ≤ ∑ p ∈ faceIdx d q, |faceCoef f h ℓ n q p * faceB ℓ q p x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ faceIdx d q, ε' * |faceB ℓ q p x| :=
        Finset.sum_le_sum fun p hp ↦ by
          rw [abs_mul]; gcongr; exact abs_faceCoef_le hn hL hℓ hε' hfh hp
    _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact sum_abs_faceB_le hℓ x

/-- The gradient of `h + ∑ c_F B_F` is at most `‖∇h‖ + ε' C/ℓ`. -/
private theorem norm_fderiv_g_le {f h : Vec d → ℝ} (hh : ContDiff ℝ 1 h) {i n : ℤ}
    (hn : (3 : ℝ) ^ n = ℓ) (hL : (3 : ℝ) ^ i = (2 * q + 1) * ℓ) (hℓ : 0 < ℓ) {ε' : ℝ}
    (hε' : 0 ≤ ε') (hfh : ∀ y ∈ closure (openCubeSet (originCube d i)), |h y - f y| ≤ ε')
    {C : ℝ} (hC : ∀ y : Vec d, ∑ p ∈ faceIdx d q, ‖fderiv ℝ (faceB ℓ q p) y‖ ≤ C / ℓ) (y : Vec d) :
    ‖fderiv ℝ (fun x ↦ h x + faceCorr f h ℓ n q x) y‖ ≤ ‖fderiv ℝ h y‖ + ε' * (C / ℓ) := by
  have hB : ∀ p, HasFDerivAt (fun x ↦ faceCoef f h ℓ n q p * faceB ℓ q p x)
      (faceCoef f h ℓ n q p • fderiv ℝ (faceB ℓ q p) y) y := fun p ↦
    (((contDiff_faceBubble _ _ _ _).differentiable (by simp)) y).hasFDerivAt.const_mul _
  have hcorr : HasFDerivAt (faceCorr f h ℓ n q)
      (∑ p ∈ faceIdx d q, faceCoef f h ℓ n q p • fderiv ℝ (faceB ℓ q p) y) y :=
    HasFDerivAt.fun_sum fun p _ ↦ hB p
  rw [((hh.differentiable (by simp) y).hasFDerivAt.fun_add hcorr).fderiv]
  refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans ?_) _)
  calc ∑ p ∈ faceIdx d q, ‖faceCoef f h ℓ n q p • fderiv ℝ (faceB ℓ q p) y‖
      ≤ ∑ p ∈ faceIdx d q, ε' * ‖fderiv ℝ (faceB ℓ q p) y‖ :=
        Finset.sum_le_sum fun p hp ↦ by
          rw [norm_smul, Real.norm_eq_abs]; gcongr; exact abs_faceCoef_le hn hL hℓ hε' hfh hp
    _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact hC y

/-- The face clause of `exists_contDiff_faceExact`. -/
private theorem cubeFaceGrad_g_eq {f h : Vec d → ℝ} (hf : Continuous f) (hh : Continuous h)
    {i : ℤ} {K : ℕ} (hq : (3 : ℝ) ^ K = 2 * q + 1) {k : ℕ} (hk : k ≤ K) {R : TriadicCube d}
    (hR : R ∈ descendantsAtDepth (originCube d i) k) :
    cubeFaceGrad (latticePt R.scale R.index) R.scale (fun x ↦ h x + faceCorr f h ((3 : ℝ) ^ (i - K))
      (i - K) q x) = cubeFaceGrad (latticePt R.scale R.index) R.scale f := by
  set ℓ : ℝ := (3 : ℝ) ^ (i - (K : ℤ)) with hℓdef
  have hℓ : 0 < ℓ := zpow_pos (by norm_num) _
  have hL : (3 : ℝ) ^ i = (2 * q + 1) * ℓ := by
    rw [← hq, hℓdef, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hgc : Continuous fun x ↦ h x + faceCorr f h ℓ (i - K) q x :=
    hh.add (continuous_faceCorr f h _)
  rw [← sub_eq_zero, ← cubeFaceGrad_sub hgc hf]
  refine cubeFaceGrad_eq_zero_of_faceAvg hk hR (hgc.sub hf) fun R' hR' a s ⟨z, hz⟩ hs ↦ ?_
  have hQs : (originCube d i).scale = i := rfl
  have hsc : R'.scale = i - K := by
    simpa [hQs] using scale_eq_sub_of_mem_descendantsAtDepth hR'
  have hcen : latticePt R'.scale R'.index = fun b ↦ ℓ * (R'.index b : ℝ) := by
    funext b; simp [latticePt, hsc, hℓdef]
  have hQ : ∀ b, latticePt (originCube d i).scale (originCube d i).index b = 0 := fun b ↦ by
    simp [latticePt, originCube]
  rw [hQ] at hs
  simp only [hQs, zero_sub, zero_add, hL, mem_Icc] at hs
  have hz' : s = ℓ * (z + 1 / 2) := by rw [hz, hQs]
  -- the centre of `R'` lies in the cube of scale `i`
  have hmem : ∀ b, -q ≤ R'.index b ∧ R'.index b ≤ q := by
    intro b
    have hsub := cubeSet_subset_of_mem_descendantsAtDepth hR'
    have hf0 : cubeScaleFactor R' = ℓ := by simp [cubeScaleFactor, hsc, hℓdef]
    have hctr : latticePt R'.scale R'.index ∈ cubeSet R' := fun b ↦ by
      rw [hcen, hf0]; constructor <;> nlinarith
    have hidx : ((originCube d i).index b : ℝ) = 0 := by simp [originCube]
    have := hsub hctr b
    simp only [hidx, cubeScaleFactor, hQs, hL, hcen, zero_sub, zero_add] at this
    obtain ⟨h1, h2⟩ := this
    have h1' : (-q : ℝ) - 1 / 2 ≤ R'.index b := by nlinarith
    have h2' : (R'.index b : ℝ) < q + 1 / 2 := by nlinarith
    constructor
    · have : (-q : ℝ) < R'.index b + 1 := by linarith
      exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
    · have : (R'.index b : ℝ) < q + 1 := by linarith
      exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
  have hzr : -q - 1 ≤ z ∧ z ≤ q := by
    have h1 : (-q - 1 : ℝ) ≤ z := by rw [hz'] at hs; nlinarith [hs.1]
    have h2 : (z : ℝ) ≤ q := by rw [hz'] at hs; nlinarith [hs.2]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [hcen, hz', hsc]
  exact cubeFaceAvg_g_sub hf hh (by simp [hℓdef]) hℓ R'.index hmem a z hzr

end Grid

/-- The sum of the gradients of the bubbles of the grid faces is at most `C/ℓ`. -/
private theorem exists_sum_norm_fderiv_faceB_le (d : ℕ) : ∃ C : ℝ, ∀ {ℓ : ℝ} {q : ℤ}, 0 < ℓ →
    ∀ y : Vec d, ∑ p ∈ faceIdx d q, ‖fderiv ℝ (faceB ℓ q p) y‖ ≤ C / ℓ := by
  obtain ⟨C, hC⟩ := exists_faceBubble_fderiv_sum_le d
  exact ⟨C, fun {ℓ q} hℓ y ↦ hC hℓ (faceIdx d q) Prod.fst (facePlane ℓ q) (faceLo ℓ q)
    (fun p _ ↦ facePlane_grid p) (fun p _ b ↦ faceLo_grid p b)
    (fun p _ p' _ h1 h2 h3 ↦ face_inj hℓ.ne' p p' h1 h2 h3) y⟩

/-- **Face-exact smooth approximation.** For a continuous `f` and `ε > 0` there is `K₀` such that
for every `K ≥ K₀` there is a `C¹` function `g`, `ε`-close to `f` on the closed cube of scale `i`,
with gradient at most `ε 3^K 3^{-i}` in the open cube, whose face averages over all depth-`K`
subcubes (hence `P_k∇`, `k ≤ K`, over all depth-`k` subcubes) agree with those of `f`. -/
theorem exists_contDiff_faceExact {d : ℕ} [NeZero d] (i : ℤ) {f : Vec d → ℝ} (hf : Continuous f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ g : Vec d → ℝ, ContDiff ℝ 1 g ∧
      (∀ y ∈ closure (openCubeSet (originCube d i)), |g y - f y| ≤ ε) ∧
      (∀ y ∈ openCubeSet (originCube d i), ∀ a,
        |fderiv ℝ g y (Pi.single a 1)| ≤ ε * 3 ^ K * (3 : ℝ) ^ (-i)) ∧
      ∀ k ≤ K, ∀ R ∈ descendantsAtDepth (originCube d i) k,
        cubeFaceGrad (latticePt R.scale R.index) R.scale g =
          cubeFaceGrad (latticePt R.scale R.index) R.scale f := by
  obtain ⟨C, hC⟩ := exists_sum_norm_fderiv_faceB_le d
  set M : ℝ := d * (2 * 4 ^ (d - 1)) with hM
  have hM0 : 0 ≤ M := by positivity
  set ε' : ℝ := ε / (2 * (1 + M + |C|)) with hε'
  have hε'pos : 0 < ε' := by positivity
  have hT : IsCompact (closure (openCubeSet (originCube d i))) :=
    (isBounded_openCubeSet _).isCompact_closure
  obtain ⟨h, hhs, hfh⟩ := exists_contDiff_dist_le_on_compact hf hT hε'pos
  have hh1 : ContDiff ℝ 1 h := hhs.of_le (by exact_mod_cast le_top)
  obtain ⟨B, hB⟩ := hT.exists_bound_of_continuousOn (hh1.continuous_fderiv (by simp)).continuousOn
  have hl3 : (0 : ℝ) < (3 : ℝ) ^ i := zpow_pos (by norm_num) _
  obtain ⟨K₀, hK₀⟩ := pow_unbounded_of_one_lt (2 * |B| * (3 : ℝ) ^ i / ε) (by norm_num : (1 : ℝ) < 3)
  refine ⟨K₀, fun K hK ↦ ?_⟩
  obtain ⟨q, hq⟩ : Odd ((3 : ℕ) ^ K) := Odd.pow (by decide)
  have hq' : (3 : ℝ) ^ K = 2 * ((q : ℤ) : ℝ) + 1 := by exact_mod_cast hq
  set ℓ : ℝ := (3 : ℝ) ^ (i - (K : ℤ)) with hℓdef
  have hℓ : 0 < ℓ := zpow_pos (by norm_num) _
  have hn : (3 : ℝ) ^ (i - (K : ℤ)) = ℓ := rfl
  have hL : (3 : ℝ) ^ i = (2 * ((q : ℤ) : ℝ) + 1) * ℓ := by
    rw [← hq', hℓdef, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; ring
  have hu : ℓ⁻¹ = (3 : ℝ) ^ K * (3 : ℝ) ^ (-i) := by
    rw [hℓdef, zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast, inv_div, div_eq_mul_inv]
  have hε'1 : ε' * (1 + M + |C|) = ε / 2 := by rw [hε']; field_simp
  refine ⟨fun x ↦ h x + faceCorr f h ℓ (i - K) q x, ?_, ?_, ?_, fun k hk R hR ↦
    cubeFaceGrad_g_eq hf hh1.continuous hq' hk hR⟩
  · exact hh1.add (ContDiff.sum fun p _ ↦ contDiff_const.mul
      ((contDiff_faceBubble _ _ _ _).of_le (by exact_mod_cast le_top)))
  · intro y hy
    have := abs_faceCorr_le hn hL hℓ hε'pos.le hfh y
    have h2 := hfh y hy
    calc |h y + faceCorr f h ℓ (i - K) q y - f y|
        = |(h y - f y) + faceCorr f h ℓ (i - K) q y| := by ring_nf
      _ ≤ ε' + ε' * M := (abs_add_le _ _).trans (add_le_add h2 this)
      _ ≤ ε := by nlinarith [mul_nonneg hε'pos.le (abs_nonneg C)]
  · intro y hy a
    have hyc : y ∈ closure (openCubeSet (originCube d i)) := subset_closure hy
    have hg := norm_fderiv_g_le (f := f) hh1 hn hL hℓ hε'pos.le hfh (hC hℓ) y
    have hsingle : ‖(Pi.single a (1 : ℝ) : Vec d)‖ ≤ 1 := by
      simp [Pi.norm_single]
    have hB1 : ‖fderiv ℝ h y‖ ≤ ε / 2 * ℓ⁻¹ := by
      refine (hB y hyc).trans ?_
      have h3 : (3 : ℝ) ^ K₀ ≤ (3 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK
      have h4 := hK₀.trans_le h3
      rw [div_lt_iff₀ hε] at h4
      rw [hu, zpow_neg]
      refine le_trans (le_abs_self B) ?_
      rw [← div_eq_mul_inv, ← mul_div_assoc, le_div_iff₀ hl3]
      nlinarith
    have hC1 : ε' * (C / ℓ) ≤ ε / 2 * ℓ⁻¹ := by
      rw [div_eq_mul_inv, ← mul_assoc]
      gcongr
      nlinarith [mul_nonneg hε'pos.le hM0, le_abs_self C]
    calc |fderiv ℝ (fun x ↦ h x + faceCorr f h ℓ (i - K) q x) y (Pi.single a 1)|
        ≤ ‖fderiv ℝ (fun x ↦ h x + faceCorr f h ℓ (i - K) q x) y‖ * ‖(Pi.single a (1 : ℝ) : Vec d)‖ :=
          (Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _)
      _ ≤ (ε / 2 * ℓ⁻¹ + ε / 2 * ℓ⁻¹) * 1 := by
          gcongr
          exact hg.trans (add_le_add hB1 hC1)
      _ = ε * 3 ^ K * (3 : ℝ) ^ (-i) := by rw [hu]; ring

end

end IntermittentField
