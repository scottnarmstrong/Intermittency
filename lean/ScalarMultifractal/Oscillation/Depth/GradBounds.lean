module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeFaceGrad
public import Mathlib.Topology.MetricSpace.HolderNorm
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.TwoLevel.Defs.Box
import IntermittentField.Exponents.Dimension.Kernel
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Inviscid.Cells.Diff

/-!
# Pointwise bounds of the largest cell gradient

`sections/06-pressure.tex:118, 121` (the outer depths in the proof of Proposition 6.5(a)): for a cell `I ⊆ D` of scale
`-m`, `L_j(I) ≤ √d 3^{(m+j)/2} [u]_{C^{0,1/2}(D)}`, and `L_j(I) ≤ 2 √d B 3^{m+j}` if `|u| ≤ B` on `D̄`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace ScalarMultifractal.Oscillation.Depth

variable {d : ℕ}

/-- The face gradient of a cube is at most `√d 3^{-n}` times the largest difference across the cube. -/
private theorem vecNorm_cubeFaceGrad_le (c : Vec d) (n : ℤ) {u : Vec d → ℝ} (hu : Continuous u) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ a : Fin d, ∀ x ∈ cube c n, |u (Function.update x a (c a + (3 : ℝ) ^ n / 2)) -
      u (Function.update x a (c a - (3 : ℝ) ^ n / 2))| ≤ B) :
    vecNorm (cubeFaceGrad c n u) ≤ √d * ((3 : ℝ) ^ (-n) * B) := by
  refine (Dimension.vecNorm_le_sqrt_mul_norm _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ ?_
  have hi (s : ℝ) : IntegrableOn (fun x ↦ u (Function.update x a s)) (cube c n) volume :=
    integrableOn_cube (hu.comp (by fun_prop))
  have e : cubeFaceGrad c n u a = (3 : ℝ) ^ (-n) * volumeAverage (cube c n) fun x ↦
      u (Function.update x a (c a + (3 : ℝ) ^ n / 2)) - u (Function.update x a (c a - (3 : ℝ) ^ n / 2)) := by
    simp only [cubeFaceGrad, cubeFaceAvg, volumeAverage]
    rw [integral_sub (hi _) (hi _), mul_sub (volume (cube c n)).toReal⁻¹, zpow_neg]
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (ivcells_abs_volumeAverage_le (TwoLevel.isBox_cube c n).isBounded hB0 (hB a)) (by positivity)

/-- The two face points of a cell of `I ⊆ D` lie in `D̄`. -/
private theorem update_mem_closure_unit {c : Vec d} {n : ℤ} (hc : cube c n ⊆ cube 0 0) (a : Fin d)
    {x : Vec d} (hx : x ∈ cube c n) :
    Function.update x a (c a + (3 : ℝ) ^ n / 2) ∈ closure (cube (0 : Vec d) 0) ∧
      Function.update x a (c a - (3 : ℝ) ^ n / 2) ∈ closure (cube (0 : Vec d) 0) := by
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  exact ⟨ivcells_update_mem_closure hc a x hx _ ⟨by linarith, le_rfl⟩,
    ivcells_update_mem_closure hc a x hx _ ⟨le_rfl, by linarith⟩⟩

/-- A cell of a lattice cube contained in `D` is contained in `D`. -/
private theorem cell_subset_unit {m j : ℕ} {z : Fin d → ℤ} (hz : cube (latticePt (-(m : ℤ)) z) (-(m : ℤ)) ⊆ cube 0 0)
    {y : Fin d → ℤ} (hy : y ∈ cellIndex d (-((m : ℤ) + j)) (-(m : ℤ))) :
    cube (latticePt (-(m : ℤ)) z + latticePt (-((m : ℤ) + j)) y) (-((m : ℤ) + j)) ⊆ cube (0 : Vec d) 0 :=
  ((cube_cellPartition (by omega) (latticePt (-(m : ℤ)) z)).2.1 y hy).trans hz

/-- **The crude bound** `L_j(I) ≤ 2 √d B 3^{m+j}` for a continuous `u` with `|u| ≤ B` on `D̄`. -/
theorem iSup_faceGrad_le_of_abs_le {u : Vec d → ℝ} (hu : Continuous u) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ closure (cube (0 : Vec d) 0), |u x| ≤ B) (m j : ℕ) {z : Fin d → ℤ}
    (hz : cube (latticePt (-(m : ℤ)) z) (-(m : ℤ)) ⊆ cube 0 0) :
    ⨆ y ∈ cellIndex d (-((m : ℤ) + j)) (-(m : ℤ)), ENNReal.ofReal (vecNorm (cubeFaceGrad
      (latticePt (-(m : ℤ)) z + latticePt (-((m : ℤ) + j)) y) (-((m : ℤ) + j)) u)) ≤
      ENNReal.ofReal (2 * √d * B * 3 ^ (m + j)) := by
  refine iSup₂_le fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
  refine (vecNorm_cubeFaceGrad_le _ _ hu (B := 2 * B) (by positivity) fun a x hx ↦ ?_).trans_eq ?_
  · obtain ⟨h1, h2⟩ := update_mem_closure_unit (cell_subset_unit hz hy) a hx
    refine (abs_sub _ _).trans ?_
    linarith [hB _ h1, hB _ h2]
  · rw [neg_neg, ← Nat.cast_add, zpow_natCast]
    ring

/-- **The bound at the last depth** `3^m osc_I u ≤ 2 B 3^m` for `|u| ≤ B` on `D̄` and a cell `I ⊆ D`. -/
theorem osc_le_of_abs_le {u : Vec d → ℝ} {B : ℝ} (hB : ∀ x ∈ closure (cube (0 : Vec d) 0), |u x| ≤ B) (m : ℕ)
    {I : Set (Vec d)} (hI : I ⊆ cube 0 0) :
    ENNReal.ofReal ((3 : ℝ) ^ m) * Metric.ediam (u '' I) ≤ ENNReal.ofReal (2 * B * 3 ^ m) := by
  rw [mul_comm (2 * B), ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' le_rfl (Metric.ediam_le_of_forall_dist_le ?_)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have h1 := hB x (subset_closure (hI hx))
  have h2 := hB y (subset_closure (hI hy))
  rw [Real.dist_eq]
  exact (abs_sub _ _).trans (by linarith)

/-- The half-Hölder bound with the seminorm of the open cube holds on the closed cube. -/
private theorem edist_le_eHolderNorm_of_mem_closure {u : Vec d → ℝ} (hu : Continuous u) {H : ℝ≥0∞} (hH : H ≠ ⊤)
    (hle : eHolderNorm (1 / 2 : ℝ≥0) (fun x : {x : EuclideanSpace ℝ (Fin d) | WithLp.ofLp x ∈ cube 0 0} ↦
      u (WithLp.ofLp x.1)) ≤ H) {x y : Vec d} (hx : x ∈ closure (cube (0 : Vec d) 0))
    (hy : y ∈ closure (cube (0 : Vec d) 0)) :
    edist (u x) (u y) ≤ H * edist (WithLp.toLp 2 x) (WithLp.toLp 2 y) ^ (1 / 2 : ℝ) := by
  have hcl : IsClosed {p : Vec d × Vec d | edist (u p.1) (u p.2) ≤
      H * edist (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) ^ (1 / 2 : ℝ)} := by
    have h1 : Continuous fun p : Vec d × Vec d ↦ edist (WithLp.toLp 2 p.1) (WithLp.toLp 2 p.2) :=
      ((PiLp.continuous_toLp 2 _).comp continuous_fst).edist ((PiLp.continuous_toLp 2 _).comp continuous_snd)
    exact isClosed_le (by fun_prop) ((ENNReal.continuous_const_mul hH).comp (ENNReal.continuous_rpow_const.comp h1))
  have hmem : (x, y) ∈ closure (cube (0 : Vec d) 0 ×ˢ cube (0 : Vec d) 0) := by
    rw [closure_prod_eq]; exact ⟨hx, hy⟩
  refine hcl.closure_subset_iff.2 (fun p hp ↦ ?_) hmem
  have hm : MemHolder (1 / 2 : ℝ≥0) (fun x : {x : EuclideanSpace ℝ (Fin d) | WithLp.ofLp x ∈ cube 0 0} ↦
      u (WithLp.ofLp x.1)) := eHolderNorm_ne_top.1 (ne_top_of_le_ne_top hH hle)
  have h := hm.holderWith ⟨WithLp.toLp 2 p.1, hp.1⟩ ⟨WithLp.toLp 2 p.2, hp.2⟩
  rw [hm.coe_nnHolderNorm_eq_eHolderNorm] at h
  refine (h.trans (mul_le_mul' hle le_rfl)).trans_eq ?_
  simp [Subtype.edist_eq]

/-- **The Hölder bound** `L_j(I) ≤ √d [u]_{C^{0,1/2}(D)} 3^{(m+j)/2}`, with the seminorm of Lemma 6.4(d). -/
theorem iSup_faceGrad_le_eHolderNorm [NeZero d] {u : Vec d → ℝ} (hu : Continuous u) (m j : ℕ) {z : Fin d → ℤ}
    (hz : cube (latticePt (-(m : ℤ)) z) (-(m : ℤ)) ⊆ cube 0 0) :
    ⨆ y ∈ cellIndex d (-((m : ℤ) + j)) (-(m : ℤ)), ENNReal.ofReal (vecNorm (cubeFaceGrad
      (latticePt (-(m : ℤ)) z + latticePt (-((m : ℤ) + j)) y) (-((m : ℤ) + j)) u)) ≤
      ENNReal.ofReal (√d * (3 : ℝ) ^ (((m : ℝ) + j) / 2)) *
        eHolderNorm (1 / 2 : ℝ≥0) (fun x : {x : EuclideanSpace ℝ (Fin d) | WithLp.ofLp x ∈ cube 0 0} ↦
          u (WithLp.ofLp x.1)) := by
  set H := eHolderNorm (1 / 2 : ℝ≥0) (fun x : {x : EuclideanSpace ℝ (Fin d) | WithLp.ofLp x ∈ cube 0 0} ↦
    u (WithLp.ofLp x.1)) with hH
  have hd : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos d)
  rcases eq_or_ne H ⊤ with htop | htop
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
    exact le_top
  refine iSup₂_le fun y hy ↦ ?_
  set n : ℤ := -((m : ℤ) + j) with hn
  set c := latticePt (-(m : ℤ)) z + latticePt n y with hc
  have h3 : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hB : vecNorm (cubeFaceGrad c n u) ≤ √d * ((3 : ℝ) ^ (-n) * (H.toReal * ((3 : ℝ) ^ n) ^ (1 / 2 : ℝ))) := by
    refine vecNorm_cubeFaceGrad_le _ _ hu (by positivity) fun a x hx ↦ ?_
    obtain ⟨h1, h2⟩ := update_mem_closure_unit (cell_subset_unit hz hy) a hx
    have h := edist_le_eHolderNorm_of_mem_closure hu htop le_rfl h1 h2
    have e : dist (WithLp.toLp 2 (Function.update x a (c a + (3 : ℝ) ^ n / 2)))
        (WithLp.toLp 2 (Function.update x a (c a - (3 : ℝ) ^ n / 2))) = (3 : ℝ) ^ n := by
      have e' : Function.update x a (c a + (3 : ℝ) ^ n / 2) - Function.update x a (c a - (3 : ℝ) ^ n / 2) =
          Pi.single a ((3 : ℝ) ^ n) := by
        funext b
        by_cases hb : b = a
        · subst hb; simp
        · simp [hb]
      rw [dist_eq_norm, ← WithLp.toLp_sub, e']
      simp
    rw [edist_dist, edist_dist, e, Real.dist_eq, ENNReal.ofReal_rpow_of_pos h3, ← ENNReal.ofReal_toReal htop,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  have e : (3 : ℝ) ^ (-n) * ((3 : ℝ) ^ n) ^ (1 / 2 : ℝ) = (3 : ℝ) ^ (((m : ℝ) + j) / 2) := by
    rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), hn]
    congr 1; push_cast; ring
  refine (ENNReal.ofReal_le_ofReal hB).trans_eq ?_
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ← e]
  congr 1; ring

end ScalarMultifractal.Oscillation.Depth
