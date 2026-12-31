module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.HomogDet.Besov
import Homogenization.Besov.Localization
import Homogenization.Geometry.CubeColoring

/-!
# The elementary inequalities for `𝔥_s` of ABK26, Appendix C

AZ Lemma `l.pre.homog`(e),(j) cites ABK26 (C.5), the fractional Poincaré inequality (here with
`p = 2` and `L²` on the left: AZ `05:431`, `13:83`), and (C.10), the superadditivity of `𝔥_s²`
over triadic subcubes (AZ `05:439`). AZ `05:443` also lowers the index of `𝔥_s`. All three hold on
rotated cubes.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ} {R : Mat d}

private theorem homogDet2_eq_of_vecNorm_sub_eq_zero {y z : Vec d} (h : vecNorm (y - z) = 0) :
    y = z := by
  have hsq : vecNormSq (y - z) = 0 := by
    rw [← Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq, h]; ring
  simp only [vecNormSq, vecDot] at hsq
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg ((y - z) j)).1 hsq i
    (Finset.mem_univ i)
  exact sub_eq_zero.1 (mul_self_eq_zero.1 this)

private theorem rotCube_finite_volume (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (l : ℤ) :
    MeasurableSet (rotCube R x l) ∧
      volume (rotCube R x l) = ENNReal.ofReal (((3 : ℝ) ^ l) ^ d) := by
  refine ⟨(rotCube_isDomain hR x l).1.measurableSet, ?_⟩
  have h := volume_cube_eq_rotCube hR x 0 l
  rw [add_zero, cube_zero_eq] at h
  rw [← h, ← ENNReal.ofReal_toReal (volume_openCubeSet_lt_top (originCube d l)).ne,
    volume_openCubeSet_toReal, cubeVolume_eq_scaleFactor_pow]
  rfl

private theorem vecNorm_sub_le_of_mem_rotCube (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {l : ℤ} {y z : Vec d} (hy : y ∈ rotCube R x l) (hz : z ∈ rotCube R x l) :
    vecNorm (y - z) ≤ Real.sqrt d * (3 : ℝ) ^ l := by
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hy
  obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hz
  have h : matVecMul R (x +ᵥ a) - matVecMul R (x +ᵥ b) = matVecMul R (a - b) := by
    change R.mulVec (x + a) - R.mulVec (x + b) = R.mulVec (a - b)
    rw [← Matrix.mulVec_sub, add_sub_add_left_eq_sub]
  rw [h, vecNorm_matVecMul_orthogonal hR]
  refine (sq_le_sq₀ (vecNorm_nonneg _) (by positivity)).1 ?_
  rw [Homogenization.Book.Ch02.vecNorm_sq_eq_vecNormSq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [mem_openCubeSet_originCube_iff] at ha hb
  refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ ((3 : ℝ) ^ l) ^ 2) fun i _ ↦ ?_).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [← sq]
  refine sq_le_sq' ?_ ?_ <;> simp only [Pi.sub_apply] <;>
    linarith [(ha i).1, (ha i).2, (hb i).1, (hb i).2]

/-! ### The fractional Poincaré inequality (C.5) -/

/-- The variance form of (C.5) on a set of diameter at most `D`. -/
private theorem lintegral_sub_average_le_fracSeminorm {U : Set (Vec d)} (hU : MeasurableSet U)
    (hU0 : volume U ≠ 0) (hUt : volume U ≠ ∞) {D : ℝ} (hD : 0 < D)
    (hdiam : ∀ y ∈ U, ∀ z ∈ U, vecNorm (y - z) ≤ D) {s : ℝ} (hs : 0 ≤ s)
    {g : Vec d → Vec d} (hg : MemVectorL2 U g) :
    ∫⁻ y in U, ENNReal.ofReal (vecNormSq (g y - volumeAverageVec U g)) ≤
      ENNReal.ofReal D ^ ((d : ℝ) + 2 * s) * fracSeminorm s U g ^ 2 := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hUt
  set V : ℝ := (volume U).toReal with hVdef
  have hV : 0 < V := ENNReal.toReal_pos hU0 hUt
  have hVU : volume U = ENNReal.ofReal V := (ENNReal.ofReal_toReal hUt).symm
  set p : ℝ := (d : ℝ) + 2 * s with hp
  have hp0 : 0 ≤ p := by positivity
  set K : ℝ≥0∞ := ENNReal.ofReal D ^ (-p) with hK
  have hD0 : ENNReal.ofReal D ≠ 0 := (ENNReal.ofReal_pos.2 hD).ne'
  have hKK : ENNReal.ofReal D ^ p * K = 1 := by
    rw [hK, ← ENNReal.rpow_add _ _ hD0 ENNReal.ofReal_ne_top, add_neg_cancel,
      ENNReal.rpow_zero]
  have hgi : ∀ i, MemLp (fun y ↦ g y i) 2 (volume.restrict U) := fun i ↦ MemLp.eval hg i
  have hsq : ∀ c : Vec d, Integrable (fun z ↦ vecNormSq (c - g z)) (volume.restrict U) := by
    intro c
    change Integrable (fun z ↦ ∑ i, (c - g z) i * (c - g z) i) (volume.restrict U)
    refine integrable_finsetSum _ fun i _ ↦ ?_
    simpa only [sq, Pi.sub_apply] using ((memLp_const (c i)).sub (hgi i)).integrable_sq
  have hpt : ∀ c : Vec d, V * vecNormSq (c - volumeAverageVec U g) ≤
      ∫ z in U, vecNormSq (c - g z) := by
    intro c
    have hcomp : ∀ i, V * ((c i - volumeAverageVec U g i) * (c i - volumeAverageVec U g i)) ≤
        ∫ z in U, (c i - g z i) * (c i - g z i) := by
      intro i
      set m : ℝ := volumeAverageVec U g i with hm
      have hint : ∫ z in U, g z i = V * m := by
        rw [hm]
        change _ = V * (V⁻¹ * _)
        rw [mul_inv_cancel_left₀ hV.ne']
      have h1 : Integrable (fun z ↦ (m - g z i) * (m - g z i)) (volume.restrict U) := by
        simpa only [sq, Pi.sub_apply] using ((memLp_const m).sub (hgi i)).integrable_sq
      have h2 : Integrable (fun z ↦ g z i) (volume.restrict U) := (hgi i).integrable one_le_two
      have h3 : Integrable (fun z ↦ m - g z i) (volume.restrict U) := (integrable_const m).sub h2
      have hexp : (fun z ↦ (c i - g z i) * (c i - g z i)) = fun z ↦
          ((m - g z i) * (m - g z i) + 2 * (c i - m) * (m - g z i)) +
            (c i - m) * (c i - m) := funext fun z ↦ by ring
      have h4 : ∫ z in U, (m - g z i) = 0 := by
        rw [integral_sub (integrable_const m) h2, setIntegral_const, hint]
        simp [Measure.real, ← hVdef]
      have h5 : Integrable (fun z ↦ (m - g z i) * (m - g z i) + 2 * (c i - m) * (m - g z i))
          (volume.restrict U) := h1.add (h3.const_mul _)
      rw [hexp, integral_add h5 (integrable_const _),
        integral_add h1 (h3.const_mul _), integral_const_mul, h4, setIntegral_const]
      simp only [Measure.real, ← hVdef, smul_eq_mul, mul_zero, add_zero]
      exact le_add_of_nonneg_left (integral_nonneg fun z ↦ mul_self_nonneg _)
    change V * ∑ i, (c i - volumeAverageVec U g i) * (c i - volumeAverageVec U g i) ≤
      ∫ z in U, ∑ i, (c i - g z i) * (c i - g z i)
    rw [Finset.mul_sum, integral_finsetSum]
    · exact Finset.sum_le_sum fun i _ ↦ hcomp i
    · intro i _
      simpa only [sq, Pi.sub_apply] using ((memLp_const (c i)).sub (hgi i)).integrable_sq
  have hinner : ∀ y ∈ U, ENNReal.ofReal V *
      ENNReal.ofReal (vecNormSq (g y - volumeAverageVec U g)) * K ≤
      ∫⁻ z in U, ENNReal.ofReal (vecNormSq (g y - g z)) *
        ENNReal.ofReal (vecNorm (y - z)) ^ (-p) := by
    intro y hy
    have h1 : ENNReal.ofReal V * ENNReal.ofReal (vecNormSq (g y - volumeAverageVec U g)) ≤
        ∫⁻ z in U, ENNReal.ofReal (vecNormSq (g y - g z)) := by
      rw [← ENNReal.ofReal_mul hV.le, ← ofReal_integral_eq_lintegral_ofReal (hsq (g y))
        (.of_forall fun z ↦ vecNormSq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hpt (g y))
    refine (mul_le_mul_left h1 K).trans ?_
    rw [← lintegral_mul_const' K _
      (ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.2 hD0) ENNReal.ofReal_ne_top)]
    refine setLIntegral_mono' hU fun z hz ↦ ?_
    rcases eq_or_ne (vecNorm (y - z)) 0 with h0 | h0
    · rw [homogDet2_eq_of_vecNorm_sub_eq_zero h0]
      simp [vecNormSq, vecDot]
    refine mul_le_mul_right ?_ _
    rw [hK, ENNReal.rpow_neg, ENNReal.rpow_neg]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (hdiam y hy z hz)) hp0)
  have houter := setLIntegral_mono' (μ := volume) hU hinner
  rw [lintegral_mul_const' K _
      (ENNReal.rpow_ne_top_of_nonneg' (pos_iff_ne_zero.2 hD0) ENNReal.ofReal_ne_top),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at houter
  have hh : fracSeminorm s U g ^ 2 = (ENNReal.ofReal V)⁻¹ *
      ∫⁻ y in U, ∫⁻ z in U, ENNReal.ofReal (vecNormSq (g y - g z)) *
        ENNReal.ofReal (vecNorm (y - z)) ^ (-p) := by
    rw [fracSeminorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, hVU]
    norm_num [hp]
  rw [hh]
  set I := ∫⁻ y in U, ENNReal.ofReal (vecNormSq (g y - volumeAverageVec U g))
  set J := ∫⁻ y in U, ∫⁻ z in U, ENNReal.ofReal (vecNormSq (g y - g z)) *
    ENNReal.ofReal (vecNorm (y - z)) ^ (-p)
  have hV0 : ENNReal.ofReal V ≠ 0 := (ENNReal.ofReal_pos.2 hV).ne'
  calc I = ENNReal.ofReal D ^ p * ((ENNReal.ofReal V)⁻¹ * (ENNReal.ofReal V * I * K)) := by
        rw [mul_assoc (ENNReal.ofReal V),
          ENNReal.inv_mul_cancel_left hV0 ENNReal.ofReal_ne_top, mul_left_comm, hKK, mul_one]
    _ ≤ ENNReal.ofReal D ^ p * ((ENNReal.ofReal V)⁻¹ * J) := by gcongr

/-- ABK26 (C.5) with `p = 2` and `L²` on the left, on `R(x + □_l)`:
`‖g - (g)_Q‖_{L̲²(Q)} ≤ C 3^{sl} 𝔥_s(g;Q)`. -/
theorem exists_l2_sub_average_le_fracSeminorm (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ g : Vec d → Vec d,
        MemVectorL2 (rotCube R x l) g →
        ENNReal.ofReal (Real.sqrt (volumeAverage (rotCube R x l)
            fun y ↦ vecNormSq (g y - volumeAverageVec (rotCube R x l) g))) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ (s * l)) * fracSeminorm s (rotCube R x l) g := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hsd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 hd
  refine ⟨Real.sqrt (Real.sqrt d ^ ((d : ℝ) + 2)), by positivity,
    fun R hR x l s hs hs1 g hg ↦ ?_⟩
  obtain ⟨hmeas, hvol⟩ := rotCube_finite_volume hR x l
  set U := rotCube R x l
  have h3 : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  have hV : (0 : ℝ) < ((3 : ℝ) ^ l) ^ d := pow_pos h3 d
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 (hvol ▸ ENNReal.ofReal_ne_top)
  have hD : 0 < Real.sqrt d * (3 : ℝ) ^ l := mul_pos (by linarith) h3
  have hmain := lintegral_sub_average_le_fracSeminorm hmeas
    (by rw [hvol]; exact (ENNReal.ofReal_pos.2 hV).ne') (by rw [hvol]; exact ENNReal.ofReal_ne_top)
    hD (fun y hy z hz ↦ vecNorm_sub_le_of_mem_rotCube hR hy hz) hs hg
  have hint : Integrable (fun y ↦ vecNormSq (g y - volumeAverageVec U g))
      (volume.restrict U) := by
    change Integrable (fun y ↦ ∑ i, (g y - volumeAverageVec U g) i *
      (g y - volumeAverageVec U g) i) (volume.restrict U)
    refine integrable_finsetSum _ fun i _ ↦ ?_
    simpa only [sq, Pi.sub_apply] using
      ((MemLp.eval hg i).sub (memLp_const (volumeAverageVec U g i))).integrable_sq
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun y ↦ vecNormSq_nonneg _)] at hmain
  set I := ∫ y in U, vecNormSq (g y - volumeAverageVec U g) with hI
  have havg : volumeAverage U (fun y ↦ vecNormSq (g y - volumeAverageVec U g)) =
      (((3 : ℝ) ^ l) ^ d)⁻¹ * I := by
    rw [volumeAverage, hvol, ENNReal.toReal_ofReal hV.le]
  rcases eq_or_ne (fracSeminorm s U g) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (mul_pos (Real.sqrt_pos.2
        (Real.rpow_pos_of_pos (by linarith) _)) (Real.rpow_pos_of_pos three_pos _))).ne'
  set H := (fracSeminorm s U g).toReal with hH
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal htop, ← hH, ENNReal.ofReal_rpow_of_pos hD,
    ← ENNReal.ofReal_pow hH0, ← ENNReal.ofReal_mul (Real.rpow_nonneg hD.le _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hD.le _) (sq_nonneg _))] at hmain
  rw [← ENNReal.ofReal_toReal htop, ← hH, ← ENNReal.ofReal_mul (by positivity), havg]
  refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left (by positivity)).2 ?_)
  have hsplit : (Real.sqrt d * (3 : ℝ) ^ l) ^ ((d : ℝ) + 2 * s) =
      Real.sqrt d ^ ((d : ℝ) + 2 * s) * (((3 : ℝ) ^ l) ^ d * ((3 : ℝ) ^ (s * l)) ^ 2) := by
    rw [Real.mul_rpow (Real.sqrt_nonneg _) h3.le, Real.rpow_add h3, Real.rpow_natCast]
    congr 2
    rw [← Real.rpow_intCast, ← Real.rpow_mul three_pos.le, ← Real.rpow_mul_natCast three_pos.le]
    congr 1
    push_cast
    ring
  rw [mul_pow, mul_pow, Real.sq_sqrt (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
    inv_mul_le_iff₀ hV]
  refine hmain.trans ?_
  rw [hsplit]
  have hmono : Real.sqrt d ^ ((d : ℝ) + 2 * s) ≤ Real.sqrt d ^ ((d : ℝ) + 2) :=
    Real.rpow_le_rpow_of_exponent_le hsd (by linarith)
  calc _ ≤ Real.sqrt d ^ ((d : ℝ) + 2) * (((3 : ℝ) ^ l) ^ d * ((3 : ℝ) ^ (s * l)) ^ 2) * H ^ 2 := by
        gcongr
    _ = _ := by ring

/-- (C.5) for a scalar function: `M(Q;w) ≤ C 3^{(s-1)l} 𝔥_s(w;Q)`, where the scalar `𝔥_s(w;Q)` is
`𝔥_s` of the field `w e₀` (AZ `13:83`). -/
theorem exists_cubeOscillation_le_fracSeminorm (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ w : Vec d → ℝ,
        MemLp w 2 (volume.restrict (rotCube R x l)) →
        ENNReal.ofReal (cubeOscillation (rotCube R x l) l w) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ ((s - 1) * l)) *
            fracSeminorm s (rotCube R x l) (fun y ↦ Pi.single 0 (w y)) := by
  obtain ⟨C, hC, H⟩ := exists_l2_sub_average_le_fracSeminorm d
  refine ⟨C, hC, fun R hR x l s hs hs1 w hw ↦ ?_⟩
  have hmem : MemVectorL2 (rotCube R x l) fun y ↦ Pi.single 0 (w y) := by
    refine MemLp.of_eval fun i ↦ ?_
    rcases eq_or_ne i 0 with rfl | hi
    · simpa using hw
    · simp only [Pi.single_eq_of_ne hi]
      exact MemLp.zero
  have h := H R hR x l s hs hs1 _ hmem
  have havg : volumeAverageVec (rotCube R x l) (fun y ↦ Pi.single 0 (w y)) =
      Pi.single 0 (volumeAverage (rotCube R x l) w) := by
    funext i
    change volumeAverage _ (fun y ↦ (Pi.single 0 (w y) : Vec d) i) = _
    rcases eq_or_ne i 0 with rfl | hi
    · simp
    · simp [Pi.single_eq_of_ne hi, volumeAverage]
  have hsq : ∀ a : ℝ, vecNormSq (Pi.single 0 a : Vec d) = a ^ 2 := fun a ↦ by
    rw [vecNormSq, vecDot, Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
      (by simp), Pi.single_eq_same, sq]
  simp only [havg, ← Pi.single_sub, hsq] at h
  have h3 : (3 : ℝ) ^ ((s - 1) * l) = (3 : ℝ) ^ (-l) * (3 : ℝ) ^ (s * l) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add three_pos]
    congr 1
    push_cast
    ring
  have h3' : (0 : ℝ) ≤ (3 : ℝ) ^ (-l) := zpow_nonneg zero_le_three _
  rw [cubeOscillation, Algsuperdiff.Section4.Support.normalizedL2On, ENNReal.ofReal_mul h3', h3,
    show C * ((3 : ℝ) ^ (-l) * (3 : ℝ) ^ (s * l)) = (3 : ℝ) ^ (-l) * (C * (3 : ℝ) ^ (s * l))
      by ring, ENNReal.ofReal_mul h3', mul_assoc]
  exact mul_le_mul_right h _

/-! ### Lowering the index -/

/-- `𝔥_t(g;Q) ≤ C 3^{(s-t)l} 𝔥_s(g;Q)` for `t ≤ s` (AZ `05:443`). -/
theorem exists_fracSeminorm_le_of_index_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (s t : ℝ), t ≤ s → s - t ≤ 1 → ∀ g : Vec d → Vec d,
        fracSeminorm t (rotCube R x l) g ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ ((s - t) * l)) * fracSeminorm s (rotCube R x l) g := by
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  have hsd : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 hd
  refine ⟨Real.sqrt d, by positivity, fun R hR x l s t hts hst g ↦ ?_⟩
  obtain ⟨hmeas, -⟩ := rotCube_finite_volume hR x l
  set U := rotCube R x l with hU
  have h3 : (0 : ℝ) < (3 : ℝ) ^ l := zpow_pos three_pos _
  have hD : 0 < Real.sqrt d * (3 : ℝ) ^ l := mul_pos (by linarith) h3
  set D := Real.sqrt d * (3 : ℝ) ^ l with hDdef
  have hD0 : ENNReal.ofReal D ≠ 0 := (ENNReal.ofReal_pos.2 hD).ne'
  set K : ℝ≥0∞ := ENNReal.ofReal D ^ (2 * (s - t)) with hK
  have hKt : K ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) ENNReal.ofReal_ne_top
  have hpt : ∀ y ∈ U, ∀ z ∈ U, ENNReal.ofReal (vecNormSq (g y - g z)) *
        ENNReal.ofReal (vecNorm (y - z)) ^ (-((d : ℝ) + 2 * t)) ≤
      K * (ENNReal.ofReal (vecNormSq (g y - g z)) *
        ENNReal.ofReal (vecNorm (y - z)) ^ (-((d : ℝ) + 2 * s))) := by
    intro y hy z hz
    rcases eq_or_ne (vecNorm (y - z)) 0 with h0 | h0
    · rw [homogDet2_eq_of_vecNorm_sub_eq_zero h0]
      simp [vecNormSq, vecDot]
    have h0' : ENNReal.ofReal (vecNorm (y - z)) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (lt_of_le_of_ne (vecNorm_nonneg _) h0.symm)).ne'
    rw [mul_left_comm K, show -((d : ℝ) + 2 * t) = 2 * (s - t) + -((d : ℝ) + 2 * s) by ring,
      ENNReal.rpow_add _ _ h0' ENNReal.ofReal_ne_top]
    exact mul_le_mul_right (mul_le_mul_left (ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (vecNorm_sub_le_of_mem_rotCube hR hy hz)) (by linarith)) _) _
  have hint : (∫⁻ y in U, ∫⁻ z in U, ENNReal.ofReal (vecNormSq (g y - g z)) *
        ENNReal.ofReal (vecNorm (y - z)) ^ (-((d : ℝ) + 2 * t))) ≤
      K * ∫⁻ y in U, ∫⁻ z in U, ENNReal.ofReal (vecNormSq (g y - g z)) *
        ENNReal.ofReal (vecNorm (y - z)) ^ (-((d : ℝ) + 2 * s)) := by
    rw [← lintegral_const_mul' K _ hKt]
    refine setLIntegral_mono' hmeas fun y hy ↦ ?_
    rw [← lintegral_const_mul' K _ hKt]
    exact setLIntegral_mono' hmeas fun z hz ↦ hpt y hy z hz
  have hroot : K ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt d * (3 : ℝ) ^ ((s - t) * l)) := by
    rw [hK, ← ENNReal.rpow_mul, show 2 * (s - t) * (1 / 2) = s - t by ring,
      ENNReal.ofReal_rpow_of_pos hD, hDdef, Real.mul_rpow (Real.sqrt_nonneg _) h3.le,
      ← Real.rpow_intCast, ← Real.rpow_mul three_pos.le, mul_comm (l : ℝ)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
      (Real.rpow_nonneg three_pos.le _))
    exact (Real.rpow_le_rpow_of_exponent_le hsd hst).trans_eq (Real.rpow_one _)
  unfold fracSeminorm
  refine (ENNReal.rpow_le_rpow (mul_le_mul_right hint _) (by norm_num)).trans ?_
  rw [mul_left_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact mul_le_mul_left hroot _

/-! ### Superadditivity (C.10) -/

/-- ABK26 (C.10) with `p = 2`, on `R(x + □_l)`: the average of `𝔥_s(g;Q')²` over the triadic
subcubes `Q'` of scale `k` is at most `𝔥_s(g;Q)²`. -/
theorem average_fracSeminorm_sq_le (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) {k l : ℤ} (hk : k ≤ l) (s : ℝ) (g : Vec d → Vec d) :
    (∑ᶠ z ∈ cellIndex d k l,
        fracSeminorm s (rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k) g ^ 2) /
        (cellIndex d k l).ncard ≤ fracSeminorm s (rotCube R x l) g ^ 2 := by
  set V : (Fin d → ℤ) → Set (Vec d) := fun z ↦
    rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k with hVdef
  have hfin := finite_cellIndex_of_le (d := d) hk
  set S := hfin.toFinset with hS
  have hmem : ∀ z ∈ S, z ∈ cellIndex d k l := fun z hz ↦ hfin.mem_toFinset.1 hz
  have hsub : ∀ z ∈ S, V z ⊆ rotCube R x l := fun z hz ↦
    Set.image_mono ((cube_cellPartition hk x).2.1 z (hmem z hz))
  have hmeas : ∀ z, MeasurableSet (V z) := fun z ↦ (rotCube_finite_volume hR _ _).1
  have hvol : ∀ z, volume (V z) = ENNReal.ofReal (((3 : ℝ) ^ k) ^ d) := fun z ↦
    (rotCube_finite_volume hR _ _).2
  have hdisj : (S : Set (Fin d → ℤ)).PairwiseDisjoint V := fun z hz w hw hzw ↦
    (Set.disjoint_image_iff (Function.LeftInverse.injective
      (matVecMul_transpose_matVecMul hR))).2
      ((cube_cellPartition hk x).1 (hmem z hz) (hmem w hw) hzw)
  have hcard : ((3 : ℝ) ^ l) ^ d = (S.card : ℝ) * ((3 : ℝ) ^ k) ^ d := by
    have hn : S.card = (descendantsAtScale (originCube d l) k).card := by
      rw [← ncard_cellIndex_eq hk, Set.ncard_eq_toFinset_card _ hfin]
    have hD : descendantsAtScale (originCube d l) k =
        descendantsAtDepth (originCube d l) (l - k).toNat := by
      rw [descendantsAtScale_eq_descendantsAtDepth (originCube d l) (by exact hk)]
      rfl
    obtain ⟨Q, hQ⟩ := descendantsAtDepth_nonempty (originCube d l) (l - k).toNat
    have h := cubeVolume_eq_card_mul_cubeVolume_of_mem_descendantsAtDepth hQ
    have hQs : Q.scale = k := by
      rw [← hD] at hQ
      exact scale_eq_of_mem_descendantsAtScale hQ
    rw [cubeVolume_eq_scaleFactor_pow, cubeVolume_eq_scaleFactor_pow, ← hD, ← hn,
      cubeScaleFactor, cubeScaleFactor, hQs] at h
    exact h
  have hsq : ∀ A : Set (Vec d), fracSeminorm s A g ^ 2 = (volume A)⁻¹ *
      ∫⁻ y in A, ∫⁻ z in A, ENNReal.ofReal (vecNormSq (g y - g z)) *
        ENNReal.ofReal (vecNorm (y - z)) ^ (-((d : ℝ) + 2 * s)) := fun A ↦ by
    rw [fracSeminorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  set F : Vec d → ℝ≥0∞ := fun y ↦ ∫⁻ z in rotCube R x l,
    ENNReal.ofReal (vecNormSq (g y - g z)) *
      ENNReal.ofReal (vecNorm (y - z)) ^ (-((d : ℝ) + 2 * s)) with hF
  have hsum : ∑ z ∈ S, fracSeminorm s (V z) g ^ 2 ≤
      (ENNReal.ofReal (((3 : ℝ) ^ k) ^ d))⁻¹ * ∫⁻ y in rotCube R x l, F y := by
    have h1 : ∀ z ∈ S, fracSeminorm s (V z) g ^ 2 ≤
        (ENNReal.ofReal (((3 : ℝ) ^ k) ^ d))⁻¹ * ∫⁻ y in V z, F y := by
      intro z hz
      rw [hsq, hvol]
      exact mul_le_mul_right (setLIntegral_mono' (hmeas z) fun y _ ↦
        lintegral_mono_set (hsub z hz)) _
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, ← lintegral_biUnion_finset hdisj fun z _ ↦ hmeas z]
    exact mul_le_mul_right (lintegral_mono_set (Set.iUnion₂_subset hsub)) _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin, ← hS, hsq,
    (rotCube_finite_volume hR x l).2, hcard]
  have h3 : (0 : ℝ) < ((3 : ℝ) ^ k) ^ d := pow_pos (zpow_pos three_pos _) d
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inl (ENNReal.natCast_ne_top _)),
    mul_assoc, ENNReal.div_eq_inv_mul]
  exact mul_le_mul_right hsum _

end AnomalousScaling
