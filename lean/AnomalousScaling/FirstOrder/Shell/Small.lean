module

public import AnomalousScaling.FirstOrder.Defs.Cells
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.FirstOrder.Shell.Glue
import AnomalousScaling.FirstOrder.Shell.Means
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainB.Cells
import AnomalousScaling.TwoLevel.ChainB.Geometry
import AnomalousScaling.TwoLevel.ChainB.ShellBounds

/-!
# The partition forcing on a cube of scale at most `k`

AZ §13, proof of Lemma `l.fo.shell`(a), `sections/13-first-order.tex:86-100`: for a cube `W` of
scale `n ≤ k` in `V` and `G = 𝔊^V_k(φ)`, `‖G‖_{L̲²(W)} ≤ C 𝔰 b` and
`3^{sn} 𝔥_s(G;W) ≤ C 𝔰 b`, where `𝔰` bounds the weight of the shell on `W` and `b` the
oscillations of `φ` on the cubes of `W`. The second bound uses the difference
`G(x) - G(x') = ∑_y [(g_{k,y}(x) - g_{k,y}(x'))(φ(x) - c_y) + g_{k,y}(x')(φ(x) - φ(x'))]`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg vecNorm_sq_eq_vecNormSq)
open Algsuperdiff.Frozen.Assumptions
open AnomalousScaling.TwoLevel (partitionForcing partitionShell partitionSupport)
open Algsuperdiff.Section4.Support (normalizedL2On)
open scoped ENNReal Pointwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

/-- `𝔥_s(g;U)` depends on `g` only up to a null set of `U`. -/
theorem foShell_fracSeminorm_congr (s : ℝ) {U : Set (Vec d)} {g g' : Vec d → Vec d}
    (h : g =ᵐ[volume.restrict U] g') : fracSeminorm s U g = fracSeminorm s U g' := by
  unfold fracSeminorm
  refine congrArg (fun I ↦ ((volume U)⁻¹ * I) ^ (1 / 2 : ℝ)) (lintegral_congr_ae ?_)
  filter_upwards [h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hx, hy]

/-- The oscillations depend on `φ` only up to a null set of the cube. -/
theorem foShell_foOsc_congr [NeZero d] (s : ℝ) {x : Vec d} {l : ℤ} {φ ψ : Vec d → ℝ}
    (h : φ =ᵐ[volume.restrict (cube x l)] ψ) :
    cubeOscillation (cube x l) l φ = cubeOscillation (cube x l) l ψ ∧
      foOsc s x l φ = foOsc s x l ψ := by
  have hm : volumeAverage (cube x l) φ = volumeAverage (cube x l) ψ :=
    congrArg (_ * ·) (integral_congr_ae h)
  have hM : cubeOscillation (cube x l) l φ = cubeOscillation (cube x l) l ψ := by
    unfold cubeOscillation Algsuperdiff.Section4.Support.normalizedL2On volumeAverage
    unfold volumeAverage at hm
    rw [hm]
    refine congrArg (fun I ↦ _ * Real.sqrt (_ * I)) (integral_congr_ae ?_)
    filter_upwards [h] with y hy
    rw [hy]
  refine ⟨hM, ?_⟩
  rw [foOsc, foOsc, hM, foShell_fracSeminorm_congr s (g' := fun y ↦ Pi.single 0 (ψ y))
    (h.mono fun y hy ↦ by simp only [hy])]

/-- The Lipschitz bound of a field with bounded derivative on a convex set, in the Euclidean
norm. -/
private theorem foShell_lipschitz {B : Set (Vec d)} (hB : Convex ℝ B) {g : Vec d → Vec d}
    (hg : ContDiff ℝ 1 g) {L : ℝ}
    (hd : ∀ z ∈ B, ∀ v : Vec d, vecNorm v ≤ 1 → vecNorm (fderiv ℝ g z v) ≤ L)
    {x y : Vec d} (hx : x ∈ B) (hy : y ∈ B) : vecNorm (g x - g y) ≤ L * vecNorm (x - y) := by
  rcases (vecNorm_nonneg (x - y)).eq_or_lt with h0 | h0
  · have h1 : ‖x - y‖ ≤ 0 :=
      h0 ▸ Algsuperdiff.Frozen.Assumptions.ShellField.norm_vec_le_vecNorm (x - y)
    have hz : vecNorm (0 : Vec d) = 0 := by simp [Homogenization.Book.Ch02.vecNorm]
    rw [sub_eq_zero.1 (norm_le_zero_iff.1 h1), sub_self, sub_self, hz, mul_zero]
  set e : Vec d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm :
      Vec d →L[ℝ] EuclideanSpace ℝ (Fin d)) with he
  have hnorm : ∀ v : Vec d, ‖e v‖ = vecNorm v := fun v ↦ rfl
  set u : Vec d := (vecNorm (x - y))⁻¹ • (x - y) with hu
  have hu1 : vecNorm u ≤ 1 := by
    rw [hu, AnomalousScaling.TwoLevel.chain_vecNorm_smul, abs_inv, abs_of_pos h0, inv_mul_cancel₀ h0.ne']
  have hxy : x - y = vecNorm (x - y) • u := by rw [hu, smul_inv_smul₀ h0.ne']
  have hder : ∀ t : ℝ, HasDerivAt (fun t ↦ e (g (y + t • (x - y))))
      (e (fderiv ℝ g (y + t • (x - y)) (x - y))) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ y + t • (x - y)) (x - y) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
    exact e.hasFDerivAt.comp_hasDerivAt t
      ((hg.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h1)
  have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      ‖e (fderiv ℝ g (y + t • (x - y)) (x - y))‖ ≤ L * vecNorm (x - y) := fun t ht ↦ by
    have hp := hB.add_smul_sub_mem hy hx (Set.Ico_subset_Icc_self ht)
    have e1 : fderiv ℝ g (y + t • (x - y)) (x - y) =
        vecNorm (x - y) • fderiv ℝ g (y + t • (x - y)) u := by
      rw [← map_smul, ← hxy]
    rw [hnorm, e1, AnomalousScaling.TwoLevel.chain_vecNorm_smul, abs_of_pos h0, mul_comm L]
    exact mul_le_mul_of_nonneg_left (hd _ hp u hu1) h0.le
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t ↦ e (g (y + t • (x - y))))
    (fun t _ ↦ (hder t).hasDerivWithinAt) hbound
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at h
  rwa [← map_sub, hnorm] at h

/-- `𝔥_s(φ;W) ≤ C b 3^{(1-s)n}` on a cube `W` of scale `n ≤ k` (`13:98-100`). -/
private theorem foShell_frac_le [NeZero d] {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 1 / 2) {xV w : Vec d}
    {mV k n : ℤ} (hk : k ≤ mV) (φ : Vec d → ℝ) (hnk : n ≤ k) (hwV : cube w n ⊆ cube xV mV)
    {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ q ∈ foCubes xV mV k w n, foOsc s q.1 q.2 φ ≤ ENNReal.ofReal b) :
    fracSeminorm s (cube w n) (fun y ↦ Pi.single 0 (φ y)) ≤
      ENNReal.ofReal (9 * 3 ^ d * b * (3 : ℝ) ^ ((1 - s) * n)) := by
  obtain ⟨W, hW⟩ : ∃ W : Set (Vec d), W = cube w n := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = 3 ^ d := ⟨_, rfl⟩
  have hT0 : 0 < T := hT ▸ by positivity
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = ((3 : ℝ) ^ n) ^ d := ⟨_, rfl⟩
  have hv0 : 0 < v := hv ▸ by positivity
  rw [← hW, ← hT]
  have hWV : W ⊆ cube xV mV := hW ▸ hwV
  have hosc : ∀ (u : Vec d) (l : ℤ), foOsc s u l φ ≤ ENNReal.ofReal b →
      fracSeminorm s (cube u l) (fun y ↦ Pi.single 0 (φ y)) ≤
        ENNReal.ofReal (b * (3 : ℝ) ^ ((1 - s) * l)) := fun u l h ↦ by
    have h' := mul_le_mul' (le_refl (ENNReal.ofReal ((3 : ℝ) ^ ((1 - s) * l))))
      (le_add_self.trans h)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _),
      ← Real.rpow_add three_pos, show (1 - s) * (l : ℝ) + (s - 1) * l = 0 by ring,
      Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _), mul_comm _ b] at h'
    exact h'
  have h3s : 0 < (3 : ℝ) ^ ((1 - s) * n) := Real.rpow_pos_of_pos three_pos _
  rcases hnk.eq_or_lt with hn | hn
  · have hWdiam : ∀ p ∈ W, ∀ q ∈ W, ‖p - q‖ ≤ (3 : ℝ) ^ (k + 1) := fun p hp q hq ↦ by
      rw [hW] at hp hq
      have h1 := mem_cube_iff_norm_sub_lt.1 hp
      have h2 := mem_cube_iff_norm_sub_lt.1 hq
      have h := norm_sub_le_norm_sub_add_norm_sub p w q
      rw [norm_sub_rev w q] at h
      have : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (k + 1) := zpow_le_zpow_right₀ (by norm_num) (by lia)
      linarith only [h, h1, h2, this]
    obtain ⟨z, hz, hWz⟩ := foShell_exists_superset (k := k) (S := W) hWV hWdiam
    obtain ⟨l, hl⟩ : ∃ l : ℤ, l = foPlus mV k := ⟨_, rfl⟩
    rw [← hl] at hz hWz
    obtain ⟨u, hu⟩ : ∃ u : Vec d, u = xV + latticePt (l - 1) z := ⟨_, rfl⟩
    rw [← hu] at hWz
    have hlk : l ≤ k + 2 := hl ▸ min_le_left _ _
    have hnbhd : (cube u l ∩ foNbhd k W).Nonempty := by
      have h0 : (0 : ℝ) < (3 : ℝ) ^ (k + 1) := zpow_pos three_pos _
      obtain ⟨p, hp⟩ : W.Nonempty := hW ▸ (compare_cube_domain w n).2.1
      exact ⟨p, hWz hp, p, hp, 0, fun _ _ ↦ ⟨neg_lt_zero.2 h0, h0⟩, add_zero p⟩
    have hq : (u, l) ∈ foCubes xV mV k w n := Or.inl ⟨hl, ⟨z, hz, hu⟩, hW ▸ hnbhd⟩
    have hvol : ∀ (a : Vec d) (i : ℤ), volume (cube a i) =
        ENNReal.ofReal (((3 : ℝ) ^ i) ^ d) := fun a i ↦ by
      rw [← (compare_cube_domain a i).2.2.2,
        ENNReal.ofReal_toReal (compare_cube_domain a i).2.2.1]
    have hsub := foFracSeminorm_subset_le hWz (volume_cube_pos u l).ne'
      (volume_cube_lt_top u l).ne s fun y ↦ Pi.single 0 (φ y)
    have hratio : (volume (cube u l) / volume W) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal T := by
      have h9 : ((3 : ℝ) ^ l) ^ d ≤ T ^ 2 * v := by
        have e : T ^ 2 = (9 : ℝ) ^ d := by
          rw [hT, ← pow_mul, mul_comm, pow_mul]
          norm_num
        rw [e, hv, ← mul_pow, hn]
        refine pow_le_pow_left₀ (zpow_nonneg zero_le_three _)
          ((zpow_le_zpow_right₀ (by norm_num) hlk).trans_eq ?_) d
        rw [zpow_add₀ (three_ne_zero' ℝ), mul_comm]
        norm_num
      have hWv : volume W = ENNReal.ofReal v := by rw [hW, hvol, hv]
      rw [hvol, hWv, ← ENNReal.ofReal_div_of_pos hv0,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
      refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨hT0.le, ?_⟩)
      rw [div_le_iff₀ hv0]
      exact h9
    have h1 : fracSeminorm s (cube u l) (fun y ↦ Pi.single 0 (φ y)) ≤
        ENNReal.ofReal (b * (3 : ℝ) ^ ((1 - s) * l)) := hosc u l (hb (u, l) hq)
    refine hsub.trans ((mul_le_mul' hratio h1).trans ?_)
    rw [← ENNReal.ofReal_mul hT0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3l : (3 : ℝ) ^ ((1 - s) * l) ≤ 9 * (3 : ℝ) ^ ((1 - s) * n) := by
      have hlr : (l : ℝ) ≤ n + 2 := by exact_mod_cast hn ▸ hlk
      have h1s : (0 : ℝ) ≤ 1 - s := by linarith only [hs2]
      refine (Real.rpow_le_rpow_of_exponent_le (z := (1 - s) * n + 2) (by norm_num)
        ?_).trans_eq ?_
      · nlinarith only [mul_le_mul_of_nonneg_left hlr h1s, hs]
      · rw [Real.rpow_add three_pos, mul_comm]
        norm_num
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3l hb0) hT0.le).trans_eq ?_
    ring
  · have hq : (w, n) ∈ foCubes xV mV k w n :=
      Or.inr ⟨hn, subset_rfl, hwV, le_rfl, le_min (by lia) (hnk.trans hk)⟩
    rw [hW]
    refine (hosc w n (hb (w, n) hq)).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right ?_ h3s.le))
    have h1 : (1 : ℝ) ≤ T := hT ▸ one_le_pow₀ (by norm_num)
    nlinarith only [hb0, h1]

/-- The double integral of `𝔥_s` for `∑_y (φ - c_y) g_y`, from the bounds of the `g_y`, the
oscillations of `φ` about the `c_y` and the seminorm of `φ` (`13:93-97`). -/
private theorem foShell_frac_sum [NeZero d] {ι : Type*} {s : ℝ} {W : Set (Vec d)}
    (hWm : MeasurableSet W)
    (hW0 : volume W ≠ 0) (hWfin : volume W ≠ ⊤) (Y : Finset ι) {φ : Vec d → ℝ}
    (hφm : Measurable φ) (c : ι → ℝ) (g : ι → Vec d → Vec d) {T K L N I H : ℝ} (hT0 : 0 ≤ T)
    (hN0 : 0 ≤ N) (hI0 : 0 ≤ I) (hH0 : 0 ≤ H) (hcard : (Y.card : ℝ) ≤ T)
    (hgK : ∀ y ∈ Y, ∀ p ∈ W, vecNorm (g y p) ≤ K)
    (hlip : ∀ y ∈ Y, ∀ p ∈ W, ∀ q ∈ W, vecNorm (g y p - g y q) ≤ L * vecNorm (p - q))
    (hint : ∀ y ∈ Y, Integrable (fun p ↦ (φ p - c y) ^ 2) (volume.restrict W))
    (hI : ∀ y ∈ Y, (∫ p in W, (φ p - c y) ^ 2) ≤ I)
    (hφ : fracSeminorm s W (fun y ↦ Pi.single 0 (φ y)) ≤ ENNReal.ofReal H)
    (hnear : ∀ p ∈ W, (∫⁻ q in W, ENNReal.ofReal (vecNorm (p - q) ^ 2) *
        ENNReal.ofReal (vecNorm (p - q)) ^ (-((d : ℝ) + 2 * s))) ≤ ENNReal.ofReal N) :
    volume W * fracSeminorm s W (fun p ↦ ∑ y ∈ Y, (φ p - c y) • g y p) ^ 2 ≤
      ENNReal.ofReal (T * (N * (2 * T * L ^ 2 * I) +
        2 * T * K ^ 2 * ((volume W).toReal * H ^ 2))) := by
  have hpt : ∀ p ∈ W, ∀ q ∈ W,
      vecNormSq ((∑ y ∈ Y, (φ p - c y) • g y p) - ∑ y ∈ Y, (φ q - c y) • g y q) ≤
        ∑ y ∈ Y, (2 * T * L ^ 2 * (φ p - c y) ^ 2 * vecNorm (p - q) ^ 2 +
          2 * T * K ^ 2 * (φ p - φ q) ^ 2) := by
    intro p hp q hq
    obtain ⟨a, ha⟩ : ∃ a : ι → ℝ, a = fun y ↦
        |φ p - c y| * (L * vecNorm (p - q)) + |φ p - φ q| * K := ⟨_, rfl⟩
    have h1 : vecNorm ((∑ y ∈ Y, (φ p - c y) • g y p) - ∑ y ∈ Y, (φ q - c y) • g y q) ≤
        ∑ y ∈ Y, a y := by
      have e : (∑ y ∈ Y, (φ p - c y) • g y p) - ∑ y ∈ Y, (φ q - c y) • g y q =
          ∑ y ∈ Y, ((φ p - c y) • (g y p - g y q) + (φ p - φ q) • g y q) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        module
      rw [e]
      refine (AnomalousScaling.TwoLevel.chain_vecNorm_sum_le _ _).trans (Finset.sum_le_sum fun y hy ↦ ?_)
      refine (AnomalousScaling.TwoLevel.chain_vecNorm_add_le _ _).trans ?_
      rw [AnomalousScaling.TwoLevel.chain_vecNorm_smul, AnomalousScaling.TwoLevel.chain_vecNorm_smul, ha]
      exact add_le_add (mul_le_mul_of_nonneg_left (hlip y hy p hp q hq) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hgK y hy q hq) (abs_nonneg _))
    have hsq : ∀ y, a y ^ 2 ≤ 2 * L ^ 2 * (φ p - c y) ^ 2 * vecNorm (p - q) ^ 2 +
        2 * K ^ 2 * (φ p - φ q) ^ 2 := fun y ↦ by
      rw [ha]
      refine add_sq_le.trans_eq ?_
      rw [mul_pow, mul_pow |φ p - φ q|, sq_abs, sq_abs]
      ring
    rw [← vecNorm_sq_eq_vecNormSq]
    refine (pow_le_pow_left₀ (vecNorm_nonneg _) h1 2).trans (sq_sum_le_card_mul_sum_sq.trans ?_)
    refine (mul_le_mul hcard (Finset.sum_le_sum fun y _ ↦ hsq y)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hT0).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  obtain ⟨ker, hker⟩ : ∃ ker : Vec d → Vec d → ℝ≥0∞, ker = fun p q ↦
      ENNReal.ofReal (vecNorm (p - q)) ^ (-((d : ℝ) + 2 * s)) := ⟨_, rfl⟩
  obtain ⟨near, hneardef⟩ : ∃ near : Vec d → Vec d → ℝ≥0∞, near = fun p q ↦
      ENNReal.ofReal (vecNorm (p - q) ^ 2) * ker p q := ⟨_, rfl⟩
  obtain ⟨far, hfardef⟩ : ∃ far : Vec d → Vec d → ℝ≥0∞, far = fun p q ↦
      ENNReal.ofReal ((φ p - φ q) ^ 2) * ker p q := ⟨_, rfl⟩
  have hvn : Continuous fun u : Vec d ↦ vecNorm u := by
    unfold Homogenization.Book.Ch02.vecNorm
    fun_prop
  have hkerm : Measurable fun z : Vec d × Vec d ↦ ker z.1 z.2 := by
    have hm : Measurable fun z : Vec d × Vec d ↦ ENNReal.ofReal (vecNorm (z.1 - z.2)) :=
      (hvn.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal
    rw [hker]
    exact hm.pow_const _
  have hnearm : Measurable fun z : Vec d × Vec d ↦ near z.1 z.2 := by
    have hm : Measurable fun z : Vec d × Vec d ↦ ENNReal.ofReal (vecNorm (z.1 - z.2) ^ 2) :=
      ((hvn.comp (continuous_fst.sub continuous_snd)).pow 2).measurable.ennreal_ofReal
    rw [hneardef]
    exact hm.mul hkerm
  have hfarm : Measurable fun z : Vec d × Vec d ↦ far z.1 z.2 := by
    have hm : Measurable fun z : Vec d × Vec d ↦ ENNReal.ofReal ((φ z.1 - φ z.2) ^ 2) :=
      (((hφm.comp measurable_fst).sub (hφm.comp measurable_snd)).pow_const 2).ennreal_ofReal
    rw [hfardef]
    exact hm.mul hkerm
  obtain ⟨α, hα⟩ : ∃ α : ι → Vec d → ℝ≥0∞, α = fun y p ↦
      ENNReal.ofReal (2 * T * L ^ 2 * (φ p - c y) ^ 2) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ≥0∞, β = ENNReal.ofReal (2 * T * K ^ 2) := ⟨_, rfl⟩
  have hαm : ∀ y, Measurable (α y) := fun y ↦ by
    rw [hα]
    exact (((hφm.sub_const _).pow_const 2).const_mul _).ennreal_ofReal
  have hsplit : ∀ p ∈ W, ∀ q ∈ W,
      ENNReal.ofReal (vecNormSq ((∑ y ∈ Y, (φ p - c y) • g y p) -
          ∑ y ∈ Y, (φ q - c y) • g y q)) * ker p q ≤
        ∑ y ∈ Y, (α y p * near p q + β * far p q) := by
    intro p hp q hq
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (hpt p hp q hq)) le_rfl).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ by positivity, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 2 * T * L ^ 2 * (φ p - c y) ^ 2) (by positivity),
      ENNReal.ofReal_mul (p := 2 * T * K ^ 2) (by positivity), hα, hβ, hneardef, hfardef]
    ring
  have hfarint : (∫⁻ p in W, ∫⁻ q in W, far p q) =
      volume W * fracSeminorm s W (fun y ↦ Pi.single 0 (φ y)) ^ 2 := by
    rw [← foShell_lintegral_eq_fracSeminorm hW0 hWfin]
    refine lintegral_congr fun p ↦ lintegral_congr fun q ↦ ?_
    have e : vecNormSq ((Pi.single 0 (φ p) : Vec d) - Pi.single 0 (φ q)) =
        (φ p - φ q) ^ 2 := by
      rw [← Pi.single_sub, vecNormSq, vecDot, Finset.sum_eq_single 0
        (fun i _ hi ↦ by rw [Pi.single_eq_of_ne hi, mul_zero])
        (fun h ↦ (h (Finset.mem_univ _)).elim), Pi.single_eq_same, sq]
    rw [hfardef, hker, e]
  have hαint : ∀ y ∈ Y, (∫⁻ p in W, α y p) ≤ ENNReal.ofReal (2 * T * L ^ 2 * I) := fun y hy ↦ by
    rw [hα, ← ofReal_integral_eq_lintegral_ofReal ((hint y hy).const_mul _)
      (Filter.Eventually.of_forall fun _ ↦ by positivity), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hI y hy) (by positivity))
  have hin : ∀ p ∈ W, (∫⁻ q in W, ENNReal.ofReal (vecNormSq ((∑ y ∈ Y, (φ p - c y) • g y p) -
        ∑ y ∈ Y, (φ q - c y) • g y q)) * ker p q) ≤
      ∑ y ∈ Y, (ENNReal.ofReal N * α y p + β * ∫⁻ q in W, far p q) := fun p hp ↦ by
    have hn' : Measurable fun q ↦ near p q := hnearm.comp measurable_prodMk_left
    have hf' : Measurable fun q ↦ far p q := hfarm.comp measurable_prodMk_left
    have hnp : (∫⁻ q in W, near p q) ≤ ENNReal.ofReal N := by
      rw [hneardef, hker]
      exact hnear p hp
    refine (setLIntegral_mono' hWm fun q hq ↦ hsplit p hp q hq).trans ?_
    rw [lintegral_finsetSum Y fun y _ ↦ (hn'.const_mul _).fun_add (hf'.const_mul _)]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [lintegral_add_left (hn'.const_mul _), lintegral_const_mul _ hn',
      lintegral_const_mul _ hf', mul_comm (ENNReal.ofReal N)]
    exact add_le_add (mul_le_mul' le_rfl hnp) le_rfl
  have hfL : Measurable fun p ↦ ∫⁻ q in W, far p q := hfarm.lintegral_prod_right'
  rw [← foShell_lintegral_eq_fracSeminorm hW0 hWfin]
  have hdouble := setLIntegral_mono' (μ := volume) hWm hin
  rw [lintegral_finsetSum Y fun y _ ↦ ((hαm y).const_mul _).fun_add (hfL.const_mul _),
    hker] at hdouble
  refine hdouble.trans ?_
  have hterm : ∀ y ∈ Y, (∫⁻ p in W, (ENNReal.ofReal N * α y p + β * ∫⁻ q in W, far p q)) ≤
      ENNReal.ofReal (N * (2 * T * L ^ 2 * I) +
        2 * T * K ^ 2 * ((volume W).toReal * H ^ 2)) := fun y hy ↦ by
    rw [lintegral_add_left ((hαm y).const_mul _), lintegral_const_mul _ (hαm y),
      lintegral_const_mul _ hfL, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul hN0, ENNReal.ofReal_mul (p := 2 * T * K ^ 2) (by positivity), ← hβ]
    refine add_le_add (mul_le_mul' le_rfl (hαint y hy)) (mul_le_mul' le_rfl ?_)
    rw [hfarint, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hWfin,
      ENNReal.ofReal_pow hH0]
    exact mul_le_mul' le_rfl (pow_le_pow_left' hφ 2)
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul, ENNReal.ofReal_mul hT0]
  refine mul_le_mul' ?_ le_rfl
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hcard

/-- The two bounds on a cube `W` of scale `n ≤ k` (`13:86-100`): `‖G‖_{L̲²(W)} ≤ C 𝔰 b` and
`3^{sn} 𝔥_s(G;W) ≤ C 𝔰 b`. -/
theorem foShell_small_cube (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 ≤ s) (hs2 : s ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (xV : Vec d) (mV k : ℤ), k ≤ mV → ∀ φ : Vec d → ℝ, Measurable φ →
      MemLp φ 2 (volume.restrict (cube xV mV)) → ∀ (j : ShellField d) (w : Vec d) (n : ℤ),
      n ≤ k → cube w n ⊆ cube xV mV → ∀ S : ℝ, 0 ≤ S →
      (∀ p ∈ cube w n, Root.shellWeight k j p ≤ S) → ∀ b : ℝ, 0 ≤ b →
      ((∀ q ∈ foCubes xV mV k w n, cubeOscillation (cube q.1 q.2) q.2 φ ≤ b) →
        normalizedL2On (cube w n) (fun p ↦ vecNorm (partitionForcing j k xV mV φ p)) ≤
          C * S * b) ∧
      ((∀ q ∈ foCubes xV mV k w n, foOsc s q.1 q.2 φ ≤ ENNReal.ofReal b) →
        fracSeminorm s (cube w n) (partitionForcing j k xV mV φ) ≤
          ENNReal.ofReal (C * S * b * (3 : ℝ) ^ (-(s * n)))) := by
  obtain ⟨C0, hC0, hg⟩ := AnomalousScaling.TwoLevel.chain_partitionShell_pointwise d
  obtain ⟨C1, hC1, hcell⟩ := foShell_integral_sub_cell_le d
  obtain ⟨C2, hC2, hker⟩ := foShell_lintegral_near d hs2
  set T : ℝ := 3 ^ d with hT
  have hT0 : 0 < T := by positivity
  set R1 : ℝ := T * C0 * Real.sqrt C1 with hR1
  set R2 : ℝ := T * C0 * Real.sqrt (2 * (C2 * C1 + (9 * T) ^ 2)) with hR2
  have hR10 : 0 ≤ R1 := by positivity
  have hR20 : 0 ≤ R2 := by positivity
  refine ⟨R1 + R2 + 1, by positivity,
    fun xV mV k hk φ hφm hφ j w n hnk hwV S hS0 hS b hb0 ↦ ?_⟩
  set V := cube xV mV with hV
  set W := cube w n with hW
  have h3k : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  have h3n : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos three_pos _
  have hnk3 : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ k := zpow_le_zpow_right₀ (by norm_num) hnk
  have hWm : MeasurableSet W := (compare_cube_domain w n).1.isOpen.measurableSet
  have hWfin : volume W ≠ ⊤ := (compare_cube_domain w n).2.2.1
  have hW0 : volume W ≠ 0 := (volume_cube_pos w n).ne'
  have hWvol : (volume W).toReal = ((3 : ℝ) ^ n) ^ d := (compare_cube_domain w n).2.2.2
  set v : ℝ := ((3 : ℝ) ^ n) ^ d with hv
  have hv0 : 0 < v := by positivity
  have : IsFiniteMeasure (volume.restrict W) := isFiniteMeasure_restrict.2 hWfin
  have hWb : Bornology.IsBounded W := (AnomalousScaling.TwoLevel.isBox_cube w n).isBounded
  obtain ⟨Y, hY⟩ := AnomalousScaling.TwoLevel.chain_exists_index k hWb
  have hcard : (Y.card : ℝ) ≤ T := by
    have h : Y.card ≤ 3 ^ d := by
      refine AnomalousScaling.TwoLevel.chain_card_meet (A := W) (k := k) (fun a ↦ w a - (3 : ℝ) ^ n / 2)
        (c := 1) (by norm_num) (fun u hu a ↦ ?_) fun y hy ↦ (hY y).1 hy
      have h := abs_lt.1 (AnomalousScaling.TwoLevel.chain_mem_cube.1 hu a)
      constructor <;> linarith only [h.1, h.2, hnk3]
    rw [hT]
    exact_mod_cast h
  set c : (Fin d → ℤ) → ℝ :=
    fun y ↦ volumeAverage (cube (latticePt k y) (k + 1) ∩ V) φ with hc
  set K : ℝ := C0 * (3 : ℝ) ^ (-k) * S with hK
  set L : ℝ := C0 * (3 : ℝ) ^ (-(2 * k)) * S with hL
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hC0.le (zpow_nonneg zero_le_three _)) hS0
  have hL0 : 0 ≤ L := mul_nonneg (mul_nonneg hC0.le (zpow_nonneg zero_le_three _)) hS0
  have hKk : K * (3 : ℝ) ^ k = C0 * S := by
    rw [hK, zpow_neg]
    field_simp
  have hLk : L * (3 : ℝ) ^ k = K := by
    have e : (3 : ℝ) ^ (-(2 * k)) * (3 : ℝ) ^ k = (3 : ℝ) ^ (-k) := by
      rw [← zpow_add₀ (three_ne_zero' ℝ)]
      congr 1
      ring
    rw [hL, hK, ← e]
    ring
  have hgK : ∀ y, ∀ p ∈ W, vecNorm (partitionShell j k y p) ≤ K := fun y p hp ↦
    (hg j k y p).1.trans (mul_le_mul_of_nonneg_left (hS p hp)
      (mul_nonneg hC0.le (zpow_nonneg zero_le_three _)))
  have hG : ∀ p ∈ W, partitionForcing j k xV mV φ p =
      ∑ y ∈ Y, (φ p - c y) • partitionShell j k y p := fun p hp ↦
    AnomalousScaling.TwoLevel.chain_tsum_eq_sum j (fun y h ↦ (hY y).2 h) hp _
  have hφW : MemLp φ 2 (volume.restrict W) := hφ.mono_measure (Measure.restrict_mono hwV le_rfl)
  have hint : ∀ y, Integrable (fun p ↦ (φ p - c y) ^ 2) (volume.restrict W) := fun y ↦
    (hφW.sub (memLp_const (c y))).integrable_sq
  set X : ℝ := (3 : ℝ) ^ k * b with hX
  have hI : (∀ q ∈ foCubes xV mV k w n, cubeOscillation (cube q.1 q.2) q.2 φ ≤ b) →
      ∀ y ∈ Y, (∫ p in W, (φ p - c y) ^ 2) ≤ C1 * v * X ^ 2 := fun hb y hy ↦
    hcell xV mV k hk φ hφ w n hnk hwV b hb0 hb y ((hY y).1 hy)
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · -- the norm
    have hpt : ∀ p ∈ W, vecNormSq (partitionForcing j k xV mV φ p) ≤
        T * K ^ 2 * ∑ y ∈ Y, (φ p - c y) ^ 2 := by
      intro p hp
      have h1 : vecNorm (partitionForcing j k xV mV φ p) ≤ ∑ y ∈ Y, |φ p - c y| * K := by
        rw [hG p hp]
        refine (AnomalousScaling.TwoLevel.chain_vecNorm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
        rw [AnomalousScaling.TwoLevel.chain_vecNorm_smul]
        exact mul_le_mul_of_nonneg_left (hgK y p hp) (abs_nonneg _)
      rw [← vecNorm_sq_eq_vecNormSq]
      refine (pow_le_pow_left₀ (vecNorm_nonneg _) h1 2).trans
        (sq_sum_le_card_mul_sum_sq.trans ?_)
      have e : ∑ y ∈ Y, (|φ p - c y| * K) ^ 2 = K ^ 2 * ∑ y ∈ Y, (φ p - c y) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [mul_pow, sq_abs, mul_comm]
      rw [e, mul_assoc T]
      exact mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hGL := AnomalousScaling.TwoLevel.chain_memVectorL2_forcing j k hWm hwV hφ
    have h2 : (∫ p in W, vecNormSq (partitionForcing j k xV mV φ p)) ≤
        v * (T * C0 * S * b) ^ 2 * C1 := by
      refine (setIntegral_mono_on (AnomalousScaling.TwoLevel.chain_integrable_vecNormSq hGL)
        ((integrable_finsetSum Y fun y _ ↦ hint y).const_mul (T * K ^ 2)) hWm hpt).trans ?_
      rw [integral_const_mul, integral_finsetSum Y fun y _ ↦ hint y]
      have h3 : ∑ y ∈ Y, ∫ p in W, (φ p - c y) ^ 2 ≤ T * (C1 * v * X ^ 2) := by
        refine (Finset.sum_le_card_nsmul _ _ _ (hI hb)).trans ?_
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
      have e : K * X = C0 * S * b := by rw [hX, ← mul_assoc, hKk]
      have e2 : K ^ 2 * X ^ 2 = (C0 * S * b) ^ 2 := by rw [← mul_pow, e]
      linear_combination (T ^ 2 * C1 * v) * e2
    have h4 : normalizedL2On W (fun p ↦ vecNorm (partitionForcing j k xV mV φ p)) ≤
        R1 * S * b := by
      simp only [normalizedL2On, vecNorm_sq_eq_vecNormSq]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [volumeAverage, hWvol, inv_mul_le_iff₀ hv0]
      refine h2.trans_eq ?_
      have e : (R1 * S * b) ^ 2 = (T * C0 * S * b) ^ 2 * C1 := by
        rw [hR1, show T * C0 * Real.sqrt C1 * S * b = (T * C0 * S * b) * Real.sqrt C1 by ring,
          mul_pow, Real.sq_sqrt hC1.le]
      rw [e, mul_assoc]
    refine h4.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hS0) hb0)
    linarith only [hR20]
  · -- the fractional seminorm
    have hbM : ∀ q ∈ foCubes xV mV k w n, cubeOscillation (cube q.1 q.2) q.2 φ ≤ b :=
      fun q hq ↦ (ENNReal.ofReal_le_ofReal_iff hb0).1 (le_self_add.trans (hb q hq))
    have hH0 : 0 ≤ 9 * T * b * (3 : ℝ) ^ ((1 - s) * n) := by positivity
    set H : ℝ := 9 * T * b * (3 : ℝ) ^ ((1 - s) * n) with hH
    have hφfrac : fracSeminorm s W (fun y ↦ Pi.single 0 (φ y)) ≤ ENNReal.ofReal H := by
      rw [hH, hT]
      exact foShell_frac_le hs hs2 hk φ hnk hwV hb0 hb
    -- the double integral
    have hfrac : fracSeminorm s W (partitionForcing j k xV mV φ) =
        fracSeminorm s W fun p ↦ ∑ y ∈ Y, (φ p - c y) • partitionShell j k y p :=
      foShell_fracSeminorm_congr s ((ae_restrict_mem hWm).mono hG)
    have hconv : Convex ℝ W := (compare_cube_domain w n).1.2.2
    have hlip : ∀ y, ∀ p ∈ W, ∀ q ∈ W,
        vecNorm (partitionShell j k y p - partitionShell j k y q) ≤ L * vecNorm (p - q) :=
      fun y p hp q hq ↦ foShell_lipschitz hconv (AnomalousScaling.TwoLevel.chain_contDiff_partitionShell j k y)
        (fun z hz u hu ↦ ((hg j k y z).2 u hu).trans (mul_le_mul_of_nonneg_left (hS z hz)
          (mul_nonneg hC0.le (zpow_nonneg zero_le_three _)))) hp hq
    set N : ℝ := C2 * (3 : ℝ) ^ ((2 - 2 * s) * n) with hN
    have hN0 : 0 ≤ N := by positivity
    set Z : ℝ := N * (2 * T * L ^ 2 * (C1 * v * X ^ 2)) + 2 * T * K ^ 2 * (v * H ^ 2) with hZ
    have hsum : volume W *
        fracSeminorm s W (fun p ↦ ∑ y ∈ Y, (φ p - c y) • partitionShell j k y p) ^ 2 ≤
        ENNReal.ofReal (T * Z) := by
      have h := foShell_frac_sum (s := s) (W := W) hWm hW0 hWfin Y hφm c (partitionShell j k)
        (T := T) (K := K) (L := L) (N := N) (I := C1 * v * X ^ 2) (H := H) hT0.le hN0
        (by positivity) hH0 hcard (fun y _ ↦ hgK y) (fun y _ ↦ hlip y) (fun y _ ↦ hint y)
        (hI hbM) hφfrac (hker w n W hWm subset_rfl)
      rwa [hWvol] at h
    -- the exponents
    set τ : ℝ := (3 : ℝ) ^ (-(s * n)) with hτ
    have hτ0 : 0 < τ := Real.rpow_pos_of_pos three_pos _
    set ρ : ℝ := (3 : ℝ) ^ n * ((3 : ℝ) ^ k)⁻¹ with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have hρ1 : ρ ≤ 1 := by
      rw [hρ, ← div_eq_mul_inv, div_le_one h3k]
      exact hnk3
    have hρsq : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0 hρ1
    have hNτ : (3 : ℝ) ^ ((2 - 2 * s) * n) = ((3 : ℝ) ^ n) ^ 2 * τ ^ 2 := by
      rw [hτ, ← Real.rpow_intCast 3 n, ← Real.rpow_mul_natCast zero_le_three,
        ← Real.rpow_mul_natCast zero_le_three, ← Real.rpow_add three_pos]
      congr 1
      push_cast
      ring
    have hHτ : (3 : ℝ) ^ ((1 - s) * n) = (3 : ℝ) ^ n * τ := by
      rw [hτ, ← Real.rpow_intCast 3 n, ← Real.rpow_add three_pos]
      congr 1
      ring
    have hTZ : T * Z ≤ v * (R2 * S * b * τ) ^ 2 := by
      have e1 : K = C0 * S * ((3 : ℝ) ^ k)⁻¹ := by
        rw [← hKk, mul_inv_cancel_right₀ h3k.ne']
      have e2 : L * X = K * b := by rw [hX, ← mul_assoc, hLk]
      have e3 : N * (2 * T * L ^ 2 * (C1 * v * X ^ 2)) =
          2 * T * v * C1 * C2 * (C0 * S * b * τ) ^ 2 * ρ ^ 2 := by
        have e4 : L ^ 2 * X ^ 2 = (K * b) ^ 2 := by rw [← mul_pow, e2]
        have e5 : N * (2 * T * L ^ 2 * (C1 * v * X ^ 2)) =
            N * (2 * T * C1 * v) * (K * b) ^ 2 := by
          rw [← e4]
          ring
        rw [e5, hN, hNτ, e1, hρ]
        ring
      have e6 : 2 * T * K ^ 2 * (v * H ^ 2) =
          2 * T * v * (9 * T) ^ 2 * (C0 * S * b * τ) ^ 2 * ρ ^ 2 := by
        rw [hH, hHτ, e1, hρ]
        ring
      have hR : (R2 * S * b * τ) ^ 2 =
          T ^ 2 * (2 * (C2 * C1 + (9 * T) ^ 2)) * (C0 * S * b * τ) ^ 2 := by
        rw [hR2, show T * C0 * Real.sqrt (2 * (C2 * C1 + (9 * T) ^ 2)) * S * b * τ =
          T * (C0 * S * b * τ) * Real.sqrt (2 * (C2 * C1 + (9 * T) ^ 2)) by ring, mul_pow,
          Real.sq_sqrt (by positivity)]
        ring
      rw [hR, hZ, e3, e6]
      refine le_trans (le_of_eq (b := T ^ 2 * v * (2 * (C2 * C1 + (9 * T) ^ 2)) *
        (C0 * S * b * τ) ^ 2 * ρ ^ 2) (by ring)) ?_
      refine (mul_le_of_le_one_right (by positivity) hρsq).trans_eq ?_
      ring
    have hfinal : fracSeminorm s W (fun p ↦ ∑ y ∈ Y, (φ p - c y) • partitionShell j k y p) ≤
        ENNReal.ofReal (R2 * S * b * τ) := by
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
      have h := hsum.trans (ENNReal.ofReal_le_ofReal hTZ)
      rw [ENNReal.ofReal_mul hv0.le, ← hWvol, ENNReal.ofReal_toReal hWfin] at h
      rw [← ENNReal.ofReal_pow (by positivity)]
      exact (ENNReal.mul_le_mul_iff_right hW0 hWfin).1 h
    rw [hfrac]
    refine hfinal.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hS0) hb0) hτ0.le))
    linarith only [hR10]

end AnomalousScaling.FirstOrder
