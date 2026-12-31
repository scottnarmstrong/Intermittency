module

public import Homogenization.Sobolev.WeakDerivatives
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# The sine basis of `L²` of a cube

For the cube `∏ᵢ (aᵢ, aᵢ + L)` and `k : Fin d → ℕ` the products
`∏ᵢ sin (ωᵢ (xᵢ - aᵢ) + pᵢ π / 2)`, `ωᵢ = (kᵢ + 1) π / L`, are, after normalization, orthonormal
in `L²` for each fixed phase `p : Fin d → ℕ`, and form a Hilbert basis for `p = 0`. Raising the
phase by one in the direction `j` differentiates in `xⱼ` (up to the factor `ωⱼ`).

This is the input of the sine expansion in AZ §10, "The fresh potential".
-/

public section

open MeasureTheory Homogenization Real Set
open scoped InnerProductSpace

namespace AnomalousScaling.SineH2

variable {d : ℕ} (a : Vec d) (L : ℝ)

/-- The open cube `∏ᵢ (aᵢ, aᵢ + L)`. -/
@[expose] def sineBox : Set (Vec d) := univ.pi fun i => Ioo (a i) (a i + L)

/-- The frequency `ωᵢ = (kᵢ + 1) π / L`. -/
@[expose] noncomputable def sineFreq (k : Fin d → ℕ) (i : Fin d) : ℝ := (k i + 1) * π / L

/-- The product of sines with frequencies `k` and phases `p`. -/
@[expose] noncomputable def sineMode (p k : Fin d → ℕ) (x : Vec d) : ℝ :=
  ∏ i, sin (sineFreq L k i * (x i - a i) + p i * (π / 2))

theorem isOpen_sineBox : IsOpen (sineBox a L) :=
  isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

instance : IsFiniteMeasure (volume.restrict (sineBox a L)) :=
  isFiniteMeasure_restrict.2
    (Bornology.IsBounded.pi fun _ => Metric.isBounded_Ioo _ _).measure_lt_top.ne

theorem contDiff_sineMode (p k : Fin d → ℕ) : ContDiff ℝ (⊤ : ℕ∞) (sineMode a L p k) :=
  contDiff_prod fun i _ =>
    ((contDiff_const.mul ((contDiff_apply ℝ ℝ i).sub contDiff_const)).add contDiff_const).sin

theorem abs_sineMode_le_one (p k : Fin d → ℕ) (x : Vec d) : |sineMode a L p k x| ≤ 1 := by
  rw [sineMode, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_sin_le_one _

theorem memLp_sineMode (p k : Fin d → ℕ) :
    MemLp (sineMode a L p k) 2 (volume.restrict (sineBox a L)) :=
  MemLp.of_bound (contDiff_sineMode a L p k).continuous.aestronglyMeasurable 1
    (ae_of_all _ fun x => abs_sineMode_le_one a L p k x)

/-- Differentiating in `xⱼ` raises the phase in the direction `j`. -/
theorem fderiv_sineMode (p k : Fin d → ℕ) (j : Fin d) (x : Vec d) :
    fderiv ℝ (sineMode a L p k) x (basisVec j) =
      sineFreq L k j * sineMode a L (p + Pi.single j 1) k x := by
  have h : ∀ i, HasFDerivAt
      (fun y : Vec d => sin (sineFreq L k i * (y i - a i) + p i * (π / 2)))
      (cos (sineFreq L k i * (x i - a i) + p i * (π / 2)) •
        sineFreq L k i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i) x :=
    fun i => ((((hasFDerivAt_apply i x).sub_const (a i)).const_mul _).add_const _).sin
  have hP : HasFDerivAt (sineMode a L p k) _ x :=
    HasFDerivAt.finsetProd (u := Finset.univ) fun i _ => h i
  rw [hP.fderiv, sineMode, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    _root_.sum_apply, Finset.sum_eq_single j]
  · have herase : ∏ i ∈ Finset.univ.erase j,
          sin (sineFreq L k i * (x i - a i) + ((p + Pi.single j 1 : Fin d → ℕ) i) * (π / 2)) =
        ∏ i ∈ Finset.univ.erase j, sin (sineFreq L k i * (x i - a i) + p i * (π / 2)) :=
      Finset.prod_congr rfl fun i hi => by
        simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
    have hj : sin (sineFreq L k j * (x j - a j) + ((p + Pi.single j 1 : Fin d → ℕ) j) * (π / 2)) =
        cos (sineFreq L k j * (x j - a j) + p j * (π / 2)) := by
      rw [← sin_add_pi_div_two]
      congr 1
      simp
      ring
    rw [herase, hj]
    simp [basisVec_apply]
    ring
  · intro i _ hi
    simp [basisVec_apply, hi]
  · simp

private theorem integral_cos_affine {c : ℝ} (hc : c ≠ 0) (θ : ℝ) :
    ∫ t in (0 : ℝ)..L, cos (c * t + θ) = (sin (c * L + θ) - sin θ) / c := by
  rw [intervalIntegral.integral_comp_mul_add (fun t => cos t) hc, integral_cos, mul_zero,
    zero_add, smul_eq_mul, inv_mul_eq_div]

private theorem integral_sin_mul_sin_phase (hL : 0 < L) (p m n : ℕ) :
    ∫ t in Ioo (0 : ℝ) L,
        sin ((m + 1) * π / L * t + p * (π / 2)) * sin ((n + 1) * π / L * t + p * (π / 2)) =
      if m = n then L / 2 else 0 := by
  set c₁ : ℝ := ((m : ℤ) - n : ℤ) * π / L with hc₁
  set c₂ : ℝ := (m + n + 2 : ℕ) * π / L with hc₂
  have hprod : ∀ t : ℝ,
      sin ((m + 1) * π / L * t + p * (π / 2)) * sin ((n + 1) * π / L * t + p * (π / 2)) =
        cos (c₁ * t + 0) / 2 - cos (c₂ * t + p * π) / 2 := by
    intro t
    have h₁ : c₁ * t + 0 = ((m + 1) * π / L * t + p * (π / 2)) -
        ((n + 1) * π / L * t + p * (π / 2)) := by rw [hc₁]; push_cast; ring
    have h₂ : c₂ * t + p * π = ((m + 1) * π / L * t + p * (π / 2)) +
        ((n + 1) * π / L * t + p * (π / 2)) := by rw [hc₂]; push_cast; ring
    have h : ∀ u v : ℝ, sin u * sin v = cos (u - v) / 2 - cos (u + v) / 2 := by
      intro u v
      rw [cos_sub, cos_add]
      ring
    rw [h₁, h₂]
    exact h _ _
  have hc₂0 : c₂ ≠ 0 := by rw [hc₂]; positivity
  have hI₂ : ∫ t in (0 : ℝ)..L, cos (c₂ * t + p * π) = 0 := by
    have h : c₂ * L + p * π = (p : ℝ) * π + (m + n + 2 : ℕ) * π := by
      rw [hc₂, div_mul_cancel₀ _ hL.ne']; ring
    rw [integral_cos_affine L hc₂0, h, sin_add_nat_mul_pi, sin_nat_mul_pi, mul_zero, sub_zero,
      zero_div]
  have hI₁ : ∫ t in (0 : ℝ)..L, cos (c₁ * t + 0) = if m = n then L else 0 := by
    split_ifs with h
    · simp [hc₁, h]
    · have h0 : c₁ ≠ 0 := by
        rw [hc₁]
        have : ((m : ℤ) - n) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
        exact div_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 this) pi_ne_zero) hL.ne'
      have hL' : c₁ * L = ((m : ℤ) - n : ℤ) * π := by rw [hc₁, div_mul_cancel₀ _ hL.ne']
      rw [integral_cos_affine L h0, add_zero, hL', sin_int_mul_pi, sin_zero, sub_zero, zero_div]
  have hint : ∀ c θ : ℝ, IntervalIntegrable (fun t => cos (c * t + θ) / 2) volume 0 L :=
    fun c θ => (by fun_prop : Continuous fun t => cos (c * t + θ) / 2).intervalIntegrable _ _
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
  simp only [hprod]
  rw [intervalIntegral.integral_sub (hint _ _) (hint _ _), intervalIntegral.integral_div,
    intervalIntegral.integral_div, hI₁, hI₂]
  split_ifs <;> ring

/-- Orthogonality of the products of sines with a common phase. -/
theorem integral_sineMode_mul_sineMode (hL : 0 < L) (p k k' : Fin d → ℕ) :
    ∫ x in sineBox a L, sineMode a L p k x * sineMode a L p k' x =
      if k = k' then (L / 2) ^ d else 0 := by
  have h1 : ∀ i, ∫ t in Ioo (a i) (a i + L),
        sin (sineFreq L k i * (t - a i) + p i * (π / 2)) *
          sin (sineFreq L k' i * (t - a i) + p i * (π / 2)) =
      if k i = k' i then L / 2 else 0 := by
    intro i
    have hshift := (measurePreserving_sub_right volume (a i)).setIntegral_preimage_emb
      (measurableEmbedding_subRight (a i))
      (fun t => sin (sineFreq L k i * t + p i * (π / 2)) *
        sin (sineFreq L k' i * t + p i * (π / 2))) (Ioo 0 L)
    rw [preimage_sub_const_Ioo, zero_add, add_comm L] at hshift
    rw [hshift]
    exact integral_sin_mul_sin_phase L hL (p i) (k i) (k' i)
  have hbox : volume.restrict (sineBox a L) =
      Measure.pi fun i => volume.restrict (Ioo (a i) (a i + L)) := by
    rw [volume_pi]
    exact Measure.restrict_pi_pi _ _
  simp only [sineMode, ← Finset.prod_mul_distrib]
  rw [hbox, integral_fintype_prod_eq_prod (𝕜 := ℝ)
    (fun i t => sin (sineFreq L k i * (t - a i) + p i * (π / 2)) *
      sin (sineFreq L k' i * (t - a i) + p i * (π / 2)))]
  simp only [h1]
  split_ifs with h
  · simp [h, div_pow]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The inner product of two `L²` classes of real functions. -/
theorem inner_toLp_eq_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, real_inner_eq_re_inner]
  simp [mul_comm]

/-- The normalized product of sines, as an element of `L²` of the cube. -/
noncomputable def sineLp (p k : Fin d → ℕ) : Lp ℝ 2 (volume.restrict (sineBox a L)) :=
  (√((L / 2) ^ d))⁻¹ • (memLp_sineMode a L p k).toLp _

theorem inner_sineLp_toLp (p k : Fin d → ℕ) {g : Vec d → ℝ}
    (hg : MemLp g 2 (volume.restrict (sineBox a L))) :
    ⟪sineLp a L p k, hg.toLp g⟫_ℝ =
      (√((L / 2) ^ d))⁻¹ * ∫ x in sineBox a L, sineMode a L p k x * g x := by
  rw [sineLp, real_inner_smul_left, inner_toLp_eq_integral_mul]

theorem orthonormal_sineLp (hL : 0 < L) (p : Fin d → ℕ) : Orthonormal ℝ (sineLp a L p) := by
  rw [orthonormal_iff_ite]
  intro k k'
  have hpos : 0 < (L / 2) ^ d := pow_pos (half_pos hL) d
  conv_lhs => arg 3; rw [sineLp]
  rw [real_inner_smul_right, inner_sineLp_toLp, integral_sineMode_mul_sineMode a L hL]
  split_ifs
  · rw [← mul_assoc, ← mul_inv, mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · simp

/-- `cos (π (xᵢ - aᵢ) / L)` times a product of sines is the mean of the two neighbouring ones. -/
private theorem cos_mul_sineMode (i : Fin d) (k : Fin d → ℕ) (x : Vec d) :
    cos (π / L * (x i - a i)) * sineMode a L 0 k x =
      (sineMode a L 0 (Function.update k i (k i + 1)) x +
        if k i = 0 then 0 else sineMode a L 0 (Function.update k i (k i - 1)) x) / 2 := by
  have hsplit : ∀ n : ℕ, sineMode a L 0 (Function.update k i n) x =
      sin ((n + 1) * π / L * (x i - a i)) *
        ∏ j ∈ Finset.univ.erase i, sin (sineFreq L k j * (x j - a j)) := by
    intro n
    rw [sineMode, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [sineFreq]
    · refine Finset.prod_congr rfl fun j hj => ?_
      simp [sineFreq, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h0 := hsplit (k i)
  rw [Function.update_eq_self] at h0
  have hpm : ∀ u v : ℝ, cos v * sin u = (sin (u + v) + sin (u - v)) / 2 := by
    intro u v
    rw [sin_add, sin_sub]
    ring
  have hup : (((k i + 1 : ℕ) : ℝ) + 1) * π / L * (x i - a i) =
      ((k i : ℝ) + 1) * π / L * (x i - a i) + π / L * (x i - a i) := by push_cast; ring
  rw [h0, hsplit, ← mul_assoc, hpm, hup]
  split_ifs with h
  · have : ((k i : ℝ) + 1) * π / L * (x i - a i) - π / L * (x i - a i) = 0 := by simp [h]
    rw [this, sin_zero]
    ring
  · have : ((k i : ℝ) + 1) * π / L * (x i - a i) - π / L * (x i - a i) =
        (((k i - 1 : ℕ) : ℝ) + 1) * π / L * (x i - a i) := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h)]; push_cast; ring
    rw [this, hsplit]
    ring

/-- A function of `L²` of the cube orthogonal to all products of sines vanishes. -/
private theorem ae_eq_zero_of_integral_sineMode (hL : 0 < L) {g : Vec d → ℝ}
    (hg : MemLp g 2 (volume.restrict (sineBox a L)))
    (h : ∀ k, ∫ x in sineBox a L, g x * sineMode a L 0 k x = 0) :
    ∀ᵐ x ∂volume, x ∈ sineBox a L → g x = 0 := by
  set μ := volume.restrict (sineBox a L) with hμ
  have hint : ∀ F : Vec d → ℝ, Continuous F → ∀ k,
      Integrable (fun x => g x * (F x * sineMode a L 0 k x)) μ := by
    intro F hF k
    have hcpt : IsCompact (univ.pi fun i => Icc (a i) (a i + L)) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn
      (hF.mul (contDiff_sineMode a L 0 k).continuous).continuousOn
    refine (hg.integrable one_le_two).mul_bdd (c := C)
      (hF.mul (contDiff_sineMode a L 0 k).continuous).aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem (isOpen_sineBox a L).measurableSet fun x hx => hC x ?_
    exact pi_mono (fun _ _ => Ioo_subset_Icc_self) hx
  -- the functions `F` with `g F` orthogonal to all modes are stable under the cosines
  let c : Fin d → C(Vec d, ℝ) := fun i => ⟨fun x => cos (π / L * (x i - a i)), by fun_prop⟩
  let M : C(Vec d, ℝ) → Prop := fun F => ∀ k, ∫ x, g x * (F x * sineMode a L 0 k x) ∂μ = 0
  have hM : ∀ F ∈ Algebra.adjoin ℝ (range c), ∀ G, M G → M (F * G) := by
    intro F hF
    induction hF using Algebra.adjoin_induction with
    | mem F hF =>
      obtain ⟨i, rfl⟩ := hF
      intro G hG k
      set k₁ := Function.update k i (k i + 1)
      set k₂ := Function.update k i (k i - 1)
      have hpt : ∀ x, g x * ((c i * G) x * sineMode a L 0 k x) =
          g x * (G x * sineMode a L 0 k₁ x) / 2 +
            (if k i = 0 then 0 else g x * (G x * sineMode a L 0 k₂ x)) / 2 := by
        intro x
        have := cos_mul_sineMode a L i k x
        calc g x * ((c i * G) x * sineMode a L 0 k x)
            = g x * G x * (cos (π / L * (x i - a i)) * sineMode a L 0 k x) := by
              simp only [ContinuousMap.mul_apply, c, ContinuousMap.coe_mk]; ring
          _ = _ := by rw [this]; split_ifs <;> ring
      have h2 : Integrable
          (fun x => if k i = 0 then (0 : ℝ) else g x * (G x * sineMode a L 0 k₂ x)) μ := by
        split_ifs
        · exact integrable_zero _ _ _
        · exact hint G G.continuous _
      simp only [hpt]
      rw [integral_add ((hint G G.continuous _).div_const _) (h2.div_const _), integral_div,
        integral_div, hG k₁]
      split_ifs <;> simp [hG k₂]
    | algebraMap r =>
      intro G hG k
      have hpt : ∀ x, g x * ((algebraMap ℝ C(Vec d, ℝ) r * G) x * sineMode a L 0 k x) =
          r * (g x * (G x * sineMode a L 0 k x)) := by
        intro x
        simp [Algebra.algebraMap_eq_smul_one]
        ring
      simp only [hpt]
      rw [integral_const_mul, hG k, mul_zero]
    | add F₁ F₂ _ _ h₁ h₂ =>
      intro G hG k
      have hpt : ∀ x, g x * (((F₁ + F₂) * G) x * sineMode a L 0 k x) =
          g x * ((F₁ * G) x * sineMode a L 0 k x) +
            g x * ((F₂ * G) x * sineMode a L 0 k x) := by
        intro x
        simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply]
        ring
      simp only [hpt]
      rw [integral_add (hint _ (F₁ * G).continuous _) (hint _ (F₂ * G).continuous _),
        h₁ G hG k, h₂ G hG k, add_zero]
    | mul F₁ F₂ _ _ h₁ h₂ =>
      intro G hG
      rw [mul_assoc]
      exact h₁ _ (h₂ G hG)
  have hone : M 1 := fun k => by simpa using h k
  set S : Vec d → ℝ := sineMode a L 0 0
  have hS : Continuous S := (contDiff_sineMode a L 0 0).continuous
  have hpos : ∀ x ∈ sineBox a L, 0 < S x := by
    refine fun x hx => Finset.prod_pos fun i _ => ?_
    have hxi := hx i (mem_univ i)
    have h1 : 0 < x i - a i := sub_pos.2 hxi.1
    simp only [sineFreq, Pi.zero_apply, Nat.cast_zero, zero_add, one_mul, zero_mul, add_zero]
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
    exact mul_lt_mul_of_pos_left (by linarith [hxi.2]) pi_pos
  -- Stone--Weierstrass on the closed cube
  set K : Set (Vec d) := univ.pi fun i => Icc (a i) (a i + L)
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => isCompact_Icc)
  set A : Subalgebra ℝ C(K, ℝ) := (Algebra.adjoin ℝ (range c)).map
    (ContinuousMap.compRightAlgHom ℝ ℝ ⟨Subtype.val, continuous_subtype_val⟩)
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (Subtype.coe_injective.ne hxy)
    refine ⟨_, ⟨_, ⟨c i, Algebra.subset_adjoin (mem_range_self i), rfl⟩, rfl⟩, fun heq => hi ?_⟩
    have hmem : ∀ z : K, π / L * ((z : Vec d) i - a i) ∈ Icc 0 π := by
      intro z
      have hz := z.2 i (mem_univ i)
      have h0 : 0 ≤ (z : Vec d) i - a i := sub_nonneg.2 hz.1
      refine ⟨by positivity, ?_⟩
      rw [div_mul_eq_mul_div, div_le_iff₀ hL]
      exact mul_le_mul_of_nonneg_left (by linarith [hz.2]) pi_pos.le
    have := mul_left_cancel₀ (div_ne_zero pi_ne_zero hL.ne')
      (injOn_cos (hmem x) (hmem y) heq)
    linarith
  have hzero : ∀ ψ : Vec d → ℝ, Continuous ψ → ∫ x, ψ x * (g x * S x) ∂μ = 0 := by
    intro ψ hψ
    set I := ∫ x, ψ x * (g x * S x) ∂μ
    have hgabs : Integrable (fun x => |g x|) μ := (hg.integrable one_le_two).abs
    have hbound : ∀ ε > 0, |I| ≤ ε * ∫ x, |g x| ∂μ := by
      intro ε hε
      obtain ⟨⟨_, F, hF, rfl⟩, hnear⟩ :=
        ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints A hsep
          (K.domRestrict ψ) (hψ.comp continuous_subtype_val) ε hε
      have hFzero : ∫ x, g x * (F x * S x) ∂μ = 0 := by
        have := hM F hF 1 hone 0
        rwa [mul_one] at this
      have hI : I = ∫ x, (ψ x * (g x * S x) - g x * (F x * S x)) ∂μ := by
        have hi : Integrable (fun x => ψ x * (g x * S x)) μ :=
          (hint ψ hψ 0).congr (ae_of_all _ fun x => by simp only [S]; ring)
        rw [integral_sub hi (hint F F.continuous 0), hFzero, sub_zero]
      rw [hI, ← integral_const_mul, ← norm_eq_abs]
      refine norm_integral_le_of_norm_le (hgabs.const_mul ε) ?_
      refine ae_restrict_of_forall_mem (isOpen_sineBox a L).measurableSet fun x hx => ?_
      have hxK : x ∈ K := pi_mono (fun _ _ => Ioo_subset_Icc_self) hx
      have h1 : |F x - ψ x| < ε := by simpa using hnear ⟨x, hxK⟩
      have h2 : ψ x * (g x * S x) - g x * (F x * S x) = (ψ x - F x) * g x * S x := by ring
      rw [h2, norm_mul, norm_mul, norm_eq_abs, norm_eq_abs, norm_eq_abs, abs_sub_comm]
      calc |F x - ψ x| * |g x| * |S x| ≤ ε * |g x| * 1 := by
            gcongr
            exact abs_sineMode_le_one a L 0 0 x
        _ = ε * |g x| := mul_one _
    have hlim : Filter.Tendsto (fun ε : ℝ => ε * ∫ x, |g x| ∂μ) (nhdsWithin 0 (Ioi 0))
        (nhds 0) := by
      have : Filter.Tendsto (fun ε : ℝ => ε * ∫ x, |g x| ∂μ) (nhds 0)
          (nhds (0 * ∫ x, |g x| ∂μ)) := Filter.tendsto_id.mul_const _
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact abs_nonpos_iff.1 (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hbound))
  have hloc : LocallyIntegrableOn (fun x => g x * S x) (sineBox a L) volume := by
    refine IntegrableOn.locallyIntegrableOn ?_
    exact (hint 1 continuous_const 0).congr (ae_of_all _ fun x => by simp [S])
  have hae := (isOpen_sineBox a L).ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    fun ψ hψ _ hsub => by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := sineBox a L) fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport fun hc => hx (hsub hc), zero_smul]]
      exact hzero ψ hψ.continuous
  filter_upwards [hae] with x hx hmem
  exact (mul_eq_zero.1 (hx hmem)).resolve_right (hpos x hmem).ne'

/-- The normalized products of sines form a Hilbert basis of `L²` of the cube. -/
noncomputable def sineHilbertBasis (hL : 0 < L) :
    HilbertBasis (Fin d → ℕ) ℝ (Lp ℝ 2 (volume.restrict (sineBox a L))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_sineLp a L hL 0) <| by
    rw [Submodule.eq_bot_iff]
    intro G hG
    have hg := Lp.memLp G
    have h : ∀ k, ∫ x in sineBox a L, G x * sineMode a L 0 k x = 0 := by
      intro k
      have h1 : ⟪sineLp a L 0 k, G⟫_ℝ = 0 :=
        hG _ (Submodule.subset_span (mem_range_self k))
      rw [← Lp.toLp_coeFn G hg, inner_sineLp_toLp] at h1
      have h2 := (mul_eq_zero.1 h1).resolve_left
        (inv_ne_zero (sqrt_ne_zero'.2 (pow_pos (half_pos hL) d)))
      simpa only [mul_comm] using h2
    rw [Lp.eq_zero_iff_ae_eq_zero]
    exact (ae_restrict_iff' (isOpen_sineBox a L).measurableSet).2
      (ae_eq_zero_of_integral_sineMode a L hL hg h)

@[simp] theorem coe_sineHilbertBasis (hL : 0 < L) :
    ⇑(sineHilbertBasis a L hL) = sineLp a L 0 :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end AnomalousScaling.SineH2
