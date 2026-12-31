module

public import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Homogeneous
public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Sites
import AnomalousScaling.Prelim.CountGeo.Paths
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Boxes
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Covariance

/-! # The pairing of the mean field with the homogeneous kernel

Step D3 of `sections/13-bshells.tex` (lines 216–218). On the cells `C_z` the mean field is replaced
by its cell averages `β σ₀² D₀^{-d} 𝐀(ẑ)`, and these by `β σ₀² D₀^{-d} 𝐀(ŵ)`; the integral of the
homogeneous kernel over the union of the cells is its integral over an annulus of logarithmic width
`L - r₀`, up to a constant. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Set
open AnomalousScaling QuenchedIntermittency.ShellTilt
open SpontaneousStochasticity.Newton IntermittentField IntermittentField.Dimension
open scoped ContDiff

namespace QuenchedIntermittency.ShellQuadrupole

variable {d : ℕ}

theorem spacing_pos (d : ℕ) : (0 : ℝ) < spacing d := by
  linarith [spacing_ge d, Real.sqrt_nonneg (d : ℝ)]

theorem vecNorm_le_sqrt_mul_norm (w : Vec d) : vecNorm w ≤ √d * ‖w‖ := by
  have h : vecNorm w ^ 2 ≤ (√d * ‖w‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), vecNorm_sq_eq_vecNormSq]
    calc ∑ i, w i * w i ≤ ∑ _i : Fin d, ‖w‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have := norm_le_pi_norm w i
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2
      _ = d * ‖w‖ ^ 2 := by simp
  exact (pow_le_pow_iff_left₀ (vecNorm_nonneg w) (by positivity) two_ne_zero).1 h

theorem volumeReal_siteCell (z : Fin d → ℤ) : volume.real (siteCell z) = (spacing d : ℝ) ^ d := by
  have e : siteCell z = Set.pi univ fun i ↦
      Ico (site z i - (spacing d : ℝ) / 2) (site z i + (spacing d : ℝ) / 2) := by
    ext x
    simp [siteCell]
  rw [e, Measure.real, Real.volume_pi_Ico_toReal fun i ↦ by linarith [spacing_pos d]]
  simp

/-- Every point lies in a cell. -/
theorem exists_mem_siteCell (w : Vec d) : ∃ z : Fin d → ℤ, w ∈ siteCell z := by
  have hD := spacing_pos d
  refine ⟨fun i ↦ ⌊w i / spacing d + 1 / 2⌋, fun i ↦ ?_⟩
  have h1 := Int.floor_le (w i / spacing d + 1 / 2)
  have h2 := Int.lt_floor_add_one (w i / spacing d + 1 / 2)
  have e : w i = spacing d * (w i / spacing d) := by field_simp
  simp only [site]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h1 hD.le]
  · nlinarith [mul_lt_mul_of_pos_left h2 hD]

/-- One cell: the pairing of `φ` with a kernel against the pairing of the model. -/
private theorem cell_bound {z : Fin d → ℤ} {φ g K : Vec d → ℝ} (hφ : Continuous φ)
    {B m δ C a : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hφB : ∀ w, |φ w| ≤ B) (hm : |m| ≤ B)
    (ha : ∀ w ∈ siteCell z, 0 < vecNorm w ∧ 2 * vecNorm (w - site z) ≤ vecNorm w ∧
      vecNorm (w - site z) ≤ a)
    (hK : ∀ w ∈ siteCell z, |K w| ≤ C * (vecNorm w ^ d)⁻¹ ∧
      |K w - K (site z)| ≤ C * a * (vecNorm w ^ (d + 1))⁻¹)
    (hg : ∀ w ∈ siteCell z, |g w * K w - g (site z) * K (site z)| ≤
      C * a * (vecNorm w ^ (d + 1))⁻¹)
    (hKi : IntegrableOn K (siteCell z)) (hgi : IntegrableOn (fun w ↦ g w * K w) (siteCell z))
    (h1i : IntegrableOn (fun w : Vec d ↦ (vecNorm w ^ d)⁻¹) (siteCell z))
    (h2i : IntegrableOn (fun w : Vec d ↦ (vecNorm w ^ (d + 1))⁻¹) (siteCell z))
    (hφz : |(∫ w in siteCell z, φ w) - m * g (site z)| ≤ δ) :
    |(∫ w in siteCell z, φ w * K w) - m / (spacing d : ℝ) ^ d * ∫ w in siteCell z, g w * K w| ≤
      2 * B * (C * a) * (∫ w in siteCell z, (vecNorm w ^ (d + 1))⁻¹) +
        δ * (C * (1 + a) * ((∫ w in siteCell z, (vecNorm w ^ d)⁻¹) +
          ∫ w in siteCell z, (vecNorm w ^ (d + 1))⁻¹)) := by
  have hD : (1 : ℝ) ≤ (spacing d : ℝ) ^ d :=
    one_le_pow₀ (by linarith [spacing_ge d, Real.sqrt_nonneg (d : ℝ)])
  have hD0 : (0 : ℝ) < (spacing d : ℝ) ^ d := by linarith
  have hS := measurableSet_siteCell z
  have hfin : volume (siteCell z) ≠ ⊤ := (volume_siteCell_lt_top z).ne
  have hφi : IntegrableOn φ (siteCell z) :=
    (hφ.continuousOn.integrableOn_compact (isCompact_closedBall (site z) _)).mono_set
      (siteCell_subset_closedBall z)
  have hφK : IntegrableOn (fun w ↦ φ w * K w) (siteCell z) :=
    hKi.bdd_mul hφ.aestronglyMeasurable (.of_forall hφB)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hφz
  obtain ⟨-, -, hz3⟩ := ha (site z) (mem_siteCell_of_norm_sub_lt (by
    rw [sub_self, norm_zero]; linarith [spacing_pos d]))
  have ha0 : 0 ≤ a := (vecNorm_nonneg _).trans hz3
  have hnn (k : ℕ) (w : Vec d) : 0 ≤ (vecNorm w ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg (vecNorm_nonneg w) k)
  set I₁ := ∫ w in siteCell z, (vecNorm w ^ d)⁻¹
  set I₂ := ∫ w in siteCell z, (vecNorm w ^ (d + 1))⁻¹
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun w ↦ hnn _ w
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun w ↦ hnn _ w
  -- the kernel at the centre
  have hKz : |K (site z)| ≤ C * (1 + a) * (I₁ + I₂) := by
    have h : |K (site z)| * (spacing d : ℝ) ^ d ≤ C * I₁ + C * a * I₂ := by
      rw [← volumeReal_siteCell z, mul_comm, ← smul_eq_mul, ← setIntegral_const,
        ← integral_const_mul, ← integral_const_mul,
        ← integral_add (h1i.const_mul _) (h2i.const_mul _)]
      refine setIntegral_mono_on (integrableOn_const hfin) ((h1i.const_mul _).add (h2i.const_mul _))
        hS fun w hw ↦ ?_
      have := abs_sub_abs_le_abs_sub (K (site z)) (K w)
      rw [abs_sub_comm] at this
      linarith [(hK w hw).1, (hK w hw).2]
    have h' : |K (site z)| ≤ |K (site z)| * (spacing d : ℝ) ^ d := le_mul_of_one_le_right (abs_nonneg _) hD
    refine (h'.trans h).trans ?_
    nlinarith [mul_nonneg hC hI₁, mul_nonneg hC hI₂, mul_nonneg (mul_nonneg hC ha0) hI₁]
  -- the splitting
  have e1 : ∫ w in siteCell z, φ w * K w =
      (∫ w in siteCell z, φ w * (K w - K (site z))) + (∫ w in siteCell z, φ w) * K (site z) := by
    rw [← integral_mul_const, ← integral_add _ (hφi.mul_const _)]
    · exact integral_congr_ae (.of_forall fun w ↦ by ring)
    · exact (hφK.sub (hφi.mul_const (K (site z)))).congr (.of_forall fun w ↦ by
        simp only [Pi.sub_apply]; ring)
  have e2 : ∫ w in siteCell z, g w * K w =
      (∫ w in siteCell z, (g w * K w - g (site z) * K (site z))) +
        (spacing d : ℝ) ^ d * (g (site z) * K (site z)) := by
    rw [integral_sub hgi (integrableOn_const hfin), setIntegral_const, volumeReal_siteCell,
      smul_eq_mul]
    ring
  have b1 : |∫ w in siteCell z, φ w * (K w - K (site z))| ≤ B * (C * a) * I₂ := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (h2i.const_mul _) ((ae_restrict_iff' hS).2
      (.of_forall fun w hw ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, mul_assoc]
    exact mul_le_mul (hφB w) (hK w hw).2 (abs_nonneg _) hB
  have b2 : |∫ w in siteCell z, (g w * K w - g (site z) * K (site z))| ≤ C * a * I₂ := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (h2i.const_mul _) ((ae_restrict_iff' hS).2
      (.of_forall fun w hw ↦ hg w hw))
  have b3 : |m / (spacing d : ℝ) ^ d| ≤ B := by
    rw [abs_div, abs_of_pos hD0]
    exact (div_le_self (abs_nonneg _) hD).trans hm
  have e : (∫ w in siteCell z, φ w * K w) -
      m / (spacing d : ℝ) ^ d * ∫ w in siteCell z, g w * K w =
        (∫ w in siteCell z, φ w * (K w - K (site z))) -
          m / (spacing d : ℝ) ^ d * (∫ w in siteCell z, (g w * K w - g (site z) * K (site z))) +
          ((∫ w in siteCell z, φ w) - m * g (site z)) * K (site z) := by
    rw [e1, e2]
    field_simp
    ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
  · rw [abs_mul]
    have := mul_le_mul b3 b2 (abs_nonneg _) hB
    linarith
  · rw [abs_mul]
    exact mul_le_mul hφz hKz (abs_nonneg _) hδ

/-- **The pairing with the homogeneous kernel** `K(w) = k(ŵ)|w|^{-d}`. Let `φ` be bounded by `B`,
supported in the cells `C_z ⊆ □_L \ □_{r₀}`, with cell integrals `m α(ẑ) + O(δ)`, `|m| ≤ B`. Then
`∫ φ K = (m/D₀^d) ω (L - r₀) log 3 ⨍ k α + O(B + δ L)`. -/
theorem exists_cell_pairing (hd : 0 < d) {k α : Vec d → ℝ} (hk : ContDiff ℝ ∞ k)
    (hα : ContDiff ℝ ∞ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r₀ L : ℕ), 4 * spacing d * √d ≤ (3 : ℝ) ^ r₀ →
      4 * √d * (3 : ℝ) ^ r₀ ≤ (3 : ℝ) ^ L → ∀ Z : Finset (Fin d → ℤ),
      (∀ z, z ∈ Z ↔ siteCell z ⊆ cube (0 : Vec d) L \ cube (0 : Vec d) r₀) →
      ∀ (φ : Vec d → ℝ) (B m δ : ℝ), Continuous φ → (∀ w, |φ w| ≤ B) → |m| ≤ B → 0 ≤ δ →
      (∀ w, (∀ z ∈ Z, w ∉ siteCell z) → φ w = 0) →
      (∀ z ∈ Z, |(∫ w in siteCell z, φ w) - m * α ((vecNorm (site z))⁻¹ • site z)| ≤ δ) →
      |(∫ w, φ w * homogKernel k w) - m / (spacing d : ℝ) ^ d *
          (newtonSphereArea d * (((L : ℝ) - r₀) * Real.log 3)) *
            ∫ ξ : USphere d, k (WithLp.ofLp ξ.1) * α (WithLp.ofLp ξ.1) ∂sphereProb d| ≤
        C * (B + δ * L) := by
  have hkα : ContDiff ℝ ∞ fun y ↦ k y * α y := hk.mul hα
  obtain ⟨C₁, hC₁, h₁⟩ := exists_homogKernel_bounds hk
  obtain ⟨C₂, hC₂, h₂⟩ := exists_homogKernel_bounds hkα
  set Ω := newtonSphereArea d
  have hΩ : 0 < Ω := newton_sphereArea_pos hd
  have hdR : (1 : ℝ) ≤ √d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
  have hD := spacing_pos d
  have hD1 : (1 : ℝ) ≤ spacing d := by linarith [spacing_ge d]
  set s := ∫ ξ : USphere d, k (WithLp.ofLp ξ.1) * α (WithLp.ofLp ξ.1) ∂sphereProb d
  set C := C₁ + C₂
  have hC : 0 < C := by positivity
  set a := √d * ((spacing d : ℝ) / 2)
  have ha0 : 0 ≤ a := by positivity
  have hl0 : 0 ≤ Real.log (3 * √d) := Real.log_nonneg (by linarith)
  have hl1 : 0 ≤ Real.log (4 * √d) := Real.log_nonneg (by linarith)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let C' : ℝ := 2 * (C * a) * (3 * Ω) + C * (1 + a) * (Ω * (Real.log (3 * √d) + Real.log 3) + 3 * Ω) +
    C * (Ω * (Real.log (3 * √d) + Real.log (4 * √d))) + Ω * Real.log (4 * √d) * |s| + 1
  refine ⟨C', by positivity, fun r₀ L hr hL Z hZ φ B m δ hφ hφB hm hδ hs hz ↦ ?_⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans hm
  have hr0 : (0 : ℝ) < 3 ^ r₀ := by positivity
  have hr1 : (1 : ℝ) ≤ 3 ^ r₀ := one_le_pow₀ (by norm_num)
  have hL0 : (0 : ℝ) < 3 ^ L := by positivity
  have hL1 : (1 : ℝ) ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      nlinarith
    · exact_mod_cast h
  have hrD : 4 * (spacing d : ℝ) ≤ 3 ^ r₀ := by nlinarith
  let E : Set (Vec d) := ⋃ z ∈ Z, siteCell z
  let So := annulus d ((3 : ℝ) ^ r₀ / 3) (√d * 3 ^ L)
  let Si := annulus d (√d * (3 : ℝ) ^ r₀) (3 ^ L / 4)
  have hmemZ {z : Fin d → ℤ} (hzZ : z ∈ Z) {w : Vec d} (hw : w ∈ siteCell z) :
      (3 : ℝ) ^ r₀ / 2 ≤ ‖w‖ ∧ ‖w‖ < 3 ^ L / 2 := by
    have h := (hZ z).1 hzZ hw
    have h1 := mem_cube_iff_norm_sub_lt.1 h.1
    have h2 := fun hc ↦ h.2 (mem_cube_iff_norm_sub_lt.2 hc)
    rw [sub_zero, zpow_natCast] at h1 h2
    exact ⟨not_lt.1 h2, h1⟩
  have hEo : E ⊆ So := by
    refine iUnion₂_subset fun z hzZ w hw ↦ ?_
    obtain ⟨h1, h2⟩ := hmemZ hzZ hw
    have h3 := norm_le_vecNorm w
    have h4 := vecNorm_le_sqrt_mul_norm w
    exact ⟨by linarith, by nlinarith⟩
  have hiE : Si ⊆ E := by
    intro w hw
    obtain ⟨h1, h2⟩ := (hw : vecNorm w ∈ Ioc _ _)
    obtain ⟨z, hzw⟩ := exists_mem_siteCell w
    refine mem_iUnion₂.2 ⟨z, (hZ z).2 fun x hx ↦ ?_, hzw⟩
    have h3 := norm_le_vecNorm w
    have h4 := vecNorm_le_sqrt_mul_norm w
    have h5 : (3 : ℝ) ^ r₀ < ‖w‖ := by nlinarith
    have h6 := norm_sub_site_le_of_mem_siteCell hzw
    have h7 := norm_sub_site_le_of_mem_siteCell hx
    have h8 := norm_sub_le_norm_sub_add_norm_sub w (site z) x
    rw [norm_sub_rev (site z) x] at h8
    have h9 := abs_le.1 (abs_norm_sub_norm_le w x)
    rw [mem_sdiff, mem_cube_iff_norm_sub_lt, mem_cube_iff_norm_sub_lt, sub_zero, zpow_natCast,
      zpow_natCast]
    constructor
    · nlinarith
    · linarith
  have hEm : MeasurableSet E := Z.measurableSet_biUnion fun z _ ↦ measurableSet_siteCell z
  have hoo : (3 : ℝ) ^ r₀ / 3 ≤ √d * 3 ^ L := by nlinarith
  have hii : √d * (3 : ℝ) ^ r₀ ≤ 3 ^ L / 4 := by linarith
  obtain ⟨n1, n2⟩ := integral_inv_annulus hd (by positivity) hoo
  obtain ⟨n3, n4⟩ := integral_inv_annulus hd (by positivity) hii
  obtain ⟨n5, n6⟩ := integral_inv_succ_annulus_le hd (by positivity) hoo
  obtain ⟨n7, -⟩ := integral_annulus hd hk.continuous (by positivity) hoo
  obtain ⟨n8', -⟩ := integral_annulus hd hkα.continuous (by positivity) hoo
  have n8 : IntegrableOn (homogKernel fun y ↦ k y * α y) So := n8'
  obtain ⟨-, n10⟩ := integral_annulus hd hkα.continuous (by positivity) hii
  have hnn (j : ℕ) (w : Vec d) : 0 ≤ (vecNorm w ^ j)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (vecNorm_nonneg w) j)
  -- the logarithms
  have hlog : Real.log ((3 : ℝ) ^ L / 3 ^ r₀) = ((L : ℝ) - r₀) * Real.log 3 := by
    rw [Real.log_div hL0.ne' hr0.ne', Real.log_pow, Real.log_pow]
    ring
  have lo : Real.log (√d * 3 ^ L / (3 ^ r₀ / 3)) =
      Real.log (3 * √d) + ((L : ℝ) - r₀) * Real.log 3 := by
    rw [← hlog, ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have li : Real.log (3 ^ L / 4 / (√d * 3 ^ r₀)) =
      ((L : ℝ) - r₀) * Real.log 3 - Real.log (4 * √d) := by
    rw [← hlog, ← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [lo] at n2
  rw [li] at n4 n10
  -- the cells
  have hcell : ∀ z ∈ Z,
      |(∫ w in siteCell z, φ w * homogKernel k w) - m / (spacing d : ℝ) ^ d *
        ∫ w in siteCell z, homogKernel (fun y ↦ k y * α y) w| ≤
      2 * B * (C * a) * (∫ w in siteCell z, (vecNorm w ^ (d + 1))⁻¹) +
        δ * (C * (1 + a) * ((∫ w in siteCell z, (vecNorm w ^ d)⁻¹) +
          ∫ w in siteCell z, (vecNorm w ^ (d + 1))⁻¹)) := by
    intro z hzZ
    have hsub : siteCell z ⊆ So := (subset_biUnion_of_mem (u := siteCell) hzZ).trans hEo
    have eg (w : Vec d) : α ((vecNorm w)⁻¹ • w) * homogKernel k w =
        homogKernel (fun y ↦ k y * α y) w := by
      simp only [homogKernel]
      ring
    have hnear : ∀ w ∈ siteCell z, 0 < vecNorm w ∧ 2 * vecNorm (w - site z) ≤ vecNorm w ∧
        vecNorm (w - site z) ≤ a := fun w hw ↦ by
      have h1 := (hmemZ hzZ hw).1.trans (norm_le_vecNorm w)
      have h2 : vecNorm (w - site z) ≤ a := (vecNorm_le_sqrt_mul_norm _).trans
        (mul_le_mul_of_nonneg_left (norm_sub_site_le_of_mem_siteCell hw) (Real.sqrt_nonneg _))
      have h3 : 4 * a = 2 * (spacing d * √d) := by simp only [a]; ring
      exact ⟨by linarith, by linarith, h2⟩
    have hup {g : Vec d → ℝ} {c : ℝ} (hc : c ≤ C) (hc0 : 0 < c)
        (hg : ∀ w : Vec d, |homogKernel g w| ≤ c * (vecNorm w ^ d)⁻¹ ∧
          ∀ z : Vec d, 0 < vecNorm w → 2 * vecNorm (w - z) ≤ vecNorm w →
            |homogKernel g w - homogKernel g z| ≤ c * vecNorm (w - z) * (vecNorm w ^ (d + 1))⁻¹) :
        ∀ w ∈ siteCell z, |homogKernel g w| ≤ C * (vecNorm w ^ d)⁻¹ ∧
          |homogKernel g w - homogKernel g (site z)| ≤ C * a * (vecNorm w ^ (d + 1))⁻¹ :=
      fun w hw ↦ by
        obtain ⟨p1, p2, p3⟩ := hnear w hw
        exact ⟨(hg w).1.trans (mul_le_mul_of_nonneg_right hc (hnn _ _)),
          ((hg w).2 _ p1 p2).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul hc p3 (vecNorm_nonneg _) hC.le) (hnn _ _))⟩
    have := cell_bound (z := z) (g := fun w ↦ α ((vecNorm w)⁻¹ • w)) (K := homogKernel k) hφ hB
      hC.le hφB hm hnear (hup (le_add_of_nonneg_right hC₂.le) hC₁ h₁)
      (fun w hw ↦ by
        simp only [eg]
        exact (hup (le_add_of_nonneg_left hC₁.le) hC₂ h₂ w hw).2)
      (n7.mono_set hsub) ((n8.mono_set hsub).congr_fun (fun w _ ↦ (eg w).symm)
        (measurableSet_siteCell z)) (n1.mono_set hsub) (n5.mono_set hsub) (hz z hzZ)
    simpa only [eg] using this
  have hsum {F : Vec d → ℝ} (hF : IntegrableOn F So) :
      ∑ z ∈ Z, ∫ w in siteCell z, F w = ∫ w in E, F w :=
    (integral_biUnion_finset Z (fun z _ ↦ measurableSet_siteCell z)
      (fun z _ w _ hzw ↦ disjoint_siteCell hzw) fun z hzZ ↦
        hF.mono_set ((subset_biUnion_of_mem (u := siteCell) hzZ).trans hEo)).symm
  have hφK : IntegrableOn (fun w ↦ φ w * homogKernel k w) So :=
    Integrable.bdd_mul n7 hφ.aestronglyMeasurable (.of_forall hφB)
  have hE1 : ∫ w in E, (vecNorm w ^ d)⁻¹ ≤ Ω * (Real.log (3 * √d) + ((L : ℝ) - r₀) * Real.log 3) := by
    rw [← n2]
    exact setIntegral_mono_set n1 (.of_forall fun w ↦ hnn _ w) hEo.eventuallyLE
  have hE2 : ∫ w in E, (vecNorm w ^ (d + 1))⁻¹ ≤ 3 * Ω := by
    refine (setIntegral_mono_set n5 (.of_forall fun w ↦ hnn _ w) hEo.eventuallyLE).trans
      (n6.trans ?_)
    rw [inv_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (div_le_self (by norm_num) hr1) hΩ.le
  have hE1' : ∫ w in E, (vecNorm w ^ d)⁻¹ ≤ Ω * (Real.log (3 * √d) + Real.log 3) * L := by
    refine hE1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hΩ.le
    have : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
    nlinarith [mul_nonneg this hl3.le, mul_le_mul_of_nonneg_left hL1 hl0]
  -- the sum over the cells
  have hS1 : |(∫ w, φ w * homogKernel k w) - m / (spacing d : ℝ) ^ d *
      ∫ w in E, homogKernel (fun y ↦ k y * α y) w| ≤
      2 * B * (C * a) * (3 * Ω) +
        δ * (C * (1 + a) * (Ω * (Real.log (3 * √d) + Real.log 3) * L + 3 * Ω)) := by
    have e1 : ∫ w, φ w * homogKernel k w = ∑ z ∈ Z, ∫ w in siteCell z, φ w * homogKernel k w := by
      rw [hsum hφK]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_).symm
      rw [hs w fun z hzZ hwz ↦ hw (mem_iUnion₂.2 ⟨z, hzZ, hwz⟩), zero_mul]
    rw [e1, ← hsum n8, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_add_distrib, hsum n1, hsum n5]
    exact add_le_add (mul_le_mul_of_nonneg_left hE2 (by positivity))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hE1' hE2) (by positivity)) hδ)
  -- the union of the cells and the annulus
  have hS2 : |(∫ w in E, homogKernel (fun y ↦ k y * α y) w) -
      Ω * (((L : ℝ) - r₀) * Real.log 3 - Real.log (4 * √d)) * s| ≤
        C * (Ω * (Real.log (3 * √d) + Real.log (4 * √d))) := by
    have hSi : MeasurableSet Si := measurableSet_annulus _ _
    change ∫ w in Si, homogKernel (fun y ↦ k y * α y) w = _ at n10
    rw [← n10, ← setIntegral_sdiff hSi (n8.mono_set hEo) hiE, ← Real.norm_eq_abs]
    have hdi : E \ Si ⊆ So \ Si := sdiff_subset_sdiff_left hEo
    refine (norm_integral_le_of_norm_le ((n1.mono_set (hdi.trans sdiff_subset)).const_mul C)
      (.of_forall fun w ↦ (h₂ w).1.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC₁.le) (hnn _ _)))).trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    refine (setIntegral_mono_set (n1.mono_set sdiff_subset) (.of_forall fun w ↦ hnn _ w)
      hdi.eventuallyLE).trans_eq ?_
    rw [setIntegral_sdiff hSi n1 (hiE.trans hEo)]
    change _ - ∫ w in annulus d _ _, _ = _
    rw [n2, n4]
    ring
  have b3 : |m / (spacing d : ℝ) ^ d| ≤ B := by
    rw [abs_div, abs_of_pos (pow_pos hD d)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ hD1)).trans hm
  set μ := m / (spacing d : ℝ) ^ d
  set X := ∫ w in E, homogKernel (fun y ↦ k y * α y) w
  have e : (∫ w, φ w * homogKernel k w) - μ * (Ω * (((L : ℝ) - r₀) * Real.log 3)) * s =
      ((∫ w, φ w * homogKernel k w) - μ * X) +
        μ * (X - Ω * (((L : ℝ) - r₀) * Real.log 3 - Real.log (4 * √d)) * s) -
          μ * (Ω * Real.log (4 * √d) * s) := by ring
  rw [e]
  have t1 := abs_sub (((∫ w, φ w * homogKernel k w) - μ * X) +
    μ * (X - Ω * (((L : ℝ) - r₀) * Real.log 3 - Real.log (4 * √d)) * s)) (μ * (Ω * Real.log (4 * √d) * s))
  have t2 := abs_add_le ((∫ w, φ w * homogKernel k w) - μ * X)
    (μ * (X - Ω * (((L : ℝ) - r₀) * Real.log 3 - Real.log (4 * √d)) * s))
  have t3 : |μ * (X - Ω * (((L : ℝ) - r₀) * Real.log 3 - Real.log (4 * √d)) * s)| ≤
      B * (C * (Ω * (Real.log (3 * √d) + Real.log (4 * √d)))) := by
    rw [abs_mul]
    exact mul_le_mul b3 hS2 (abs_nonneg _) hB
  have t4 : |μ * (Ω * Real.log (4 * √d) * s)| ≤ B * (Ω * Real.log (4 * √d) * |s|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Ω * Real.log (4 * √d))]
    exact mul_le_mul_of_nonneg_right b3 (by positivity)
  have t5 : δ * (C * (1 + a) * (Ω * (Real.log (3 * √d) + Real.log 3) * L + 3 * Ω)) ≤
      C * (1 + a) * (Ω * (Real.log (3 * √d) + Real.log 3) + 3 * Ω) * (δ * L) := by
    have h1 : 0 ≤ δ * (C * (1 + a) * (3 * Ω)) := by positivity
    have h2 := mul_le_mul_of_nonneg_left hL1 h1
    linarith
  have f1 : 0 ≤ C * (1 + a) * (Ω * (Real.log (3 * √d) + Real.log 3) + 3 * Ω) * B := by positivity
  have hδL : 0 ≤ δ * L := by positivity
  have f2 : 0 ≤ (2 * (C * a) * (3 * Ω) + C * (Ω * (Real.log (3 * √d) + Real.log (4 * √d))) +
    Ω * Real.log (4 * √d) * |s| + 1) * (δ * L) := by positivity
  have f3 : C' * (B + δ * L) = 2 * B * (C * a) * (3 * Ω) +
      B * (C * (Ω * (Real.log (3 * √d) + Real.log (4 * √d)))) + B * (Ω * Real.log (4 * √d) * |s|) + B +
      C * (1 + a) * (Ω * (Real.log (3 * √d) + Real.log 3) + 3 * Ω) * B +
      C * (1 + a) * (Ω * (Real.log (3 * √d) + Real.log 3) + 3 * Ω) * (δ * L) +
      (2 * (C * a) * (3 * Ω) + C * (Ω * (Real.log (3 * √d) + Real.log (4 * √d))) +
        Ω * Real.log (4 * √d) * |s| + 1) * (δ * L) := by
    simp only [C']
    ring
  linarith

end QuenchedIntermittency.ShellQuadrupole
