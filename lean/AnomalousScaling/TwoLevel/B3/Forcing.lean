module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import Homogenization.Sobolev.H1
import AnomalousScaling.FirstOrder.Defs.Cells
import AnomalousScaling.FirstOrder.Shell.Forcing
import AnomalousScaling.FirstOrder.Shell.Small
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.LocalStability.Far.Forcing
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet2.FracSeminorm
import AnomalousScaling.TwoLevel.ChainB.Identity
import AnomalousScaling.TwoLevel.Defs.Box
import AnomalousScaling.TwoLevel.Defs.Skew
import Algsuperdiff.Section3.Cutoff.Limit
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderFreezing

/-!
# The forcings of the three chains

AZ proof of Theorem `t.two.level`(b), Step 3 (`sections/09-two-levels.tex:528-546`). The forcings
are partition forcings `𝔊_{(l,l']}(φ)` and drift terms `f_{m,L} φ` with `φ ∈ H¹` of a cube. This
file shows that both lie in `L² ∩ H^s` of the cube, and records their weak forms
`∇·𝔊_{(l,l']}(φ) = ∇·((k_{l'} - k_l) ∇φ)` and `∇·(f_{m,L} (φ - c)) = ∇·((k_m - k_L) ∇φ)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Decay
open Algsuperdiff.Section4.Provider.Schauder (integral_vecDot_add_split)
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- `𝔥_s(g + h; U) < ∞` if both seminorms are finite. -/
private theorem twoB3_fracSeminorm_add_ne_top {s : ℝ} {U : Set (Vec d)} (hU : volume U ≠ 0)
    (hU' : volume U ≠ ∞) {g h : Vec d → Vec d} (hg : AEMeasurable g (volume.restrict U))
    (hh : AEMeasurable h (volume.restrict U)) (hg' : fracSeminorm s U g ≠ ∞)
    (hh' : fracSeminorm s U h ≠ ∞) : fracSeminorm s U (g + h) ≠ ∞ := by
  have hiff (F : Vec d → Vec d) : fracSeminorm s U F ≠ ∞ ↔
      (∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (vecNormSq (F x - F y)) *
        ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s))) ≠ ∞ := by
    unfold fracSeminorm
    rw [Ne, Ne, ENNReal.rpow_eq_top_iff_of_pos (by norm_num)]
    refine not_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h, ENNReal.mul_top (ENNReal.inv_ne_zero.2 hU')]⟩
    by_contra hF
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hU) hF h
  rw [FirstOrder.foShell_fracSeminorm_congr s hg.ae_eq_mk, hiff] at hg'
  rw [FirstOrder.foShell_fracSeminorm_congr s hh.ae_eq_mk, hiff] at hh'
  rw [FirstOrder.foShell_fracSeminorm_congr s (hg.ae_eq_mk.add hh.ae_eq_mk), hiff]
  have hgm := hg.measurable_mk
  generalize hg.mk g = g at hgm hg' ⊢
  generalize hh.mk h = h at hh' ⊢
  set I : (Vec d → Vec d) → Vec d × Vec d → ℝ≥0∞ := fun F q ↦
    ENNReal.ofReal (vecNormSq (F q.1 - F q.2)) *
      ENNReal.ofReal (vecNorm (q.1 - q.2)) ^ (-((d : ℝ) + 2 * s)) with hI
  have hsq : Measurable fun v : Vec d ↦ vecNormSq v := by
    unfold vecNormSq vecDot
    fun_prop
  have hIg : Measurable (I g) := by
    have hn : Measurable fun q : Vec d × Vec d ↦ vecNorm (q.1 - q.2) := by
      have hv (w : Vec d) : vecNorm w = Real.sqrt (vecNormSq w) := by
        rw [← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)]
      simp only [hv]
      exact (hsq.comp (measurable_fst.sub measurable_snd)).sqrt
    exact (hsq.comp ((hgm.comp measurable_fst).sub (hgm.comp measurable_snd))).ennreal_ofReal.mul
      (hn.ennreal_ofReal.pow_const _)
  have hpt (q : Vec d × Vec d) : I (g + h) q ≤ 2 * I g q + 2 * I h q := by
    have hle : vecNormSq ((g + h) q.1 - (g + h) q.2) ≤
        2 * vecNormSq (g q.1 - g q.2) + 2 * vecNormSq (h q.1 - h q.2) := by
      simp only [vecNormSq, vecDot, Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        nlinarith only [sq_nonneg (g q.1 i - g q.2 i - (h q.1 i - h q.2 i))]
    have h2 := ENNReal.ofReal_le_ofReal hle
    rw [ENNReal.ofReal_add (mul_nonneg zero_le_two (vecNormSq_nonneg _))
      (mul_nonneg zero_le_two (vecNormSq_nonneg _)), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat] at h2
    simp only [hI, ← mul_assoc, ← add_mul]
    exact mul_le_mul' h2 le_rfl
  have htwo : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have hbound : (∫⁻ x in U, ∫⁻ y in U, I (g + h) (x, y)) ≤
      2 * (∫⁻ x in U, ∫⁻ y in U, I g (x, y)) + 2 * ∫⁻ x in U, ∫⁻ y in U, I h (x, y) := by
    have hm : Measurable fun x ↦ ∫⁻ y in U, I g (x, y) := hIg.lintegral_prod_right'
    rw [← lintegral_const_mul' _ _ htwo, ← lintegral_const_mul' _ _ htwo,
      ← lintegral_add_left (hm.const_mul 2)]
    refine lintegral_mono fun x ↦ ?_
    rw [← lintegral_const_mul' _ _ htwo, ← lintegral_const_mul' _ _ htwo,
      ← lintegral_add_left (f := fun y ↦ 2 * I g (x, y))
        ((hIg.comp (measurable_prodMk_left (x := x))).const_mul 2)]
    exact lintegral_mono fun y ↦ hpt (x, y)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top htwo hg', ENNReal.mul_ne_top htwo hh'⟩) hbound

/-- The fields in `L²(U) ∩ H^s(U)`. -/
@[expose] def IsFracField (s : ℝ) (U : Set (Vec d)) (g : Vec d → Vec d) : Prop :=
  MemVectorL2 U g ∧ fracSeminorm s U g ≠ ∞

theorem IsFracField.add {s : ℝ} {x : Vec d} {l : ℤ} {g h : Vec d → Vec d}
    (hg : IsFracField s (cube x l) g) (hh : IsFracField s (cube x l) h) :
    IsFracField s (cube x l) (g + h) :=
  ⟨hg.1.add hh.1, twoB3_fracSeminorm_add_ne_top (volume_cube_pos x l).ne'
    (volume_cube_lt_top x l).ne hg.1.aestronglyMeasurable.aemeasurable
    hh.1.aestronglyMeasurable.aemeasurable hg.2 hh.2⟩

/-- `𝔊_{(l,l']}(φ) ∈ L² ∩ H^s(Ξ)` for `φ ∈ H¹(Ξ)`, `l' ≤ m_Ξ`. -/
theorem isFracField_partitionForcingBand [NeZero d] {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2)
    (ω : ℤ → ShellField d) (x : Vec d) {l l' mΞ : ℤ} (hl : l' ≤ mΞ)
    (φ : H1Function (cube x mΞ)) :
    IsFracField s (cube x mΞ) (partitionForcingBand ω l l' x mΞ φ.toFun) := by
  obtain ⟨C, -, h⟩ := FirstOrder.fo_shell_forcing_cube d hs hs2
  have hsum : partitionForcingBand ω l l' x mΞ φ.toFun =
      ∑ k ∈ Finset.Ioc l l', partitionForcing (ω k) k x mΞ φ.toFun := by
    funext p
    rw [Finset.sum_apply]
    rfl
  rw [hsum]
  refine Finset.sum_induction _ (IsFracField s (cube x mΞ)) (fun _ _ ↦ IsFracField.add)
    ⟨MemLp.zero, by simp [fracSeminorm, vecNormSq, vecDot]⟩ fun k hk ↦ ?_
  have hA := (h x mΞ k ((Finset.mem_Ioc.1 hk).2.trans hl) φ (ω k) 1 one_pos x mΞ subset_rfl).2
  exact ⟨hA.1, hA.2.1⟩

/-- The drift `f_{m,L} (φ - c)`, with `φ ∈ H¹` of a cube. -/
theorem isFracField_drift [NeZero d] {s : ℝ} (hs8 : s ≤ 1 / 8) (hs0 : 0 ≤ s)
    (ω : ℤ → ShellField d) (L m : ℤ) (x : Vec d) (l : ℤ) (φ : H1Function (cube x l)) (c : ℝ) :
    IsFracField s (cube x l) fun p ↦ (φ.toFun p - c) • bandForcing ω m L p := by
  have hV := (compare_cube_domain x l).1
  have hbdd := hV.isBoundedDomain.isBounded
  have hfin : IsFiniteMeasure (volume.restrict (cube x l)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top x l).ne
  set f := bandForcing ω m L with hf
  have hfc : ContDiff ℝ 1 f := contDiff_pi.2 fun j ↦
    contDiff_skewFieldDiv_apply (fun p q ↦ contDiff_shellBand ω L m p q) j
  have hK := hbdd.isCompact_closure
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hfc.continuous.continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (hfc.continuous_fderiv one_ne_zero).continuousOn
  have hvec (v : Vec d) : vecNormSq v ≤ d * ‖v‖ ^ 2 := by
    unfold vecNormSq vecDot
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
    have h := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at h
    exact (abs_mul_abs_self (v i)).symm.trans_le
      ((mul_le_mul h h (abs_nonneg _) (norm_nonneg _)).trans_eq (sq _).symm)
  have hsup (v : Vec d) : ‖v‖ ^ 2 ≤ vecNormSq v := by
    rw [← vecNorm_sq_eq_vecNormSq]
    exact pow_le_pow_left₀ (norm_nonneg _) (ShellField.norm_vec_le_vecNorm v) 2
  have hum : AEMeasurable φ.toFun (volume.restrict (cube x l)) :=
    φ.memL2.aestronglyMeasurable.aemeasurable
  have hu0 : MemLp (fun p ↦ φ.toFun p - c) 2 (volume.restrict (cube x l)) :=
    MemLp.sub φ.memL2 (memLp_const c)
  set u : Vec d → ℝ := fun p ↦ hum.mk φ.toFun p - c with hudef
  have hae : (fun p ↦ φ.toFun p - c) =ᵐ[volume.restrict (cube x l)] u :=
    hum.ae_eq_mk.mono fun p hp ↦ by simp only [hudef, ← hp]
  have hfL : MemLp f ⊤ (volume.restrict (cube x l)) :=
    MemLp.of_bound hfc.continuous.aestronglyMeasurable A
      (ae_restrict_of_forall_mem hV.isOpen.measurableSet fun p hp ↦ hA p (subset_closure hp))
  refine ⟨hu0.smul hfL (r := 2), ?_⟩
  have hcongr : fracSeminorm s (cube x l) (fun p ↦ (φ.toFun p - c) • f p) =
      fracSeminorm s (cube x l) fun p ↦ u p • f p :=
    FirstOrder.foShell_fracSeminorm_congr s (hae.mono fun p hp ↦ congrArg (· • f p) hp)
  rw [hcongr]
  -- the scalar seminorm of an `H¹` function is finite
  have hscal : fracSeminorm (1 / 8) (cube x l) (fun p ↦ Pi.single (0 : Fin d) (u p)) ≠ ∞ := by
    have h := FirstOrder.foB_ne_top (d := d) (s := 1 / 8) (by norm_num) (by norm_num) x l (l + 1)
      x l φ
    have hq : (x, l) ∈ FirstOrder.foCubes x l (l + 1) x l :=
      Or.inr ⟨lt_add_one l, subset_rfl, subset_rfl, le_rfl, le_min (by omega) le_rfl⟩
    have hle := le_iSup₂ (f := fun q (_ : q ∈ FirstOrder.foCubes x l (l + 1) x l) ↦
      FirstOrder.foOsc (1 / 8) q.1 q.2 φ.toFun) (x, l) hq
    have h2 := (ENNReal.add_ne_top.1 (ne_top_of_le_ne_top h hle)).2
    have h3 : fracSeminorm (1 / 8) (cube x l) (fun p ↦ Pi.single (0 : Fin d) (φ.toFun p)) ≠ ∞ :=
      fun ht ↦ h2 (by
        rw [ht, ENNReal.mul_top]
        exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos three_pos _)).ne')
    rw [FirstOrder.foShell_fracSeminorm_congr (1 / 8)
      (hum.ae_eq_mk.mono fun p hp ↦ congrArg (Pi.single (0 : Fin d)) hp)] at h3
    have hshift : fracSeminorm (1 / 8) (cube x l) (fun p ↦ Pi.single (0 : Fin d) (u p)) =
        fracSeminorm (1 / 8) (cube x l) fun p ↦ Pi.single (0 : Fin d) (hum.mk φ.toFun p) := by
      unfold fracSeminorm
      simp only [← Pi.single_sub, hudef, sub_sub_sub_cancel_right]
    rwa [hshift]
  obtain ⟨C, -, hC⟩ := LocalStability.exists_far_fracSeminorm_smul_sq_le d
  have hum' : Measurable u := hum.measurable_mk.sub_const c
  have hbound := hC x l u f (Real.sqrt d * A) (Real.sqrt d * B) hum'
    (fun y hy ↦ by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact (hvec _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hA y (subset_closure hy)) 2) (Nat.cast_nonneg _)))
    (fun y hy z hz ↦ by
      have hlip : ‖f y - f z‖ ≤ B * ‖y - z‖ :=
        hV.convex.closure.norm_image_sub_le_of_norm_fderiv_le
          (fun w _ ↦ hfc.differentiable one_ne_zero w) hB (subset_closure hz) (subset_closure hy)
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]
      refine (hvec _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      refine (pow_le_pow_left₀ (norm_nonneg _) hlip 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (hsup _) (sq_nonneg _))
  have hsq : (∫⁻ p in cube x l, ENNReal.ofReal (u p ^ 2)) ≠ ∞ :=
    ((hu0.ae_eq hae).integrable_sq.lintegral_lt_top).ne
  have h8 : fracSeminorm (1 / 8) (cube x l) (fun p ↦ u p • f p) ≠ ∞ := fun htop ↦ by
    rw [htop, ENNReal.top_pow two_ne_zero, top_le_iff, ENNReal.add_eq_top] at hbound
    rcases hbound with h | h
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top hscal) h
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.inv_ne_top.2 (volume_cube_pos x l).ne')) hsq h
  obtain ⟨C', -, hC'⟩ := exists_fracSeminorm_le_of_index_le d
  have h := hC' 1 (one_mem _) x l (1 / 8) s hs8 (by linarith only [hs0]) fun p ↦ u p • f p
  rw [compare_rotCube_one x l] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h8) h

/-- `∫ 𝔊_{(l,l']}(φ)·∇v = ∫ (k_{l'} - k_l)∇φ·∇v` on `Ξ`, off the exceptional set. -/
theorem integral_partitionForcingBand [NeZero d] (ω : ℤ → ShellField d)
    (hω : Cutoff.LowerTailGood ω) (x : Vec d) {l l' mΞ : ℤ} (hll : l ≤ l') (hl : l' ≤ mΞ)
    (φ : H1Function (cube x mΞ)) (v : H10Function (cube x mΞ)) :
    ∫ p in cube x mΞ,
        vecDot (partitionForcingBand ω l l' x mΞ φ.toFun p) (v.toH1Function.grad p) =
      ∫ p in cube x mΞ,
        vecDot (matVecMul (shellBand ω l l' p) (φ.grad p)) (v.toH1Function.grad p) := by
  have hbdd := (compare_cube_domain x mΞ).1.isBoundedDomain.isBounded
  have hm := (compare_cube_domain x mΞ).1.isOpen.measurableSet
  have hsumband : ∀ a b : ℤ, a ≤ b → ∀ p, shellBand ω a b p = ∑ k ∈ Finset.Ioc a b, ω k p := by
    intro a b hab p
    rcases shellBand_eq_sum ω hab with ⟨-, h⟩ | h
    · exact h p
    · classical
      simp only [shellBand, cutoffSum]
      rw [dite_eq_left hω, dite_eq_left hω,
        Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hω⟩ hab,
        Cutoff.finiteShellIncrement_apply]
      rfl
  have hshell : ∀ (k : ℤ) (p : Vec d), ω k p = shellBand ω (k - 1) k p := by
    intro k p
    have hI : Finset.Ioc (k - 1) k = {k} := by
      ext j
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    rw [hsumband (k - 1) k (by omega), hI, Finset.sum_singleton]
  have hflux : ∀ k, MemVectorL2 (cube x mΞ) fun p ↦ matVecMul (ω k p) (φ.grad p) := by
    intro k
    simp only [hshell k]
    exact memLp_shellBand_mulVec ω (k - 1) k hbdd hm φ.grad_memVectorL2
  have hG : ∀ k ∈ Finset.Ioc l l',
      MemVectorL2 (cube x mΞ) (partitionForcing (ω k) k x mΞ φ.toFun) := by
    intro k hk
    obtain ⟨C, -, hC⟩ := FirstOrder.fo_shell_forcing_cube d (s := 1 / 2) (by norm_num) le_rfl
    exact (hC x mΞ k ((Finset.mem_Ioc.1 hk).2.trans hl) φ (ω k) 1 one_pos x mΞ subset_rfl).2.1
  have hsplit : ∀ (T : Finset ℤ) (F : ℤ → Vec d → Vec d), (∀ k ∈ T, MemVectorL2 (cube x mΞ) (F k)) →
      ∫ p in cube x mΞ, vecDot (∑ k ∈ T, F k p) (v.toH1Function.grad p) =
        ∑ k ∈ T, ∫ p in cube x mΞ, vecDot (F k p) (v.toH1Function.grad p) := by
    intro T F
    induction T using Finset.induction_on with
    | empty => simp [vecDot]
    | insert k T hk ih =>
      intro hF
      have hT : ∀ j ∈ T, MemVectorL2 (cube x mΞ) (F j) := fun j hj ↦
        hF j (Finset.mem_insert_of_mem hj)
      rw [Finset.sum_insert hk, ← ih hT]
      exact integral_vecDot_add_split (hF k (Finset.mem_insert_self _ _))
        (memLp_finsetSum T hT) (fun p ↦ Finset.sum_insert hk) v
  have hL : ∀ p, matVecMul (shellBand ω l l' p) (φ.grad p) =
      ∑ k ∈ Finset.Ioc l l', matVecMul (ω k p) (φ.grad p) := by
    intro p
    rw [hsumband l l' hll]
    exact Matrix.sum_mulVec _ _ _
  simp only [hL, partitionForcingBand]
  rw [hsplit _ _ hG, hsplit _ _ fun k _ ↦ hflux k]
  exact Finset.sum_congr rfl fun k _ ↦ (two_chain_forcing_div (ω k) k x mΞ φ v).1.symm

/-- `∫ f_{m,L} (φ - c)·∇v = ∫ (k_m - k_L)∇φ·∇v`, by `(e.two.skew)`. -/
theorem integral_drift (ω : ℤ → ShellField d) (L m : ℤ) {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) (φ : H1Function U) (c : ℝ) (v : H10Function U) :
    ∫ p in U, vecDot ((φ.toFun p - c) • bandForcing ω m L p) (v.toH1Function.grad p) =
      ∫ p in U, vecDot (matVecMul (shellBand ω L m p) (φ.grad p)) (v.toH1Function.grad p) := by
  rw [two_skew hU (fun i j ↦ contDiff_shellBand ω L m i j)
    (fun p ↦ matTranspose_shellBand ω L m p) φ c v]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  exact vecDot_smul_left _ _ _

end AnomalousScaling.TwoLevel
