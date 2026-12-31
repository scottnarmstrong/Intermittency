module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.TwoLevel.Defs.Partition
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.FirstOrder.Shell.Forcing
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.FirstOrder.Shell.Small
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.TwoLevel.ChainB.Identity
import AnomalousScaling.TwoLevel.ChainB.L2Bound
import AnomalousScaling.TwoLevel.Defs.Box
import Algsuperdiff.Section3.Cutoff.Limit
import Algsuperdiff.Section4.Provider.Schauder.CubeSchauderFreezing

/-!
# The two weak equations of the setup

AZ Lemma `l.blk.defect`, Steps 1–2 (`sections/10-block.tex:63-84`). With `V = x + □_m`,
`L = L₀ ≤ m` and `𝐆(φ) = 𝐆^V_{(L,m]}(φ)`: if `u = ℓ_ξ + f` solves `-∇·a_m∇u = 0` and
`-σΔψ = ∇·(k_m - k_L)ξ`, then `-∇·a_L∇u = ∇·𝐆(u)` and `-σΔψ = ∇·(𝐆(u) - 𝐆(f))`, with
`𝐆(u) ∈ H^s(V)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.Schauder (integral_vecDot_add_split)
open AnomalousScaling.TwoLevel (partitionForcing partitionForcingBand shellBand)
open scoped ENNReal

namespace AnomalousScaling.Block

variable {d : ℕ}

private theorem blk_vecNormSq_add_le (a b : Vec d) :
    vecNormSq (a + b) ≤ 2 * vecNormSq a + 2 * vecNormSq b := by
  simp only [vecNormSq, vecDot, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Pi.add_apply]
  nlinarith only [sq_nonneg (a i - b i)]

private theorem blk_measurable_gagliardo (s : ℝ) {F : Vec d → Vec d} (hF : Measurable F) :
    Measurable fun q : Vec d × Vec d ↦ ENNReal.ofReal (vecNormSq (F q.1 - F q.2)) *
      ENNReal.ofReal (vecNorm (q.1 - q.2)) ^ (-((d : ℝ) + 2 * s)) := by
  have hsq : Measurable fun v : Vec d ↦ vecNormSq v := by
    unfold vecNormSq vecDot
    fun_prop
  have hn : (fun q : Vec d × Vec d ↦ vecNorm (q.1 - q.2)) =
      fun q ↦ Real.sqrt (vecNormSq (q.1 - q.2)) := by
    funext q
    rw [← vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (vecNorm_nonneg _)]
  have hm : Measurable fun q : Vec d × Vec d ↦ vecNorm (q.1 - q.2) := by
    rw [hn]
    exact (hsq.comp (measurable_fst.sub measurable_snd)).sqrt
  exact (hsq.comp ((hF.comp measurable_fst).sub (hF.comp measurable_snd))).ennreal_ofReal.mul
    (hm.ennreal_ofReal.pow_const _)

private theorem blk_lintegral₂_two_add {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (a b c : α × α → ℝ≥0∞) (ha : Measurable a) (h : ∀ q, c q ≤ 2 * a q + 2 * b q) :
    ∫⁻ x, ∫⁻ y, c (x, y) ∂μ ∂μ ≤
      2 * (∫⁻ x, ∫⁻ y, a (x, y) ∂μ ∂μ) + 2 * ∫⁻ x, ∫⁻ y, b (x, y) ∂μ ∂μ := by
  have h1 : ∀ (a b c : α → ℝ≥0∞), Measurable a → (∀ x, c x ≤ 2 * a x + 2 * b x) →
      ∫⁻ x, c x ∂μ ≤ 2 * (∫⁻ x, a x ∂μ) + 2 * ∫⁻ x, b x ∂μ := by
    intro a b c ha h
    refine (lintegral_mono h).trans_eq ?_
    rw [lintegral_add_left (ha.const_mul 2),
      lintegral_const_mul' _ _ (ENNReal.ofNat_ne_top (n := 2)),
      lintegral_const_mul' _ _ (ENNReal.ofNat_ne_top (n := 2))]
  exact h1 (fun x ↦ ∫⁻ y, a (x, y) ∂μ) (fun x ↦ ∫⁻ y, b (x, y) ∂μ) (fun x ↦ ∫⁻ y, c (x, y) ∂μ)
    ha.lintegral_prod_right' fun x ↦ h1 (fun y ↦ a (x, y)) (fun y ↦ b (x, y)) (fun y ↦ c (x, y))
      (ha.comp measurable_prodMk_left) fun y ↦ h (x, y)

private theorem blk_gagliardo_add_le (s : ℝ) (U : Set (Vec d)) {g h : Vec d → Vec d}
    (hg : Measurable g) :
    (∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (vecNormSq ((g + h) x - (g + h) y)) *
        ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s))) ≤
      2 * (∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (vecNormSq (g x - g y)) *
        ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s))) +
      2 * ∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (vecNormSq (h x - h y)) *
        ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s)) := by
  refine blk_lintegral₂_two_add (volume.restrict U)
    (fun q ↦ ENNReal.ofReal (vecNormSq (g q.1 - g q.2)) *
      ENNReal.ofReal (vecNorm (q.1 - q.2)) ^ (-((d : ℝ) + 2 * s)))
    (fun q ↦ ENNReal.ofReal (vecNormSq (h q.1 - h q.2)) *
      ENNReal.ofReal (vecNorm (q.1 - q.2)) ^ (-((d : ℝ) + 2 * s)))
    (fun q ↦ ENNReal.ofReal (vecNormSq ((g + h) q.1 - (g + h) q.2)) *
      ENNReal.ofReal (vecNorm (q.1 - q.2)) ^ (-((d : ℝ) + 2 * s)))
    (blk_measurable_gagliardo s hg) fun q ↦ ?_
  obtain ⟨x, y⟩ := q
  dsimp only
  have h2 : ENNReal.ofReal (vecNormSq ((g + h) x - (g + h) y)) ≤
      2 * ENNReal.ofReal (vecNormSq (g x - g y)) +
        2 * ENNReal.ofReal (vecNormSq (h x - h y)) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add
        (mul_nonneg zero_le_two (vecNormSq_nonneg _)) (mul_nonneg zero_le_two (vecNormSq_nonneg _))]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (blk_vecNormSq_add_le _ _))
    simp only [Pi.add_apply, add_sub_add_comm]
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  exact mul_le_mul_left h2 _

private theorem blk_fracSeminorm_ne_top_iff (s : ℝ) {U : Set (Vec d)} (hU : volume U ≠ 0)
    (hU' : volume U ≠ ∞) (F : Vec d → Vec d) :
    fracSeminorm s U F ≠ ∞ ↔
      (∫⁻ x in U, ∫⁻ y in U, ENNReal.ofReal (vecNormSq (F x - F y)) *
        ENNReal.ofReal (vecNorm (x - y)) ^ (-((d : ℝ) + 2 * s))) ≠ ∞ := by
  unfold fracSeminorm
  rw [Ne, Ne, ENNReal.rpow_eq_top_iff_of_pos (by norm_num)]
  refine not_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h, ENNReal.mul_top (ENNReal.inv_ne_zero.2 hU')]⟩
  by_contra hF
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hU) hF h

private theorem blk_fracSeminorm_add_ne_top {s : ℝ} {U : Set (Vec d)} (hU : volume U ≠ 0)
    (hU' : volume U ≠ ∞) {g h : Vec d → Vec d} (hg : AEMeasurable g (volume.restrict U))
    (hh : AEMeasurable h (volume.restrict U)) (hg' : fracSeminorm s U g ≠ ∞)
    (hh' : fracSeminorm s U h ≠ ∞) : fracSeminorm s U (g + h) ≠ ∞ := by
  rw [AnomalousScaling.FirstOrder.foShell_fracSeminorm_congr s hg.ae_eq_mk,
    blk_fracSeminorm_ne_top_iff s hU hU'] at hg'
  rw [AnomalousScaling.FirstOrder.foShell_fracSeminorm_congr s hh.ae_eq_mk,
    blk_fracSeminorm_ne_top_iff s hU hU'] at hh'
  rw [AnomalousScaling.FirstOrder.foShell_fracSeminorm_congr s (hg.ae_eq_mk.add hh.ae_eq_mk),
    blk_fracSeminorm_ne_top_iff s hU hU']
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) hg',
      ENNReal.mul_ne_top (ENNReal.ofNat_ne_top (n := 2)) hh'⟩)
    (blk_gagliardo_add_le s U hg.measurable_mk)

/-- `𝐆_{(l,m]}(φ) ∈ H^s(V)` for `φ ∈ H¹(V)`, `V = x + □_m` (`10:67`). -/
theorem blk_forcing_regularity (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2)
    (ω : ℤ → ShellField d) (x : Vec d) (l m : ℤ) (φ : H1Function (cube x m)) :
    MemVectorL2 (cube x m) (partitionForcingBand ω l m x m φ.toFun) ∧
      fracSeminorm s (cube x m) (partitionForcingBand ω l m x m φ.toFun) ≠ ∞ := by
  obtain ⟨C, -, h⟩ := AnomalousScaling.FirstOrder.fo_shell_forcing_cube d hs hs2
  have hsum : partitionForcingBand ω l m x m φ.toFun =
      ∑ k ∈ Finset.Ioc l m, partitionForcing (ω k) k x m φ.toFun := by
    funext p
    rw [Finset.sum_apply]
    rfl
  have hk : ∀ k ∈ Finset.Ioc l m,
      MemVectorL2 (cube x m) (partitionForcing (ω k) k x m φ.toFun) ∧
        fracSeminorm s (cube x m) (partitionForcing (ω k) k x m φ.toFun) ≠ ∞ := by
    intro k hk
    have hA := (h x m k (Finset.mem_Ioc.1 hk).2 φ (ω k) 1 one_pos x m subset_rfl).2
    exact ⟨hA.1, hA.2.1⟩
  have hvol := (AnomalousScaling.compare_cube_domain x m).2.2
  have hv0 : volume (cube x m) ≠ 0 := fun h0 ↦ by
    have h1 := hvol.2
    rw [h0, ENNReal.toReal_zero] at h1
    exact (pow_pos (zpow_pos (three_pos (α := ℝ)) m) d).ne h1
  rw [hsum]
  refine Finset.sum_induction _
    (fun g ↦ MemVectorL2 (cube x m) g ∧ fracSeminorm s (cube x m) g ≠ ∞)
    (fun g g' hg hg' ↦ ⟨hg.1.add hg'.1, blk_fracSeminorm_add_ne_top hv0 hvol.1
      hg.1.aestronglyMeasurable.aemeasurable hg'.1.aestronglyMeasurable.aemeasurable hg.2 hg'.2⟩)
    ⟨MemLp.zero, ?_⟩ hk
  simp [fracSeminorm, vecNormSq, vecDot]

/-- `∫_V (k_m - k_l)∇φ·∇v = ∫_V 𝐆_{(l,m]}(φ)·∇v` off the exceptional set. -/
private theorem blk_forcing_pairing (ω : ℤ → ShellField d) (hω : Cutoff.LowerTailGood ω)
    (x : Vec d) {l m : ℤ} (hlm : l ≤ m) (φ : H1Function (cube x m)) (v : H10Function (cube x m))
    (hG : ∀ k, MemVectorL2 (cube x m) (partitionForcing (ω k) k x m φ.toFun)) :
    ∫ p in cube x m, vecDot (matVecMul (shellBand ω l m p) (φ.grad p)) (v.toH1Function.grad p) =
      ∫ p in cube x m, vecDot (partitionForcingBand ω l m x m φ.toFun p)
        (v.toH1Function.grad p) := by
  have hsumband : ∀ (l m : ℤ), l ≤ m → ∀ p, shellBand ω l m p = ∑ k ∈ Finset.Ioc l m, ω k p := by
    intro l m hlm p
    classical
    simp only [shellBand, cutoffSum]
    rw [dite_eq_left hω, dite_eq_left hω,
      Cutoff.cutoff_sub_cutoff_eq_finiteShellIncrement ⟨ω, hω⟩ hlm,
      Cutoff.finiteShellIncrement_apply]
    rfl
  have hshell : ∀ (k : ℤ) (p : Vec d), ω k p = shellBand ω (k - 1) k p := by
    intro k p
    have hI : Finset.Ioc (k - 1) k = {k} := by
      ext j
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    rw [hsumband (k - 1) k (by omega), hI, Finset.sum_singleton]
  have hband := hsumband l m hlm
  have hbdd := (AnomalousScaling.compare_cube_domain x m).1.isBoundedDomain.isBounded
  have hm := (AnomalousScaling.compare_cube_domain x m).1.isOpen.measurableSet
  have hflux : ∀ k, MemVectorL2 (cube x m) fun p ↦ matVecMul (ω k p) (φ.grad p) := by
    intro k
    simp only [hshell k]
    exact AnomalousScaling.TwoLevel.memLp_shellBand_mulVec ω (k - 1) k hbdd hm φ.grad_memVectorL2
  have hsplit : ∀ F : ℤ → Vec d → Vec d, (∀ k, MemVectorL2 (cube x m) (F k)) →
      ∫ p in cube x m, vecDot (∑ k ∈ Finset.Ioc l m, F k p) (v.toH1Function.grad p) =
        ∑ k ∈ Finset.Ioc l m, ∫ p in cube x m, vecDot (F k p) (v.toH1Function.grad p) := by
    intro F hF
    have hmem : ∀ T : Finset ℤ, MemVectorL2 (cube x m) fun p ↦ ∑ k ∈ T, F k p :=
      fun T ↦ memLp_finsetSum T fun k _ ↦ hF k
    induction Finset.Ioc l m using Finset.induction_on with
    | empty => simp [vecDot]
    | insert k T hk ih =>
      rw [Finset.sum_insert hk, ← ih]
      exact integral_vecDot_add_split (hF k) (hmem T) (fun p ↦ Finset.sum_insert hk) v
  have hL : (fun p ↦ matVecMul (shellBand ω l m p) (φ.grad p)) =
      fun p ↦ ∑ k ∈ Finset.Ioc l m, matVecMul (ω k p) (φ.grad p) := by
    funext p
    rw [hband]
    exact Matrix.sum_mulVec _ _ _
  calc
    _ = ∫ p in cube x m, vecDot (∑ k ∈ Finset.Ioc l m, matVecMul (ω k p) (φ.grad p))
        (v.toH1Function.grad p) := by
      simp only [congrFun hL]
    _ = _ := by
      rw [hsplit _ hflux]
      unfold partitionForcingBand
      rw [hsplit _ hG]
      exact Finset.sum_congr rfl fun k _ ↦ (AnomalousScaling.TwoLevel.two_chain_forcing_div (ω k) k x m φ v).1

/-- **The two equations** (`10:67`, `10:83`) for `u = ℓ_ξ + f` and `ψ`: `u` solves the `a_l`
problem with forcing `𝐆(u)`, and `ψ` the `σΔ` problem with forcing `𝐆(u) - 𝐆(f)`. -/
theorem blk_setup_equations (d : ℕ) [NeZero d] (ν σ : ℝ) (ω : ℤ → ShellField d)
    (hω : Cutoff.LowerTailGood ω) (x : Vec d) (l m : ℤ) (hlm : l ≤ m) (ξ : Vec d)
    (ℓ : H1Function (cube x m)) (hℓ : ℓ.grad =ᵐ[volume.restrict (cube x m)] fun _ ↦ ξ)
    (f ψ : H10Function (cube x m))
    (hu : IsDivFormWeakSolutionOn (coeffField ν m ω) (cube x m) (ℓ + f.toH1Function) 0)
    (hψ : IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x m) ψ.toH1Function
      fun p ↦ matVecMul (shellBand ω l m p) ξ)
    (hν : 0 < ν) :
    IsDivFormWeakSolutionOn (coeffField ν l ω) (cube x m) (ℓ + f.toH1Function)
        (partitionForcingBand ω l m x m (ℓ + f.toH1Function).toFun) ∧
      IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (cube x m) ψ.toH1Function
        (partitionForcingBand ω l m x m (ℓ + f.toH1Function).toFun -
          partitionForcingBand ω l m x m f.toH1Function.toFun) := by
  set u := ℓ + f.toH1Function with hudef
  have hbdd := (AnomalousScaling.compare_cube_domain x m).1.isBoundedDomain.isBounded
  have hm := (AnomalousScaling.compare_cube_domain x m).1.isOpen.measurableSet
  have hflux : MemVectorL2 (cube x m) fun p ↦ matVecMul (coeffField ν l ω p) (u.grad p) :=
    AnomalousScaling.compare_memVectorL2_flux (AnomalousScaling.coeffField_isUniformlyElliptic hν l ω hbdd) u.grad_memVectorL2
  obtain ⟨C, -, hC⟩ := AnomalousScaling.FirstOrder.fo_shell_forcing_cube d (s := 1 / 2) (by norm_num) le_rfl
  have hGk : ∀ (φ : H1Function (cube x m)) (k : ℤ),
      MemVectorL2 (cube x m) (partitionForcing (ω k) k x m φ.toFun) := by
    intro φ k
    by_cases hk : k ≤ m
    · exact (hC x m k hk φ (ω k) 1 one_pos x m subset_rfl).2.1
    -- shells above `m` do not occur in the band
    · exact ((AnomalousScaling.TwoLevel.two_chain_forcing_L2 d).choose_spec.2 (ω k) k x m (cube x m) m
        (AnomalousScaling.TwoLevel.isBox_cube x m) subset_rfl φ.toFun φ.memL2).1
  have hpair : ∀ (φ : H1Function (cube x m)) (v : H10Function (cube x m)),
      ∫ p in cube x m, vecDot (matVecMul (shellBand ω l m p) (φ.grad p)) (v.toH1Function.grad p) =
        ∫ p in cube x m, vecDot (partitionForcingBand ω l m x m φ.toFun p)
          (v.toH1Function.grad p) :=
    fun φ v ↦ blk_forcing_pairing ω hω x hlm φ v (hGk φ)
  have hK : ∀ φ : H1Function (cube x m),
      MemVectorL2 (cube x m) fun p ↦ matVecMul (shellBand ω l m p) (φ.grad p) :=
    fun φ ↦ AnomalousScaling.TwoLevel.memLp_shellBand_mulVec ω l m hbdd hm φ.grad_memVectorL2
  have hband : ∀ φ : H1Function (cube x m),
      MemVectorL2 (cube x m) (partitionForcingBand ω l m x m φ.toFun) :=
    fun φ ↦ memLp_finsetSum _ fun k _ ↦ hGk φ k
  refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
  · have h := hu v
    have hsplit : ∫ p in cube x m, vecDot (matVecMul (coeffField ν m ω p) (u.grad p))
          (v.toH1Function.grad p) =
        (∫ p in cube x m, vecDot (matVecMul (coeffField ν l ω p) (u.grad p))
          (v.toH1Function.grad p)) +
        ∫ p in cube x m, vecDot (matVecMul (shellBand ω l m p) (u.grad p))
          (v.toH1Function.grad p) :=
      integral_vecDot_add_split hflux (hK u) (fun p ↦ by
        rw [AnomalousScaling.TwoLevel.coeffField_eq_add_shellBand ν ω l m p]
        exact Matrix.add_mulVec _ _ _) v
    rw [hsplit, hpair] at h
    simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at h
    linarith only [h]
  · rw [hψ v]
    have hsub : MemVectorL2 (cube x m) (partitionForcingBand ω l m x m u.toFun -
        partitionForcingBand ω l m x m f.toH1Function.toFun) :=
      (hband u).sub (hband f.toH1Function)
    have h1 := integral_vecDot_add_split (H := partitionForcingBand ω l m x m u.toFun)
      hsub (hband f.toH1Function) (fun p ↦ (sub_add_cancel _ _).symm) v
    have hξ : MemVectorL2 (cube x m) fun p ↦ matVecMul (shellBand ω l m p) ξ := by
      have : IsFiniteMeasure (volume.restrict (cube x m)) :=
        isFiniteMeasure_restrict.2 hbdd.measure_lt_top.ne
      exact AnomalousScaling.TwoLevel.memLp_shellBand_mulVec ω l m hbdd hm (memLp_const ξ)
    have h2 : ∫ p in cube x m, vecDot (matVecMul (shellBand ω l m p) (u.grad p))
          (v.toH1Function.grad p) =
        (∫ p in cube x m, vecDot (matVecMul (shellBand ω l m p) ξ) (v.toH1Function.grad p)) +
        ∫ p in cube x m, vecDot (matVecMul (shellBand ω l m p) (f.toH1Function.grad p))
          (v.toH1Function.grad p) := by
      rw [← integral_vecDot_add_split (H := fun p ↦ matVecMul (shellBand ω l m p) ξ +
        matVecMul (shellBand ω l m p) (f.toH1Function.grad p)) hξ (hK f.toH1Function)
        (fun _ ↦ rfl) v]
      refine integral_congr_ae (hℓ.mono fun p hp ↦ ?_)
      have hg : u.grad p = ξ + f.toH1Function.grad p := by
        rw [hudef, H1Function.add_grad]
        exact congrArg (· + _) hp
      simp only [hg]
      exact congrArg (fun z ↦ vecDot z _) (Matrix.mulVec_add _ _ _)
    rw [hpair, hpair] at h2
    rw [h1] at h2
    linarith only [h2]

end AnomalousScaling.Block
