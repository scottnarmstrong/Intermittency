module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.TwoLevel.Defs.ShellBand
public import AnomalousScaling.Weighted.Defs.Observables
public import QuenchedIntermittency.Frozen.Defs.lowCellMoment
public import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.Solution
import AnomalousScaling.Exports.ABKInputsP3
import AnomalousScaling.FirstOrder.Defs.Displays
import AnomalousScaling.FirstOrder.OneShellA.Affine
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Weighted.Basic.Affine
import AnomalousScaling.Weighted.Defs.Continuity
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Genealogy.Descent.Startup
import QuenchedIntermittency.Ext.UpdB.OrderLowerFinal.Comparison
import QuenchedIntermittency.Lower.Cells.Index
import QuenchedIntermittency.Window.Lower.Main.Forcing
import QuenchedIntermittency.Window.Lower.Main.Gradient

/-!
# The cells of the root window

Section 11, Step 6h(3)–(4) (`12-order.tex:396–398`). Let `W = □_l` be the root window and `Z_b(ω, ζ)` the mean
over the cells of `□_{l-2}` of `|𝔹_{W,Q}(ω) ζ|^p`.

* `rootCellMoment_le`: always `Z_b(ω, ζ) ≤ (√d C_χ)^p S*_w`, `S*_w = ∑_a S*_{w,e_a}(a_l(ω))`.
* `rootCellMoment_le_of_close`: if the solution `c u` in `y + □_0`, `u` of data `e₁`, is close to the affine
  function `ℓ_ζ` on `W` and its forcing on `W` is small, then `Z_b(ω, ζ)` is at most `2^p` times the cell
  moment of `y + □_0`, times `c^p`, plus a small multiple of `S*_w`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling AnomalousScaling.FirstOrder AnomalousScaling.Prelim AnomalousScaling.Root
open AnomalousScaling.TwoLevel AnomalousScaling.Weighted IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerFinal

variable {d : ℕ}

/-- `S*_w = ∑_a S*_{w,e_a}(a_l(ω))` for the root window `w` of scale `l`. -/
@[expose] noncomputable def rootMaximal (M : ABKModel d) (Cδ : ℝ) (n : ℤ) (p : ℝ) (l : ℤ)
    (ω : ℤ → ShellField d) : ℝ≥0∞ :=
  ∑ a : Fin d, maximalObservable (sigmaBar M) Cδ n (basisVec a) p (baseWindow d l) (coeffField M.nu l ω)

private theorem cells_finite {n l : ℤ} (hn : n + 2 ≤ l) :
    {z : Fin d → ℤ | latticePt n z ∈ cube (0 : Vec d) (l - 2)}.Finite := by
  have h := lowCellsOf_finite (d := d) (show n ≤ l - 2 by lia) 0
  rwa [lowCellsOf, show latticePt (l - 2) (0 : Fin d → ℤ) = 0 by ext i; simp [latticePt]] at h

/-- The gradient of an admissible function on `□_l`. -/
private theorem gradient_error [NeZero d] (M : ABKModel d) (Cδ : ℝ) {n l : ℤ} (hn : n + 2 ≤ l) {p B : ℝ}
    (hp : 0 < p) (hB : 0 ≤ B) (ω : ℤ → ShellField d) (ψ : H1Function (cube (0 : Vec d) l))
    (g : Vec d → Vec d) (hg : MemVectorL2 (cube 0 l) g)
    (hψ : IsDivFormWeakSolutionOn (coeffField M.nu l ω) (cube 0 l) ψ g)
    (hN : normalizedSize (sigmaBar M) Cδ l (cube 0 l) ψ.toFun g ≤ ENNReal.ofReal B) :
    ENNReal.ofReal (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube 0 (l - 2)} fun z ↦
      vecNorm (volumeAverageVec (cube (latticePt n z) n) ψ.grad) ^ p) ≤
      ENNReal.ofReal ((Real.sqrt d * B) ^ p) * rootMaximal M Cδ n p l ω := by
  have key : ∀ W : Set (Vec d), W = cube 0 l → ∀ ψ : H1Function W, MemVectorL2 W g →
      IsDivFormWeakSolutionOn (coeffField M.nu l ω) W ψ g →
      normalizedSize (sigmaBar M) Cδ l W ψ.toFun g ≤ ENNReal.ofReal B →
      ENNReal.ofReal (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube 0 (l - 2)} fun z ↦
        vecNorm (volumeAverageVec (cube (latticePt n z) n) ψ.grad) ^ p) ≤
        ENNReal.ofReal ((Real.sqrt d * B) ^ p) * rootMaximal M Cδ n p l ω := by
    intro W hW
    obtain rfl : W = (baseWindow d l).carrier := hW.trans (compare_rotCube_one 0 l).symm
    intro ψ hg hψ hN
    refine (Window.qiwinlowB_window_gradient_error_of_pos (V := baseWindow d l) (l := l) rfl hn le_rfl
      (z := 0) (by ext i; simp [latticePt, baseWindow]) hp hB M Cδ ω
      (coeffField_isUniformlyElliptic M.nu_pos l ω (isDomain_window (baseWindow d l)).2.1) ⟨hg, hψ⟩
      hN).trans_eq ?_
    refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
    change (Finset.Icc l l).sup _ = _
    rw [Finset.Icc_self, Finset.sup_singleton]
    rfl
  exact key _ rfl ψ hg hψ hN

private theorem cell_subset {n l : ℤ} (hn : n + 2 ≤ l) {z : Fin d → ℤ}
    (hz : latticePt n z ∈ cube (0 : Vec d) (l - 2)) : cube (latticePt n z) n ⊆ cube 0 l := by
  intro x hx
  have h1 := mem_cube_iff_norm_sub_lt.1 hx
  have h2 := mem_cube_iff_norm_sub_lt.1 hz
  refine mem_cube_iff_norm_sub_lt.2 ?_
  have h3 := norm_sub_le_norm_sub_add_norm_sub x (latticePt n z) 0
  have h4 : (3 : ℝ) ^ n ≤ 3 ^ (l - 2) := zpow_le_zpow_right₀ (by norm_num) (by lia)
  have h5 : (3 : ℝ) ^ l = 9 * 3 ^ (l - 2) := by
    rw [show l = l - 2 + 2 by ring, zpow_add₀ (by norm_num), add_sub_cancel_right]
    norm_num
    ring
  have h6 : (0 : ℝ) < 3 ^ (l - 2) := by positivity
  linarith only [h1, h2, h3, h4, h5, h6]

/-- The solution of the root window with the data `ζ`: size, distance to the data, and cells. -/
private theorem exists_root_solution (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (M : ABKModel d) (ω : ℤ → ShellField d) (l : ℤ) (ζ : Vec d), vecNorm ζ = 1 →
      ∃ v : H1Function (cube (0 : Vec d) l),
        IsDivFormWeakSolutionOn (coeffField M.nu l ω) (cube 0 l) v 0 ∧
        (∀ Cδ : ℝ, normalizedSize (sigmaBar M) Cδ l (cube 0 l) v.toFun 0 ≤
          ENNReal.ofReal (chiConstant d)) ∧
        (∀ Q : Set (Vec d), Q ⊆ cube 0 l → (IsOpen Q ∧ Bornology.IsBounded Q ∧ Q.Nonempty) →
          matVecMul (cubeMatrix M.nu_pos l 0 Q ω) ζ = volumeAverageVec Q v.grad) ∧
        (∀ ε ≤ 1 / 4, homogErrorS (1 / 16) 1 0 l (coeffField M.nu l ω) (sigmaBar M l) ≤ ε →
          MemLp (fun p ↦ v.toFun p - vecDot ζ p) 2 (volume.restrict (cube 0 l)) ∧
          cubeOscillation (cube 0 l) l (fun p ↦ v.toFun p - vecDot ζ p) ≤ 2 * A * ε) := by
  obtain ⟨A, hA, haff⟩ := osa_oscillation_affine d hd
  refine ⟨A, hA, fun M ω l ζ hζ ↦ ?_⟩
  obtain ⟨ψ, h1, h2, h3⟩ := exists_affineSolution M.nu_pos l ω (0 : Vec d) l ζ
  refine ⟨affineSolution ζ ψ, h1, fun Cδ ↦ ?_, h3 rfl, fun ε hε he ↦ ?_⟩
  · have key : ∀ W : Set (Vec d), W = cube 0 l → ∀ (hW : IsOpen W ∧ Bornology.IsBounded W ∧ W.Nonempty)
        (ha : IsUniformlyElliptic W (coeffField M.nu l ω)) (f : Vec d → ℝ),
        f =ᵐ[volume.restrict W] solutionFun W hW (coeffField M.nu l ω) ha ζ 0 →
        normalizedSize (sigmaBar M) Cδ l W f 0 ≤ ENNReal.ofReal (chiConstant d) := by
      intro W hW
      obtain rfl : W = (baseWindow d l).carrier := hW.trans (compare_rotCube_one 0 l).symm
      intro _ ha f hf
      have h := normalizedSize_solution_le (sigmaBar M) Cδ (baseWindow d l) ha ζ hf
      rwa [hζ, mul_one] at h
    exact key _ rfl _ _ _ h2
  · have hσ : 0 < (sigmaBar M l : ℝ) := (Annealed.sigmaBar M l).2
    have hell := coeffField_isUniformlyElliptic M.nu_pos l ω (cube_isDomain (0 : Vec d) l).2.1
    have hsym : ∀ᵐ y ∂volume.restrict (cube (0 : Vec d) l),
        symmPart (coeffField M.nu l ω y) = M.nu • (1 : Mat d) :=
      .of_forall fun y ↦ osa_symmPart_coeffField M.nu l ω y
    have hbc : ∃ z : H10Function (cube (0 : Vec d) l), z.toH1Function.toFun
        =ᵐ[volume.restrict (cube 0 l)] fun y ↦ (affineSolution ζ ψ).toFun y - vecDot ζ y :=
      ⟨ψ, .of_forall fun y ↦ by rw [affineSolution_toFun]; exact (add_sub_cancel_left _ _).symm⟩
    obtain ⟨h4, h5⟩ := haff 0 l _ hell M.nu M.nu_pos hsym _ hσ ζ _ h1 hbc
    have h6 : foError (1 / 16) (sigmaBar M l) 0 l (coeffField M.nu l ω) ≤ ε := by
      have h := foError_le (show (0 : ℝ) < 1 / 16 by norm_num) (sigmaBar M l) 0 l (coeffField M.nu l ω)
        (H := 0) (by simp [matTranspose])
      simp only [sub_zero] at h
      exact h.trans he
    have h7 := fo_affine hell M.nu_pos.le hsym hσ (s := 1 / 2) (by norm_num) ζ _ h1 hbc
    rw [hζ, mul_one, show (1 / 2 : ℝ) / 8 = 1 / 16 by norm_num] at h7
    have h0 : 0 ≤ ε := (homogErrorS_nonneg (by norm_num) ..).trans he
    refine ⟨h4, h5.trans ?_⟩
    have h8 := mul_le_mul h6 (h7.trans (by linarith only [h6, hε] :
      1 + 2 * foError (1 / 16) (sigmaBar M l) 0 l (coeffField M.nu l ω) ≤ 2)) (foEnergy_nonneg ..) h0
    linarith only [mul_le_mul_of_nonneg_left h8 hA.le]

/-- `(x + y)^p ≤ 2^p (x^p + y^p)`. -/
private theorem add_rpow_le_two {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  wlog h : y ≤ x generalizing x y
  · rw [add_comm x y, add_comm (x ^ p)]
    exact this hy hx (le_of_not_ge h)
  calc (x + y) ^ p ≤ (2 * x) ^ p := Real.rpow_le_rpow (by positivity) (by linarith only [h]) hp
    _ = 2 ^ p * x ^ p := Real.mul_rpow (by norm_num) hx
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

/-- **The crude bound of the cells of the root window** (`12-order.tex:398`). -/
theorem rootCellMoment_le [NeZero d] (hd : 2 ≤ d) (M : ABKModel d) (Cδ : ℝ) {n l : ℤ} (hn : n + 2 ≤ l)
    {p : ℝ} (hp : 0 < p) (ω : ℤ → ShellField d) {ζ : Vec d} (hζ : vecNorm ζ = 1) :
    ENNReal.ofReal (lowCellMoment M.nu_pos l 0 n p (cube 0 (l - 2)) ω ζ) ≤
      ENNReal.ofReal ((Real.sqrt d * chiConstant d) ^ p) * rootMaximal M Cδ n p l ω := by
  obtain ⟨_, -, H⟩ := exists_root_solution d hd
  obtain ⟨v, h1, h2, h3, -⟩ := H M ω l ζ hζ
  have hχ : 0 ≤ chiConstant d := by unfold chiConstant; positivity
  refine le_of_eq_of_le (congrArg ENNReal.ofReal ?_)
    (gradient_error M Cδ hn hp hχ ω v 0 MemLp.zero h1 (h2 Cδ))
  unfold lowCellMoment
  refine congrArg (cellAvg _) (funext fun z ↦ ?_)
  rw [h3 _ (cell_subset hn z.2) (cube_isDomain _ n)]

/-- **The cells of the root window and of the solution cube** (`12-order.tex:398`). -/
theorem rootCellMoment_le_of_close (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ A : ℝ, 0 < A ∧ ∀ (M : ABKModel d) (Cδ : ℝ), 0 ≤ Cδ → ∀ n l : ℤ, n + 2 ≤ l → ∀ p : ℝ, 0 < p →
      ∀ (ω : ℤ → ShellField d) (ζ : Vec d), vecNorm ζ = 1 → ∀ (y e : Vec d) (_ : cube 0 l ⊆ cube y 0)
        (ψ : H10Function (cube y 0)),
      IsDivFormWeakSolutionOn (coeffField M.nu 0 ω) (cube y 0) (affineSolution e ψ) 0 →
      (∀ Q : Set (Vec d), Q ⊆ cube y 0 → (IsOpen Q ∧ Bornology.IsBounded Q ∧ Q.Nonempty) →
        matVecMul (cubeMatrix M.nu_pos 0 y Q ω) e = volumeAverageVec Q (affineSolution e ψ).grad) →
      ∀ c : ℝ, 0 ≤ c → ∀ ε ≤ 1 / 4,
      homogErrorS (1 / 16) 1 0 l (coeffField M.nu l ω) (sigmaBar M l) ≤ ε →
      cubeOscillation (cube 0 l) l (fun x ↦ (c • affineSolution e ψ).toFun x - vecDot ζ x) ≤ ε →
      ENNReal.ofReal Cδ * sizeDelta (sigmaBar M) l (cube 0 l) (fun x ↦ ((c • affineSolution e ψ).toFun x -
        volumeAverage (cube 0 l) (c • affineSolution e ψ).toFun) • bandForcing ω 0 l x) ≤
          ENNReal.ofReal ε →
      ENNReal.ofReal (lowCellMoment M.nu_pos l 0 n p (cube 0 (l - 2)) ω ζ) ≤
        ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal (c ^ p) *
          ENNReal.ofReal (lowCellMoment M.nu_pos 0 y n p (cube 0 (l - 2)) ω e) +
          ENNReal.ofReal ((Real.sqrt d * ((2 + 2 * A) * ε)) ^ p) * rootMaximal M Cδ n p l ω) := by
  obtain ⟨A, hA, H⟩ := exists_root_solution d hd
  refine ⟨A, hA, ?_⟩
  intro M Cδ hCδ n l hn p hp ω ζ hζ y e hsub ψ hu hread c hc ε hε he hosc hforce
  obtain ⟨v, hv, -, hcell, hclose⟩ := H M ω l ζ hζ
  obtain ⟨hvL, hvosc⟩ := hclose ε hε he
  have hε0 : 0 ≤ ε := (homogErrorS_nonneg (by norm_num) ..).trans he
  set u := affineSolution e ψ with hudef
  have hdom := (compare_cube_domain (0 : Vec d) l).1
  obtain ⟨hgL, heq⟩ := Window.qiwinlowB_comparison_equation M.nu_pos ω hdom hsub 0 l (c • u) v
    (isDivFormWeakSolutionOn_const_smul c hu) hv
  set φ := (c • u).restrict hdom.isOpen hsub - v with hφ
  have hN : normalizedSize (sigmaBar M) Cδ l (cube 0 l) φ.toFun (fun x ↦ ((c • u).toFun x -
      volumeAverage (cube 0 l) (c • u).toFun) • bandForcing ω 0 l x) ≤
        ENNReal.ofReal ((2 + 2 * A) * ε) := by
    have h1 : cubeOscillation (cube 0 l) l φ.toFun ≤ ε + 2 * A * ε := by
      have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) l)) :=
        isFiniteMeasure_restrict.2 (compare_cube_domain (0 : Vec d) l).2.2.1
      have huL : MemLp (fun x ↦ (c • u).toFun x - vecDot ζ x) 2 (volume.restrict (cube 0 l)) := by
        refine ((c • u).memL2.mono_measure (Measure.restrict_mono hsub le_rfl)).sub ?_
        refine (OrderBlock.memLp_affine 0 l 0 ζ).ae_eq (.of_forall fun x ↦ ?_)
        exact zero_add _
      have h := osa_cubeOscillation_sub_le 0 l huL hvL
      refine le_of_eq_of_le (congrArg _ (funext fun x ↦ ?_)) (h.trans (add_le_add hosc hvosc))
      rw [hφ, H1Function.sub_toFun]
      change (c • u).toFun x - v.toFun x = _
      ring
    calc _ ≤ ENNReal.ofReal (ε + 2 * A * ε) + ENNReal.ofReal ε :=
          add_le_add (ENNReal.ofReal_le_ofReal h1) hforce
      _ = _ := by rw [← ENNReal.ofReal_add (by positivity) hε0]; ring_nf
  have hgrad := gradient_error M Cδ hn hp (show 0 ≤ (2 + 2 * A) * ε by positivity) ω φ _ hgL heq hN
  set S : Set (Fin d → ℤ) := {z | latticePt n z ∈ cube (0 : Vec d) (l - 2)} with hS
  have hSf : S.Finite := cells_finite hn
  have hpt (z : S) : vecNorm (matVecMul (cubeMatrix M.nu_pos l 0 (cube (latticePt n z) n) ω) ζ) ^ p ≤
      2 ^ p * (c ^ p * vecNorm (matVecMul (cubeMatrix M.nu_pos 0 y (cube (latticePt n z) n) ω) e) ^ p +
        vecNorm (volumeAverageVec (cube (latticePt n z) n) φ.grad) ^ p) := by
    have hQ := cell_subset hn z.2
    have hfin : IsFiniteMeasure (volume.restrict (cube (latticePt n (z : Fin d → ℤ)) n)) :=
      isFiniteMeasure_restrict.2 (compare_cube_domain _ n).2.2.1
    rw [hcell _ hQ (cube_isDomain _ n), hread _ (hQ.trans hsub) (cube_isDomain _ n)]
    set Q := cube (latticePt n (z : Fin d → ℤ)) n
    have h1 : volumeAverageVec Q v.grad = c • volumeAverageVec Q u.grad - volumeAverageVec Q φ.grad := by
      ext i
      have hui := ((u.grad_memL2 i).mono_measure
        (Measure.restrict_mono (hQ.trans hsub) le_rfl)).integrable one_le_two
      have hvi := ((v.grad_memL2 i).mono_measure (Measure.restrict_mono hQ le_rfl)).integrable one_le_two
      have h2 : φ.grad = fun x ↦ c • u.grad x - v.grad x := by
        rw [hφ, H1Function.sub_grad]
        rfl
      rw [h2]
      change _ * ∫ x in Q, v.grad x i = c * (_ * ∫ x in Q, u.grad x i) -
        _ * ∫ x in Q, (c * u.grad x i - v.grad x i)
      rw [integral_sub (hui.const_mul c) hvi, integral_const_mul]
      ring
    have h2 : vecNorm (volumeAverageVec Q v.grad) ≤
        c * vecNorm (volumeAverageVec Q u.grad) + vecNorm (volumeAverageVec Q φ.grad) := by
      rw [h1]
      unfold vecNorm
      rw [WithLp.toLp_sub, WithLp.toLp_smul]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg hc]
    refine (Real.rpow_le_rpow (vecNorm_nonneg _) h2 hp.le).trans
      ((add_rpow_le_two (mul_nonneg hc (vecNorm_nonneg _)) (vecNorm_nonneg _) hp.le).trans_eq ?_)
    rw [Real.mul_rpow hc (vecNorm_nonneg _)]
  have havg := gndesc_cellAvg_mono hSf hpt
  rw [gndesc_cellAvg_const_mul hSf, gndesc_cellAvg_add hSf, gndesc_cellAvg_const_mul hSf] at havg
  have hnn (f : S → ℝ) (hf : ∀ z, 0 ≤ f z) : 0 ≤ cellAvg S f :=
    div_nonneg (finsum_nonneg hf) (Nat.cast_nonneg _)
  refine (ENNReal.ofReal_le_ofReal havg).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add
    (mul_nonneg (by positivity) (hnn _ fun z ↦ Real.rpow_nonneg (vecNorm_nonneg _) _))
    (hnn _ fun z ↦ Real.rpow_nonneg (vecNorm_nonneg _) _), ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' le_rfl (add_le_add le_rfl hgrad)

end QuenchedIntermittency.OrderLowerFinal
