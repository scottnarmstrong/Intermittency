module

public import AZCondensed.Frozen.Defs.freshPairMatrix
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.cellIndex
public import Algsuperdiff.Section4.Support.Events
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AZCondensed.Prelim.Grid.Cover
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.NoncommRing

/-! # Moments of the two matrices in a consecutive triple. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AZCondensed.Slopes

variable {d : ℕ}

private theorem tilt_cube_margin {x z : Vec d} {m L : ℤ} (hLm : L ≤ m)
    (hz : z ∈ cube x (m - 2)) {u : Vec d} (hu : u ∈ cube z (L - 2)) :
    u ∈ cube x m ∧ ∀ a ∈ frontier (cube x m),
      (3 : ℝ) ^ m / 4 ≤ vecNorm (u - a) := by
  have hp : (3 : ℝ) ^ (m - 2) = 3 ^ m / 9 := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  have hL : (3 : ℝ) ^ (L - 2) ≤ 3 ^ (m - 2) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h (i : Fin d) : |u i - x i| < (3 : ℝ) ^ m / 9 := by
    have hu' := Prelim.mem_cube_iff_coord.1 hu i
    have hz' := Prelim.mem_cube_iff_coord.1 hz i
    have ht := abs_add_le (u i - z i) (z i - x i)
    rw [sub_add_sub_cancel] at ht
    linarith only [hu', hz', ht, hL, hp]
  have hm : 0 < (3 : ℝ) ^ m := by positivity
  constructor
  · exact Prelim.mem_cube_iff_coord.2 fun i ↦ (h i).trans (by linarith only [hm])
  intro a ha
  have ha' : a ∉ cube x m := by
    have hopen : IsOpen (cube x m) := (Model.cube_isDomain x m).1
    rw [hopen.frontier_eq] at ha
    exact ha.2
  rw [Prelim.mem_cube_iff_coord] at ha'
  push Not at ha'
  obtain ⟨i, hi⟩ := ha'
  have ht := abs_add_le (a i - u i) (u i - x i)
  rw [sub_add_sub_cancel, abs_sub_comm (a i) (u i)] at ht
  exact (show (3 : ℝ) ^ m / 4 ≤ |u i - a i| by
    linarith only [ht, hi, h i, hm]).trans
      (PiLp.norm_apply_le (WithLp.toLp 2 (u - a) : EuclideanSpace ℝ (Fin d)) i)

private theorem tilt_fresh_product_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X W : Ω → Mat d} (hX : AEStronglyMeasurable X μ) (hW : AEStronglyMeasurable W μ)
    {q : ℝ} (hq : 1 ≤ q) :
    eLpNorm (fun ω ↦ matrixOperatorNorm ((1 + X ω) * (1 + W ω) - 1))
        (ENNReal.ofReal q) μ ≤
      eLpNorm (fun ω ↦ matrixOperatorNorm (X ω)) (ENNReal.ofReal q) μ +
      eLpNorm (fun ω ↦ matrixOperatorNorm (W ω)) (ENNReal.ofReal q) μ +
      eLpNorm (fun ω ↦ matrixOperatorNorm (X ω)) (ENNReal.ofReal (2 * q)) μ *
      eLpNorm (fun ω ↦ matrixOperatorNorm (W ω)) (ENNReal.ofReal (2 * q)) μ := by
  let f := fun ω ↦ matrixOperatorNorm (X ω)
  let g := fun ω ↦ matrixOperatorNorm (W ω)
  have hf : AEStronglyMeasurable f μ :=
    ShellField.continuous_matrixOperatorNorm.comp_aestronglyMeasurable hX
  have hg : AEStronglyMeasurable g μ :=
    ShellField.continuous_matrixOperatorNorm.comp_aestronglyMeasurable hW
  have he : AEStronglyMeasurable
      (fun ω ↦ matrixOperatorNorm ((1 + X ω) * (1 + W ω) - 1)) μ :=
    ShellField.continuous_matrixOperatorNorm.comp_aestronglyMeasurable
      (((aestronglyMeasurable_const.add hX).mul (aestronglyMeasurable_const.add hW)).sub
        aestronglyMeasurable_const)
  have hq0 : 0 < q := by linarith
  have : ENNReal.HolderTriple (ENNReal.ofReal (2 * q)) (ENNReal.ofReal (2 * q))
      (ENNReal.ofReal q) := ⟨by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
    ring⟩
  have hp : 1 ≤ ENNReal.ofReal q := by simpa using ENNReal.ofReal_le_ofReal hq
  have hmul := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
    (p := ENNReal.ofReal (2 * q)) (q := ENNReal.ofReal (2 * q)) (r := ENNReal.ofReal q)
    (· * ·) 1 (by fun_prop) hf hg
    (Filter.Eventually.of_forall fun ω ↦ by rw [norm_mul, NNReal.coe_one, one_mul])
  calc
    _ ≤ eLpNorm ((f + g) + f * g) (ENNReal.ofReal q) μ := by
      apply eLpNorm_mono_real he
      intro ω
      rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _),
        show (1 + X ω) * (1 + W ω) - 1 = (X ω + W ω) + X ω * W ω by noncomm_ring]
      have hsum (A B : Mat d) :
          matrixOperatorNorm (A + B) ≤ matrixOperatorNorm A + matrixOperatorNorm B := by
        simpa only [add_sub_cancel_left] using
          matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (A + B) A
      exact (hsum _ _).trans (add_le_add (hsum _ _) (matrixOperatorNorm_mul_le _ _))
    _ ≤ _ := (eLpNorm_add_le hp).trans
      (add_le_add (eLpNorm_add_le hp) (by
        have hfg : f * g = fun x ↦ f x * g x := funext (Pi.mul_apply f g)
        simpa only [hfg, ENNReal.coe_one, one_mul] using hmul))

/-- Equation (8.21). The fresh factors and their product have small operator-norm moments for every
triple. -/
theorem fresh_pair_matrix_moments_of_inputs (J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_g_fresh_moments : ∀ (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
    ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m : ℤ) (g : ℕ) (U : Set (Vec d)),
      NullMeasurableSet U volume → U ⊆ cube z m → 0 < volume U →
    (∀ x ∈ U, ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - a)) →
    ∀ q : ℝ, 1 ≤ q →
    let L : ℤ := m - g
    let B := C * Real.sqrt q * (sigmaBar M L)⁻¹ *
      Real.sqrt (∑ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (2 * γ * k))
    AEStronglyMeasurable (fun ω ↦ volumeAverageMat U (freshTensor M z m g ω)) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (volumeAverageMat U (freshTensor M z m g ω)))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B ∧
      B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g)) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
    ∀ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ C₀⁻¹ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * (blockLength γ : ℝ) ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m L c : ℤ, blockLength γ ≤ m - L →
      (J : ℤ) * blockLength γ ≤ L - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let T := fun ω ↦ freshPairMatrix M z z' L c ω - 1
    let P := freshPairMatrix M 0 z m L
    let μ := M.P.toMeasure
    eLpNorm (fun ω ↦ matrixOperatorNorm (T ω)) (ENNReal.ofReal q) μ +
      eLpNorm (fun ω ↦ matrixOperatorNorm (P ω - 1)) (ENNReal.ofReal q) μ +
      eLpNorm (fun ω ↦ matrixOperatorNorm ((1 + T ω) * P ω - 1)) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ * (blockLength γ : ℝ))) ∧
    C * Real.sqrt (q * γ * (blockLength γ : ℝ)) ≤ C * Real.sqrt q / p := by
  obtain ⟨_, K, γ₀, _, hK, hγ₀, hγ₀', H⟩ := e_g_fresh_moments cstar hcstar
  let A := 3 * K * Real.sqrt (6 * (J : ℝ))
  have hJ' : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨4 * A + A ^ 2, γ₀, by positivity, hγ₀, ?_⟩
  intro C₀ hC₀ γ hγ hγmax hγC₀ p hp hrange M hM hR m L c hML hLc hmc a ha b hb q hq hqp z z' T P μ
  have hC₀₂ : 256 ≤ C₀ := (le_max_left _ _).trans hC₀
  have hC₀₃ : 3 * (J : ℝ) ≤ C₀ := (le_max_right _ _).trans hC₀
  have hC₀pos : 0 < C₀ := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 ≤ q := by linarith
  have hγ₁ : γ < 1 := by linarith
  let h : ℝ := blockLength γ
  have hhZ : 0 < blockLength γ := Int.ceil_pos.2
    (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ hγ₁).ne))
  have hh : 0 < h := Int.cast_pos.2 hhZ
  have hcL : c ≤ L := by
    have : 0 ≤ (J : ℤ) * blockLength γ := mul_nonneg (by positivity) hhZ.le
    omega
  have hLm : L ≤ m := by omega
  have hsmall : γ * h ≤ C₀⁻¹ := by
    have : 1 ≤ p ^ 2 := by nlinarith
    nlinarith only [hrange, mul_nonneg (sub_nonneg.2 this) (mul_nonneg hγ.le hh.le)]
  have hinv (a : ℝ) (ha : a ≤ C₀) : a * C₀⁻¹ ≤ 1 := by
    simpa only [mul_inv_cancel₀ hC₀pos.ne'] using
      mul_le_mul_of_nonneg_right ha (inv_nonneg.2 hC₀pos.le)
  have hphase : 3 * (J : ℝ) * (γ * h) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left hsmall (by positivity)).trans
    exact hinv _ hC₀₃
  have hqsmall : q * γ * h ≤ 1 := by
    have h1 : q ≤ 2 * p ^ 2 := by nlinarith
    have h2 : (2 : ℝ) * C₀⁻¹ ≤ 1 := hinv _ (by linarith)
    nlinarith only [h1, h2, hrange,
      mul_nonneg (sub_nonneg.2 h1) (mul_nonneg hγ.le hh.le)]
  have hmatrix (x y : Vec d) (u l : ℤ) (hlu : l ≤ u)
      (hg : u - l ≤ 3 * (J : ℤ) * blockLength γ) (hy : y ∈ cube x (u - 2)) :
      AEStronglyMeasurable (fun ω ↦ freshPairMatrix M x y u l ω - 1) μ ∧
      ∀ r : ℝ, 1 ≤ r → r ≤ 2 * q →
      eLpNorm (fun ω ↦ matrixOperatorNorm (freshPairMatrix M x y u l ω - 1))
        (ENNReal.ofReal r) μ ≤ ENNReal.ofReal (A * Real.sqrt (q * γ * h)) := by
    let U := cube y (l - 2)
    have hU := (Model.cube_isDomain y (l - 2)).1
    have hvol : 0 < volume U := by
      have ht := Prelim.volume_cube_toReal y (l - 2)
      change (volume U).toReal = _ at ht
      exact (ENNReal.toReal_pos_iff.mp (by rw [ht]; positivity)).1
    have H' := H γ hγ hγmax M hM hR x u (u - l).toNat U
      hU.measurableSet.nullMeasurableSet
      (fun w hw ↦ (tilt_cube_margin hlu hy hw).1) hvol
      (fun w hw ↦ (tilt_cube_margin hlu hy hw).2)
    have he (ω : ℤ → ShellField d) :
        freshPairMatrix M x y u l ω - 1 =
          volumeAverageMat U (freshTensor M x u (u - l).toNat ω) := by
      unfold freshPairMatrix
      abel
    simp only [he]
    refine ⟨(H' 1 le_rfl).1, ?_⟩
    intro r hr hrq
    have hg' : ((u - l).toNat : ℝ) ≤ 3 * (J : ℝ) * h := by
      unfold h
      have hgZ := (Int.toNat_of_nonneg (sub_nonneg.2 hlu)).trans_le hg
      exact_mod_cast hgZ
    have hs : γ * ((u - l).toNat : ℝ) ≤ 1 := by
      calc
        _ ≤ γ * (3 * (J : ℝ) * h) := mul_le_mul_of_nonneg_left hg' hγ.le
        _ = 3 * (J : ℝ) * (γ * h) := by ring
        _ ≤ 1 := hphase
    have hroot : Real.sqrt (r * γ * ((u - l).toNat : ℝ)) ≤
        Real.sqrt (6 * (J : ℝ)) * Real.sqrt (q * γ * h) := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ 6 * (J : ℝ))]
      apply Real.sqrt_le_sqrt
      calc
        _ ≤ (2 * q) * γ * (3 * (J : ℝ) * h) := by gcongr
        _ = _ := by ring
    obtain ⟨_, hnorm, hbound⟩ := H' r hr
    refine hnorm.trans (ENNReal.ofReal_le_ofReal (hbound.trans ?_))
    calc
      _ ≤ K * (Real.sqrt (6 * (J : ℝ)) * Real.sqrt (q * γ * h)) * 3 := by
        gcongr
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (3 : ℝ)) hs
      _ = _ := by dsimp only [A]; ring
  have hz : z ∈ cube (0 : Vec d) (m - 2) := by
    rw [Prelim.mem_cube_iff_coord]
    intro i
    have hi := norm_le_pi_norm z i
    have hm := Prelim.latticePoint_margin (show L - 2 ≤ m - 2 by omega) ha
    change 2 * ‖z‖ ≤ _ at hm
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at hi ⊢
    have : 0 < (3 : ℝ) ^ (L - 2) := by positivity
    linarith only [hi, hm, this]
  have hz' : z' ∈ cube z (L - 2) := by
    rw [Prelim.mem_cube_iff_coord]
    intro i
    let v := triadicLatticePoint (d := d) (c - 2) b
    have hi := norm_le_pi_norm v i
    have hm := Prelim.latticePoint_margin (show c - 2 ≤ L - 2 by omega) hb
    change |z i + v i - z i| < _
    rw [add_sub_cancel_left]
    rw [Real.norm_eq_abs] at hi
    have : 0 < (3 : ℝ) ^ (c - 2) := by positivity
    linarith only [hi, hm, this]
  obtain ⟨hT, Hb⟩ := hmatrix z z' L c hcL (by omega) hz'
  obtain ⟨hP, Ha⟩ := hmatrix 0 z m L hLm (by omega) hz
  let s := Real.sqrt (q * γ * h)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs₁ : s ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hqsmall
  have hprod := tilt_fresh_product_bound hT hP hq
  have hPe (ω : ℤ → ShellField d) : 1 + (P ω - 1) = P ω := by abel
  have hprod' : eLpNorm (fun ω ↦ matrixOperatorNorm ((1 + T ω) * P ω - 1))
        (ENNReal.ofReal q) μ ≤
      eLpNorm (fun ω ↦ matrixOperatorNorm (T ω)) (ENNReal.ofReal q) μ +
      eLpNorm (fun ω ↦ matrixOperatorNorm (P ω - 1)) (ENNReal.ofReal q) μ +
      eLpNorm (fun ω ↦ matrixOperatorNorm (T ω)) (ENNReal.ofReal (2 * q)) μ *
      eLpNorm (fun ω ↦ matrixOperatorNorm (P ω - 1)) (ENNReal.ofReal (2 * q)) μ := by
    change eLpNorm (fun ω ↦ matrixOperatorNorm ((1 + T ω) * (1 + (P ω - 1)) - 1))
        (ENNReal.ofReal q) μ ≤ _ at hprod
    simpa only [hPe] using hprod
  have Hq := Hb q hq (by linarith)
  have Hq' := Ha q hq (by linarith)
  have H₂ := Hb (2 * q) (by linarith) le_rfl
  have H₂' := Ha (2 * q) (by linarith) le_rfl
  constructor
  · have ht := add_le_add (add_le_add Hq Hq') (hprod'.trans
        (add_le_add (add_le_add Hq Hq') (mul_le_mul' H₂ H₂')))
    refine ht.trans ?_
    rw [← ENNReal.ofReal_mul (show 0 ≤ A * s by positivity)]
    repeat' rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [mul_nonneg (sq_nonneg A) (mul_nonneg hs (sub_nonneg.2 hs₁))]
  · have hbound : s * p ≤ Real.sqrt q := by
      apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ q * γ * h), Real.sq_sqrt hq0]
      have hu : p ^ 2 * γ * h ≤ 1 := hrange.trans
        (by exact inv_le_one_of_one_le₀ (by linarith))
      nlinarith only [mul_nonneg hq0 (sub_nonneg.2 hu)]
    apply (le_div_iff₀ hp0).2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hbound (by positivity)

end AZCondensed.Slopes
