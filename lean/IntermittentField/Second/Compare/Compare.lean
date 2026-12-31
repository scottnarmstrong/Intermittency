module

public import IntermittentField.Second.Compare.Post
public import IntermittentField.Second.Dirichlet.Proj
public import AnomalousScaling.Prelim.Compare.Comparison
import IntermittentField.Second.Dirichlet.Linear
import IntermittentField.Second.Compare.Norm
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# Lemma 13.1: comparison in the unit cube

`sections/10-second.tex:23-38`. For `A` with symmetric part `ν̄ I` on the unit cube `D` and `g ∈ H^{1/4}(D)`,
the solutions `w = 𝓡_A g` and `w₀ = 𝓡 g` differ by at most `C ℰ(1 + ℰ) ‖g‖_{H^{1/4}(D)}`, where
`ℰ ≥ ℰ_{1/64}(D; A, 1)`: AZ Lemma 5.7(a) with the comparator `σ = 1` and the index `1/8` gives the dual bound
for `∇(w - w₀)`, the energy test bounds `ν̄^{1/2}‖∇w‖`, and `socomp_post_threeQuarter` replaces ABK26 (C.7).
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling SpontaneousStochasticity MatrixChaos
open Algsuperdiff.Section4.Support
open scoped ENNReal Matrix

variable {d : ℕ}

private theorem socomp_arith {C₀ K1 E E1 E8 X N S B : ℝ} (hC₀ : 0 < C₀) (hK1 : 0 < K1)
    (hE : 0 ≤ E) (hE1 : E1 ≤ E) (hE8 : E8 ≤ E) (hE8' : 0 ≤ E8) (hX : 0 ≤ X) (hN : 0 ≤ N)
    (hS : 0 ≤ S) (hSK : S ≤ K1 * N) (hB : B = C₀ * (E1 * X + E8 * (1 + E8) * S))
    (hen : X ^ 2 ≤ N ^ 2 + B * N) :
    B ≤ C₀ * ((C₀ + (1 + C₀ * K1) + 1) + K1) * (E * (1 + E)) * N := by
  set t := E * (1 + E) with ht
  have ht0 : 0 ≤ t := by positivity
  have h8 : E8 * (1 + E8) ≤ t := by rw [ht]; nlinarith
  have hB1 : B ≤ C₀ * (E * X + t * (K1 * N)) := by
    rw [hB]
    refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hE1 hX)
      (mul_le_mul h8 hSK hS ht0)) hC₀.le
  set P := (1 + E) * N with hP
  have hP0 : 0 ≤ P := by positivity
  have hNP : N ≤ P := by rw [hP]; nlinarith
  have hEN : E * N ≤ P := by rw [hP]; nlinarith
  have htN : t * N ^ 2 ≤ P ^ 2 := by rw [ht, hP]; nlinarith [mul_nonneg hE (mul_nonneg hN hN)]
  have hX2 : X ^ 2 ≤ (1 + C₀ * K1) * P ^ 2 + C₀ * P * X := by
    have h1 : B * N ≤ C₀ * (E * N * X + K1 * (t * N ^ 2)) := by
      calc B * N ≤ C₀ * (E * X + t * (K1 * N)) * N := mul_le_mul_of_nonneg_right hB1 hN
        _ = C₀ * (E * N * X + K1 * (t * N ^ 2)) := by ring
    have h2 : C₀ * (E * N * X + K1 * (t * N ^ 2)) ≤ C₀ * (P * X + K1 * P ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hEN hX)
        (mul_le_mul_of_nonneg_left htN hK1.le)) hC₀.le
    have h3 : N ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hN hNP 2
    nlinarith
  set M := 1 + C₀ * K1 with hM
  have hM0 : 0 < M := by positivity
  have hXk : X ≤ (C₀ + M + 1) * P := by
    by_contra hcon
    rw [not_le] at hcon
    have hXpos : 0 < X := lt_of_le_of_lt (by positivity) hcon
    have h4 : (C₀ + M + 1) * P * X < X * X := by nlinarith
    rcases hP0.eq_or_lt with h0 | hPpos
    · rw [← h0] at hX2; nlinarith
    · nlinarith [mul_pos hPpos hXpos]
  have hB2 : B ≤ C₀ * (E * ((C₀ + M + 1) * P) + t * (K1 * N)) :=
    hB1.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hXk hE) le_rfl)
      hC₀.le)
  calc B ≤ _ := hB2
    _ = C₀ * ((C₀ + M + 1) + K1) * t * N := by rw [hP, ht]; ring

/-- The energy test of `w` against itself: `ν̄ ‖∇w‖² ≤ ‖g‖² + T` when `|⨍ ∇(w - w₀)·g| ≤ T`. -/
private theorem socomp_energy [NeZero d] {a : CoeffField d} {ν : ℝ}
    (has : ∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0), symmPart (a x) = ν • (1 : Mat d))
    {g : Vec d → Vec d} (hg : MemVectorL2 (cube (0 : Vec d) 0) g)
    (w w0 : H10Function (cube (0 : Vec d) 0))
    (hw : IsDivFormWeakSolutionOn a (cube (0 : Vec d) 0) w.toH1Function g)
    (hw0 : w0.toH1Function.grad =ᵐ[volume.restrict (cube (0 : Vec d) 0)] shellResponseGrad g)
    {T : ℝ} (hT : |∫ x in cube (0 : Vec d) 0,
      vecDot (w.toH1Function.grad x - w0.toH1Function.grad x) (g x)| ≤ T) :
    ν * ∫ x in cube (0 : Vec d) 0, vecNormSq (w.toH1Function.grad x) ≤
      (∫ x in cube (0 : Vec d) 0, vecNormSq (g x)) + T := by
  have hFw : MemLp w.toH1Function.grad 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    memLp_pi_iff.2 w.toH1Function.gradMemL2
  have hF0 : MemLp w0.toH1Function.grad 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    memLp_pi_iff.2 w0.toH1Function.gradMemL2
  have i1 := hw w
  have i2 : ∫ x in cube (0 : Vec d) 0, vecDot (matVecMul (a x) (w.toH1Function.grad x))
      (w.toH1Function.grad x) = ν * ∫ x in cube (0 : Vec d) 0, vecNormSq (w.toH1Function.grad x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [has] with x hx
    rw [vecDot_comm, ← vecDot_matVecMul_symmPart, hx,
      show matVecMul (ν • (1 : Mat d)) (w.toH1Function.grad x) = ν • w.toH1Function.grad x from
        (Matrix.smul_mulVec ν 1 _).trans (by rw [Matrix.one_mulVec])]
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  have i3 : ∫ x in cube (0 : Vec d) 0, vecDot (g x) (w.toH1Function.grad x) =
      (∫ x in cube (0 : Vec d) 0, vecDot (g x) (w0.toH1Function.grad x)) +
        ∫ x in cube (0 : Vec d) 0,
          vecDot (w.toH1Function.grad x - w0.toH1Function.grad x) (g x) := by
    have hdiff : MemLp (fun x ↦ w.toH1Function.grad x - w0.toH1Function.grad x) 2
        (volume.restrict (cube (0 : Vec d) 0)) := hFw.sub hF0
    rw [← integral_add (sodir_integrable_vecDot hg hF0) (sodir_integrable_vecDot hdiff hg)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl fun i _ => mul_comm (g x i) (w.toH1Function.grad x i)]
    rw [Finset.sum_congr rfl fun i _ => mul_comm (g x i) (w0.toH1Function.grad x i)]
    ring
  have i4 := sodir_proj hg w0
  have i5 : ∫ x in cube (0 : Vec d) 0, vecDot (shellResponseGrad g x) (w0.toH1Function.grad x) =
      ∫ x in cube (0 : Vec d) 0, vecNormSq (shellResponseGrad g x) := by
    refine integral_congr_ae ?_
    filter_upwards [hw0] with x hx
    rw [hx]; rfl
  have i6 := sodir_energy hg
  have i7 := neg_abs_le (∫ x in cube (0 : Vec d) 0,
      vecDot (w.toH1Function.grad x - w0.toH1Function.grad x) (g x))
  linarith

/-- **Lemma 13.1, (e.second.compare).** There is `C = C(d)` such that, for `A` uniformly elliptic on
`D` with symmetric part `ν̄ I`, every `E ≥ ℰ_{1/64}(D; A, 1)`, every `g ∈ H^{1/4}(D; ℝ^d)`, and the
solutions `w = 𝓡_A g ∈ H¹₀(D)` of `-∇·A∇w = ∇·g` and `w₀ = 𝓡 g` (`∇w₀ = ∇𝓡 g` is
`shellResponseGrad g`): `‖w - w₀‖_{H^{3/4}(D)}` (measured through `(w - w₀) e`, `e` a unit vector), the
norm of `∇(w - w₀)` in `(H^{1/4}(D; ℝ^d))^*` (second clause, the pairing of `L²(D)`) and the dual norm
`‖𝟙_D ∇(w - w₀)‖_{H^{-1/4}}` on `ℝ^d` (third clause, tested with `Φ e`) are at most
`C E (1 + E) ‖g‖_{H^{1/4}(D)}`. -/
theorem socomp_compare_threeQuarter (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : CoeffField d, IsUniformlyElliptic (cube (0 : Vec d) 0) a →
      ∀ ν : ℝ, 0 < ν →
      (∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ E : ℝ, homogErrorS (1 / 64) 1 0 0 a 1 ≤ E →
      ∀ g : Vec d → Vec d, MemVectorL2 (cube (0 : Vec d) 0) g →
        fracSeminorm (1 / 4) (cube (0 : Vec d) 0) g ≠ ⊤ →
      ∀ w w0 : H10Function (cube (0 : Vec d) 0),
        IsDivFormWeakSolutionOn a (cube (0 : Vec d) 0) w.toH1Function g →
        w0.toH1Function.grad =ᵐ[volume.restrict (cube (0 : Vec d) 0)] shellResponseGrad g →
      (∀ e : Vec d, e ⬝ᵥ e = 1 →
        fracSeminorm (3 / 4) (cube (0 : Vec d) 0)
          (fun x ↦ (w.toH1Function.toFun x - w0.toH1Function.toFun x) • e) ≠ ⊤ ∧
        fracFullNorm (3 / 4) 0 (cube (0 : Vec d) 0)
          (fun x ↦ (w.toH1Function.toFun x - w0.toH1Function.toFun x) • e) ≤
          C * (E * (1 + E)) * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) g) ∧
      (∀ ψ : Vec d → Vec d, MemVectorL2 (cube (0 : Vec d) 0) ψ →
        fracSeminorm (1 / 4) (cube (0 : Vec d) 0) ψ ≠ ⊤ →
        |∫ x in cube (0 : Vec d) 0,
          vecDot (w.toH1Function.grad x - w0.toH1Function.grad x) (ψ x)| ≤
          C * (E * (1 + E)) * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) g *
            fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) ψ) ∧
      ∀ e : Vec d, e ⬝ᵥ e = 1 →
        sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
          (cube (0 : Vec d) 0).indicator
            (fun y ↦ w.toH1Function.grad y - w0.toH1Function.grad y) (WithLp.ofLp x) ⬝ᵥ
            (testMatrix Φ x *ᵥ e)) ≤
          ENNReal.ofReal (C * (E * (1 + E)) * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) g) := by
  obtain ⟨C₀, hC₀, HC⟩ := exists_compare_laplacian d hd (s := 1 / 8) (by norm_num) le_rfl
  obtain ⟨K1, hK1, H1⟩ := sofrac_fullNorm_mono (d := d) (s := 1 / 8) (s' := 1 / 4) (by norm_num)
    (by norm_num)
  obtain ⟨K, hK, HP⟩ := socomp_post_threeQuarter d
  have hV : rotCube (1 : Mat d) 0 0 = cube (0 : Vec d) 0 := compare_rotCube_one 0 0
  have HC1 := HC 1 (one_mem _) 0 0
  rw [hV] at HC1
  refine ⟨(K + 1) * (C₀ * ((C₀ + (1 + C₀ * K1) + 1) + K1)), by positivity,
    fun a ha ν hν has E hE g hg hfin w w0 hw hw0 => ?_⟩
  have hE0 : 0 ≤ E := (homogErrorS_nonneg (by norm_num) 1 0 0 a 1).trans hE
  have hE1 : homogErrorS (1 / 16) 1 0 0 a 1 ≤ E :=
    (homogErrorS_antitone (by norm_num) (by norm_num) 1 0 0 a 1).trans hE
  have e8 : (1 / 8 / 8 : ℝ) = 1 / 64 := by norm_num
  have hE8 : homogErrorS (1 / 8 / 8) 1 0 0 a 1 ≤ E := by rwa [e8]
  have hE80 : 0 ≤ homogErrorS (1 / 8 / 8) 1 0 0 a 1 := homogErrorS_nonneg (by norm_num) 1 0 0 a 1
  set N := fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) g with hN
  have hN0 : 0 ≤ N := fracFullNorm_nonneg _ _ _ _
  obtain ⟨hfin8, hK8⟩ := H1 g hfin
  set S := (fracSeminorm (1 / 8) (cube (0 : Vec d) 0) g).toReal with hS
  have hS0 : 0 ≤ S := ENNReal.toReal_nonneg
  have hSK : S ≤ K1 * N := by
    refine le_trans ?_ hK8
    unfold fracFullNorm
    have := mul_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (-((1 / 8 : ℝ) * ((0 : ℤ) : ℝ))))
      (Real.sqrt_nonneg (volumeAverage (cube (0 : Vec d) 0) fun y ↦ vecNormSq (g y)))
    linarith
  have hw0' : IsDivFormWeakSolutionOn (fun _ ↦ (1 : ℝ) • (1 : Mat d)) (cube (0 : Vec d) 0)
      w0.toH1Function g := fun φ => by
    have h1 (y : Vec d) : matVecMul ((1 : ℝ) • (1 : Mat d)) y = y := by
      rw [one_smul]; exact Matrix.one_mulVec y
    simp only [h1]
    rw [← sodir_proj hg φ]
    exact integral_congr_ae (by filter_upwards [hw0] with x hx; rw [hx])
  set Y := volumeAverage (cube (0 : Vec d) 0) fun x ↦ vecNormSq (w.toH1Function.grad x) with hY
  have hY0 : 0 ≤ Y := by
    rw [hY, socomp_volumeAverage_cube]
    exact integral_nonneg fun x ↦ by
      simp only [Pi.zero_apply, vecNormSq, vecDot]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hsub : (w - w0).toH1Function = w.toH1Function - w0.toH1Function := rfl
  have hdiff : ∃ w' : H10Function (cube (0 : Vec d) 0), w'.toH1Function.toFun
      =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
        fun x ↦ w.toH1Function.toFun x - w0.toH1Function.toFun x :=
    ⟨w - w0, Filter.Eventually.of_forall fun x ↦ by rw [hsub, H1Function.sub_toFun]⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = C₀ * (homogErrorS (1 / 16) 1 0 0 a 1 * (Real.sqrt ν * Real.sqrt Y) +
      homogErrorS (1 / 8 / 8) 1 0 0 a 1 * (1 + homogErrorS (1 / 8 / 8) 1 0 0 a 1) * S) := ⟨_, rfl⟩
  obtain ⟨hL, hdual⟩ := HC1 a ha ν hν has 1 one_pos g hg hfin8 w.toH1Function w0.toH1Function hw
    hw0' hdiff B (by rw [hB]; simp [hY, hS])
  have hL' : normalizedL2On (cube (0 : Vec d) 0) (fun x ↦ w.toH1Function.toFun x - w0.toH1Function.toFun x)
      ≤ B := by simpa using hL
  have hdual' : ∀ ψ : Vec d → Vec d, MemVectorL2 (cube (0 : Vec d) 0) ψ →
      fracSeminorm (1 / 4) (cube (0 : Vec d) 0) ψ ≠ ⊤ →
      |volumeAverage (cube (0 : Vec d) 0) fun x ↦
        vecDot (w.toH1Function.grad x - w0.toH1Function.grad x) (ψ x)| ≤
        B * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) ψ := fun ψ h1 h2 ↦ by
    simpa using hdual ψ h1 h2
  -- the energy test
  have hgg := hdual' g hg hfin
  rw [socomp_volumeAverage_cube] at hgg
  have hen0 := socomp_energy has hg w w0 hw hw0 hgg
  have hLN : Real.sqrt (volumeAverage (cube (0 : Vec d) 0) fun y ↦ vecNormSq (g y)) ≤ N := by
    rw [hN]
    unfold fracFullNorm
    simp only [Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero, one_mul]
    linarith [ENNReal.toReal_nonneg (a := fracSeminorm (1 / 4) (cube (0 : Vec d) 0) g)]
  have hg0 : 0 ≤ ∫ x in cube (0 : Vec d) 0, vecNormSq (g x) :=
    integral_nonneg fun x ↦ by
      simp only [Pi.zero_apply, vecNormSq, vecDot]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hgN : ∫ x in cube (0 : Vec d) 0, vecNormSq (g x) ≤ N ^ 2 := by
    rw [← socomp_volumeAverage_cube] at hg0 ⊢
    calc volumeAverage (cube (0 : Vec d) 0) (fun x ↦ vecNormSq (g x))
        = Real.sqrt (volumeAverage (cube (0 : Vec d) 0) fun y ↦ vecNormSq (g y)) ^ 2 :=
          (Real.sq_sqrt hg0).symm
      _ ≤ N ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hLN 2
  have hen : (Real.sqrt ν * Real.sqrt Y) ^ 2 ≤ N ^ 2 + B * N := by
    rw [mul_pow, Real.sq_sqrt hν.le, Real.sq_sqrt hY0, hY, socomp_volumeAverage_cube]
    linarith
  have hBB := socomp_arith hC₀ hK1 hE0 hE1 hE8 hE80 (by positivity) hN0 hS0 hSK hB hen
  have hB'0 : 0 ≤ C₀ * ((C₀ + (1 + C₀ * K1) + 1) + K1) * (E * (1 + E)) * N := by positivity
  have hfn : (w - w0).toH1Function.toFun = fun x ↦ w.toH1Function.toFun x - w0.toH1Function.toFun x := by
    rw [hsub, H1Function.sub_toFun]
  have hgr : (w - w0).toH1Function.grad = fun x ↦ w.toH1Function.grad x - w0.toH1Function.grad x := by
    rw [hsub, H1Function.sub_grad]
  obtain ⟨H2, H3⟩ := HP (w - w0) _ hB'0
    (by rw [socomp_norm_toScalarL2, hfn]; exact hL'.trans hBB)
    (fun ψ h1 h2 ↦ by
      rw [hgr]; exact (hdual' ψ h1 h2).trans
        (mul_le_mul_of_nonneg_right hBB (fracFullNorm_nonneg _ _ _ _)))
  rw [hfn] at H2
  rw [hgr] at H3
  set M := C₀ * ((C₀ + (1 + C₀ * K1) + 1) + K1) with hM
  have hM0 : 0 ≤ M * (E * (1 + E)) * N := hB'0
  have hKM : K * (M * (E * (1 + E)) * N) ≤ (K + 1) * M * (E * (1 + E)) * N := by nlinarith
  have h1M : M * (E * (1 + E)) * N ≤ (K + 1) * M * (E * (1 + E)) * N := by
    nlinarith [mul_nonneg hK.le hM0]
  refine ⟨fun e he => ⟨(H2 e he).1, (H2 e he).2.trans hKM⟩, fun ψ h1 h2 => ?_,
    fun e he => (H3 e he).trans (ENNReal.ofReal_le_ofReal hKM)⟩
  rw [← socomp_volumeAverage_cube]
  exact (hdual' ψ h1 h2).trans
    (mul_le_mul_of_nonneg_right (hBB.trans h1M) (fracFullNorm_nonneg _ _ _ _))

/-- **Lemma 13.1, (e.second.compare).** There is `C = C(d)` such that, for `A` uniformly elliptic on
`D` with symmetric part `ν̄ I`, every `E ≥ ℰ_{1/64}(D; A, 1)`, every `g ∈ H^{1/4}(D; ℝ^d)`, and the
solutions `w = 𝓡_A g ∈ H¹₀(D)` of `-∇·A∇w = ∇·g` and `w₀ = 𝓡 g` (`∇w₀ = ∇𝓡 g` is
`shellResponseGrad g`): `‖w - w₀‖_{H^{1/4}(D)}` (measured through `(w - w₀) e`, `e` a unit vector) and
the dual norm `‖𝟙_D ∇(w - w₀)‖_{H^{-1/4}}` (tested with `Φ e`) are at most
`C E (1 + E) ‖g‖_{H^{1/4}(D)}`. The `H^{3/4}` norm of the paper is weakened to `H^{1/4}`, the only
one used afterwards; the printed bound is `socomp_compare_threeQuarter`. -/
theorem socomp_compare (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : CoeffField d, IsUniformlyElliptic (cube (0 : Vec d) 0) a →
      ∀ ν : ℝ, 0 < ν →
      (∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ E : ℝ, homogErrorS (1 / 64) 1 0 0 a 1 ≤ E →
      ∀ g : Vec d → Vec d, MemVectorL2 (cube (0 : Vec d) 0) g →
        fracSeminorm (1 / 4) (cube (0 : Vec d) 0) g ≠ ⊤ →
      ∀ w w0 : H10Function (cube (0 : Vec d) 0),
        IsDivFormWeakSolutionOn a (cube (0 : Vec d) 0) w.toH1Function g →
        w0.toH1Function.grad =ᵐ[volume.restrict (cube (0 : Vec d) 0)] shellResponseGrad g →
      (∀ e : Vec d, e ⬝ᵥ e = 1 →
        fracSeminorm (1 / 4) (cube (0 : Vec d) 0)
          (fun x ↦ (w.toH1Function.toFun x - w0.toH1Function.toFun x) • e) ≠ ⊤ ∧
        fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0)
          (fun x ↦ (w.toH1Function.toFun x - w0.toH1Function.toFun x) • e) ≤
          C * (E * (1 + E)) * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) g) ∧
      ∀ e : Vec d, e ⬝ᵥ e = 1 →
        sobolevNegNorm (1 / 4) (fun Φ ↦ ∫ x : EuclideanSpace ℝ (Fin d),
          (cube (0 : Vec d) 0).indicator
            (fun y ↦ w.toH1Function.grad y - w0.toH1Function.grad y) (WithLp.ofLp x) ⬝ᵥ
            (testMatrix Φ x *ᵥ e)) ≤
          ENNReal.ofReal (C * (E * (1 + E)) * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) g) := by
  obtain ⟨C, hC, H⟩ := socomp_compare_threeQuarter d hd
  obtain ⟨K, hK, HK⟩ := sofrac_fullNorm_mono (d := d) (s := 1 / 4) (s' := 3 / 4) (by norm_num)
    (by norm_num)
  refine ⟨K * C + C, by positivity, fun a ha ν hν has E hE g hg hfin w w0 hw hw0 => ?_⟩
  obtain ⟨h1, -, h2⟩ := H a ha ν hν has E hE g hg hfin w w0 hw hw0
  have hE0 : 0 ≤ E := (homogErrorS_nonneg (by norm_num) 1 0 0 a 1).trans hE
  have hN0 : 0 ≤ fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) g := fracFullNorm_nonneg _ _ _ _
  have hX : 0 ≤ E * (1 + E) * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) g := by positivity
  have hCX := mul_nonneg hC.le hX
  have hKCX := mul_nonneg hK.le hCX
  refine ⟨fun e he => ?_, fun e he => (h2 e he).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  obtain ⟨h3, h4⟩ := h1 e he
  obtain ⟨h5, h6⟩ := HK _ h3
  exact ⟨h5, h6.trans (by linarith [mul_le_mul_of_nonneg_left h4 hK.le])⟩

end IntermittentField
