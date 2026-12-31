module

public import IntermittentField.Second.Pathwise.Skew
public import IntermittentField.Second.Pathwise.Dual
import MatrixChaos.Common.Sobolev.Basic.Dual
import IntermittentField.Inviscid.Negative.Cells
import IntermittentField.Second.Dirichlet.Linear

/-!
# Step 2: the mixed difference (e.second.pathwise)

`sections/10-second.tex:50-52`. With `z = ¼(z₀₀ - z₀₁ - z₁₀ + z₁₁)`, `z = 𝓡_{A₀₀} g`,
`g = ½((z₁₀ - z₁₁) ∇·T₀ + (z₀₁ - z₁₁) ∇·T₁)` (`sopath_step_mixed`), and `g_* = r₁ ∇·T₀ + r₀ ∇·T₁` with
`r_i = 𝓡(T_i e)`. By Step 1, `g - g_*` is `O(Θ² ℰ(1+ℰ)³)` in `H^{1/4}`, `g` is `O(Θ²(1+ℰ)⁴)`, and
`∇𝓡 g_* = ∇𝓡(T₀ ∇r₁ + T₁ ∇r₀)` by the skew identity. Then `∇z - ∇𝓡 g_*` is `∇(𝓡_A - 𝓡)g + ∇𝓡(g - g_*)`.
-/

public section

namespace IntermittentField

open MeasureTheory Homogenization AnomalousScaling Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support MatrixChaos
open scoped Matrix Matrix.Norms.Elementwise ENNReal

variable {d : ℕ}

/-- `|Te|, |∇·T| ≤ Θ` and both are `Θ`-Lipschitz on `D` (`Θ ≥ ‖T‖_{C²}`-type bounds). -/
@[expose] def sopathBdd (T : Vec d → Mat d) (e : Vec d) (Θ : ℝ) : Prop :=
  (∀ x ∈ cube (0 : Vec d) 0, vecNorm (T x *ᵥ e) ≤ Θ) ∧
  (∀ x ∈ cube (0 : Vec d) 0, ∀ y ∈ cube (0 : Vec d) 0,
    vecNorm (T x *ᵥ e - T y *ᵥ e) ≤ Θ * vecNorm (x - y)) ∧
  (∀ x ∈ cube (0 : Vec d) 0, vecNorm (sopathDiv T x) ≤ Θ) ∧
  (∀ x ∈ cube (0 : Vec d) 0, ∀ y ∈ cube (0 : Vec d) 0,
    vecNorm (sopathDiv T x - sopathDiv T y) ≤ Θ * vecNorm (x - y))

/-- A pointwise bound `|F| ≤ B` on the unit cube bounds the `L²(D)` norm by `B`. -/
theorem sopath_sqrt_le_bound {F : Vec d → Vec d} {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ x ∈ cube (0 : Vec d) 0, vecNorm (F x) ≤ B) :
    Real.sqrt (∫ x in cube (0 : Vec d) 0, vecNormSq (F x)) ≤ B := by
  have h1 : ∫ x in cube (0 : Vec d) 0, B ^ 2 = B ^ 2 := by
    simp [Measure.real, sofrac_volume_cube]
  have h2 : ∫ x in cube (0 : Vec d) 0, vecNormSq (F x) ≤ ∫ x in cube (0 : Vec d) 0, B ^ 2 := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦ vecNormSq_nonneg _)
      (integrable_const _) ((ae_restrict_iff' ivneg_measurableSet_cube).2
        (Filter.Eventually.of_forall fun x hx ↦ ?_))
    show vecNormSq (F x) ≤ B ^ 2
    rw [← vecNorm_sq_eq_vecNormSq]
    exact pow_le_pow_left₀ (vecNorm_nonneg _) (hF x hx) 2
  rw [h1] at h2
  calc Real.sqrt _ ≤ Real.sqrt (B ^ 2) := Real.sqrt_le_sqrt h2
    _ = B := Real.sqrt_sq hB

/-- **Step 2** (`sections/10-second.tex:50-52`). The four cell problems with `A₀₀ = A₀₁ + 2T₁ = A₁₀ + 2T₀`,
`A₀₁ = A₁₁ + 2T₀`, `A₁₀ = A₁₁ + 2T₁` satisfy `‖∇z - ∇𝓡 g_*‖_{(H^{1/4})^*} ≤ C Θ² ℰ(1+ℰ)⁵`, where
`z = ¼(z₀₀ - z₀₁ - z₁₀ + z₁₁)` and `∇𝓡 g_* = ∇𝓡(T₀ ∇𝓡(T₁e) + T₁ ∇𝓡(T₀e))`; `C = C(d)`. -/
theorem sopath_mixed (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A00 A01 A10 A11 T0 T1 : Vec d → Mat d),
      IsUniformlyElliptic (cube (0 : Vec d) 0) A00 → IsUniformlyElliptic (cube (0 : Vec d) 0) A01 →
      IsUniformlyElliptic (cube (0 : Vec d) 0) A10 → IsUniformlyElliptic (cube (0 : Vec d) 0) A11 →
      ∀ ν : ℝ, 0 < ν →
      (∀ x, symmPart (A00 x) = ν • (1 : Mat d)) → (∀ x, symmPart (A01 x) = ν • (1 : Mat d)) →
      (∀ x, symmPart (A10 x) = ν • (1 : Mat d)) → (∀ x, symmPart (A11 x) = ν • (1 : Mat d)) →
      ∀ E Θ : ℝ, homogErrorS (1 / 64) 1 0 0 A00 1 ≤ E → homogErrorS (1 / 64) 1 0 0 A01 1 ≤ E →
      homogErrorS (1 / 64) 1 0 0 A10 1 ≤ E → homogErrorS (1 / 64) 1 0 0 A11 1 ≤ E → 0 ≤ Θ →
      (∀ x, A00 x = A01 x + (2 : ℝ) • T1 x) → (∀ x, A00 x = A10 x + (2 : ℝ) • T0 x) →
      (∀ x, A01 x = A11 x + (2 : ℝ) • T0 x) → (∀ x, A10 x = A11 x + (2 : ℝ) • T1 x) →
      ContDiff ℝ 2 T0 → ContDiff ℝ 2 T1 → (∀ x, (T0 x).transpose = -T0 x) →
      (∀ x, (T1 x).transpose = -T1 x) → ∀ e : Vec d, e ⬝ᵥ e = 1 →
      sopathBdd T0 e Θ → sopathBdd T1 e Θ →
      ∀ z00 z01 z10 z11 : H10Function (cube (0 : Vec d) 0),
      (∀ φ : H10Function (cube (0 : Vec d) 0),
        ∫ y in cube (0 : Vec d) 0, vecDot (matVecMul (A00 y) (e + z00.grad y)) (φ.grad y) = 0) →
      (∀ φ : H10Function (cube (0 : Vec d) 0),
        ∫ y in cube (0 : Vec d) 0, vecDot (matVecMul (A01 y) (e + z01.grad y)) (φ.grad y) = 0) →
      (∀ φ : H10Function (cube (0 : Vec d) 0),
        ∫ y in cube (0 : Vec d) 0, vecDot (matVecMul (A10 y) (e + z10.grad y)) (φ.grad y) = 0) →
      (∀ φ : H10Function (cube (0 : Vec d) 0),
        ∫ y in cube (0 : Vec d) 0, vecDot (matVecMul (A11 y) (e + z11.grad y)) (φ.grad y) = 0) →
      sobolevNegNorm (1 / 4) (sopathFunctional (fun y ↦
        (1 / 4 : ℝ) • ((z00.grad y - z01.grad y) - (z10.grad y - z11.grad y)) -
          shellResponseGrad (fun x ↦ T0 x *ᵥ shellResponseGrad (fun y ↦ T1 y *ᵥ e) x +
            T1 x *ᵥ shellResponseGrad (fun y ↦ T0 y *ᵥ e) x) y) e) ≤
        ENNReal.ofReal (C * (Θ ^ 2 * (E * (1 + E) ^ 5))) := by
  obtain ⟨C1, hC1, H1⟩ := sopath_first d hd
  obtain ⟨Cc, hCc, Hc⟩ := socomp_compare d hd
  obtain ⟨K1, hK1, HM⟩ := sofrac_mul_le (d := d) (s := 1 / 4) (by norm_num)
  obtain ⟨KR, hKR, HR⟩ := sopath_R_frac d
  refine ⟨8 * Cc * K1 * (C1 + 2 * KR) + 4 * K1 * C1 + 1, by positivity,
    fun A00 A01 A10 A11 T0 T1 hU00 hU01 hU10 hU11 ν hν hs00 hs01 hs10 hs11 E Θ hE00 hE01 hE10 hE11
      hΘ h01 h10 h01' h10' hT0 hT1 hk0 hk1 e he hB0 hB1 z00 z01 z10 z11 hz00 hz01 hz10 hz11 ↦ ?_⟩
  obtain ⟨hM0, hL0, hM1, hL1⟩ := hB0
  obtain ⟨hN0, hP0, hN1, hP1⟩ := hB1
  have hE0 : 0 ≤ E := (homogErrorS_nonneg (by norm_num) 1 0 0 A11 1).trans hE11
  -- Step 1 for `T₀` and `T₁`
  obtain ⟨hf0s, hf0n⟩ := H1 A11 A01 T0 hU11 hU01 ν hν hs11 hs01 E Θ hE11 hE01 hΘ h01' hT0 hk0 e he
    hM0 hL0 hM1 hL1 z11 z01 hz11 hz01
  obtain ⟨hf1s, hf1n⟩ := H1 A11 A10 T1 hU11 hU10 ν hν hs11 hs10 E Θ hE11 hE10 hΘ h10' hT1 hk1 e he
    hN0 hP0 hN1 hP1 z11 z10 hz11 hz10
  -- the scalar functions
  obtain ⟨R0, hR0⟩ : ∃ R0 : Vec d → ℝ, R0 = sodirR (fun y ↦ (2 : ℝ) • (T0 y *ᵥ e)) := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ R1 : Vec d → ℝ, R1 = sodirR (fun y ↦ (2 : ℝ) • (T1 y *ᵥ e)) := ⟨_, rfl⟩
  rw [← hR0] at hf0s hf0n
  rw [← hR1] at hf1s hf1n
  obtain ⟨h0, hh0⟩ : ∃ h0 : Vec d → ℝ,
      ∀ x, h0 x = z01.toH1Function.toFun x - z11.toH1Function.toFun x := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨h1, hh1⟩ : ∃ h1 : Vec d → ℝ,
      ∀ x, h1 x = z10.toH1Function.toFun x - z11.toH1Function.toFun x := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨dd0, hdd0⟩ : ∃ dd0 : Vec d → ℝ, ∀ x, dd0 x = h0 x - R0 x := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨dd1, hdd1⟩ : ∃ dd1 : Vec d → ℝ, ∀ x, dd1 x = h1 x - R1 x := ⟨_, fun _ ↦ rfl⟩
  have hfun0 : (fun x ↦ dd0 x • e) = fun x ↦
      (z01.toH1Function.toFun x - z11.toH1Function.toFun x - R0 x) • e :=
    funext fun x ↦ by rw [hdd0, hh0]
  have hfun1 : (fun x ↦ dd1 x • e) = fun x ↦
      (z10.toH1Function.toFun x - z11.toH1Function.toFun x - R1 x) • e :=
    funext fun x ↦ by rw [hdd1, hh1]
  rw [← hfun0] at hf0s hf0n
  rw [← hfun1] at hf1s hf1n
  have hh0L : MemLp h0 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (z01.toH1Function.memL2.sub z11.toH1Function.memL2).ae_eq
      (Filter.Eventually.of_forall fun x ↦ (hh0 x).symm)
  have hh1L : MemLp h1 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (z10.toH1Function.memL2.sub z11.toH1Function.memL2).ae_eq
      (Filter.Eventually.of_forall fun x ↦ (hh1 x).symm)
  have hTe0 : MemLp (fun y ↦ (2 : ℝ) • (T0 y *ᵥ e)) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (sodir_memLp_of_continuous (hT0.continuous.matrix_mulVec continuous_const)).const_smul (2 : ℝ)
  have hTe1 : MemLp (fun y ↦ (2 : ℝ) • (T1 y *ᵥ e)) 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (sodir_memLp_of_continuous (hT1.continuous.matrix_mulVec continuous_const)).const_smul (2 : ℝ)
  have hR0L : MemLp R0 2 (volume.restrict (cube (0 : Vec d) 0)) := hR0 ▸ sopath_memLp_R _
  have hR1L : MemLp R1 2 (volume.restrict (cube (0 : Vec d) 0)) := hR1 ▸ sopath_memLp_R _
  have hdd0L : MemLp dd0 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (hh0L.sub hR0L).ae_eq (Filter.Eventually.of_forall fun x ↦ (hdd0 x).symm)
  have hdd1L : MemLp dd1 2 (volume.restrict (cube (0 : Vec d) 0)) :=
    (hh1L.sub hR1L).ae_eq (Filter.Eventually.of_forall fun x ↦ (hdd1 x).symm)
  -- `‖R_i e‖ ≤ 2 KR Θ`
  have hG0 := sopath_sqrt_le_bound (F := fun y ↦ (2 : ℝ) • (T0 y *ᵥ e)) (by positivity : 0 ≤ 2 * Θ)
    (fun x hx ↦ by rw [sopath_vecNorm_smul, abs_of_pos two_pos]; linarith [hM0 x hx])
  have hG1 := sopath_sqrt_le_bound (F := fun y ↦ (2 : ℝ) • (T1 y *ᵥ e)) (by positivity : 0 ≤ 2 * Θ)
    (fun x hx ↦ by rw [sopath_vecNorm_smul, abs_of_pos two_pos]; linarith [hN0 x hx])
  obtain ⟨hR0s, hR0n⟩ := HR _ hTe0 e he
  obtain ⟨hR1s, hR1n⟩ := HR _ hTe1 e he
  rw [← hR0] at hR0s hR0n
  rw [← hR1] at hR1s hR1n
  have hR0n' := hR0n.trans (mul_le_mul_of_nonneg_left hG0 hKR.le)
  have hR1n' := hR1n.trans (mul_le_mul_of_nonneg_left hG1 hKR.le)
  -- `h_i e = dd_i e + R_i e`
  have hs0 := sopath_fullNorm_add_le (s := 1 / 4) (sopath_memLp_smul hdd0L continuous_const)
    (sopath_memLp_smul hR0L continuous_const) hf0s hR0s
  have hs1 := sopath_fullNorm_add_le (s := 1 / 4) (sopath_memLp_smul hdd1L continuous_const)
    (sopath_memLp_smul hR1L continuous_const) hf1s hR1s
  have hsp0 : (fun x ↦ dd0 x • e + R0 x • e) = fun x ↦ h0 x • e :=
    funext fun x ↦ by rw [← add_smul, hdd0]; congr 1; ring
  have hsp1 : (fun x ↦ dd1 x • e + R1 x • e) = fun x ↦ h1 x • e :=
    funext fun x ↦ by rw [← add_smul, hdd1]; congr 1; ring
  rw [hsp0] at hs0
  rw [hsp1] at hs1
  -- the forcing `g` and its `H^{1/4}` norm
  have hb0 : Continuous fun y ↦ (1 / 2 : ℝ) • sopathDiv T0 y :=
    (continuous_const_smul (1 / 2 : ℝ)).comp (sopath_div_continuous hT0)
  have hb1 : Continuous fun y ↦ (1 / 2 : ℝ) • sopathDiv T1 y :=
    (continuous_const_smul (1 / 2 : ℝ)).comp (sopath_div_continuous hT1)
  have hbM0 : ∀ x ∈ cube (0 : Vec d) 0, vecNorm ((1 / 2 : ℝ) • sopathDiv T0 x) ≤ Θ / 2 :=
    fun x hx ↦ by
      rw [sopath_vecNorm_smul, abs_of_pos (by norm_num)]; linarith [hM1 x hx]
  have hbM1 : ∀ x ∈ cube (0 : Vec d) 0, vecNorm ((1 / 2 : ℝ) • sopathDiv T1 x) ≤ Θ / 2 :=
    fun x hx ↦ by
      rw [sopath_vecNorm_smul, abs_of_pos (by norm_num)]; linarith [hN1 x hx]
  have hbL0 : ∀ x ∈ cube (0 : Vec d) 0, ∀ y ∈ cube (0 : Vec d) 0,
      vecNorm ((1 / 2 : ℝ) • sopathDiv T0 x - (1 / 2 : ℝ) • sopathDiv T0 y) ≤
        Θ / 2 * vecNorm (x - y) := fun x hx y hy ↦ by
    rw [← smul_sub, sopath_vecNorm_smul, abs_of_pos (by norm_num)]; linarith [hL1 x hx y hy]
  have hbL1 : ∀ x ∈ cube (0 : Vec d) 0, ∀ y ∈ cube (0 : Vec d) 0,
      vecNorm ((1 / 2 : ℝ) • sopathDiv T1 x - (1 / 2 : ℝ) • sopathDiv T1 y) ≤
        Θ / 2 * vecNorm (x - y) := fun x hx y hy ↦ by
    rw [← smul_sub, sopath_vecNorm_smul, abs_of_pos (by norm_num)]; linarith [hP1 x hx y hy]
  have hΘ2 : 0 ≤ Θ / 2 := by positivity
  have hKΘ : K1 * (Θ / 2 + Θ / 2) = K1 * Θ := by ring
  -- `‖Pa‖, ‖Pb‖`: `g = Pa + Pb`
  obtain ⟨hPas, hPan⟩ := HM h1 (fun y ↦ (1 / 2 : ℝ) • sopathDiv T0 y) e (Θ / 2) (Θ / 2) he hΘ2
    hΘ2 hh1L hbM0 hbL0 hs1.1
  obtain ⟨hPbs, hPbn⟩ := HM h0 (fun y ↦ (1 / 2 : ℝ) • sopathDiv T1 y) e (Θ / 2) (Θ / 2) he hΘ2
    hΘ2 hh0L hbM1 hbL1 hs0.1
  obtain ⟨hQas, hQan⟩ := HM dd1 (fun y ↦ (1 / 2 : ℝ) • sopathDiv T0 y) e (Θ / 2) (Θ / 2) he hΘ2
    hΘ2 hdd1L hbM0 hbL0 hf1s
  obtain ⟨hQbs, hQbn⟩ := HM dd0 (fun y ↦ (1 / 2 : ℝ) • sopathDiv T1 y) e (Θ / 2) (Θ / 2) he hΘ2
    hΘ2 hdd0L hbM1 hbL1 hf0s
  rw [hKΘ] at hPan hPbn hQan hQbn
  have hPaL := sopath_memLp_smul hh1L hb0
  have hPbL := sopath_memLp_smul hh0L hb1
  have hQaL := sopath_memLp_smul hdd1L hb0
  have hQbL := sopath_memLp_smul hdd0L hb1
  obtain ⟨hgs, hgn⟩ := sopath_fullNorm_add_le hPaL hPbL hPas hPbs
  obtain ⟨hDs, hDn⟩ := sopath_fullNorm_add_le hQaL hQbL hQas hQbs
  obtain ⟨g, hg⟩ : ∃ g : Vec d → Vec d, g = fun y ↦ (1 / 2 : ℝ) • ((z10.toH1Function.toFun y -
      z11.toH1Function.toFun y) • sopathDiv T0 y + (z01.toH1Function.toFun y -
      z11.toH1Function.toFun y) • sopathDiv T1 y) := ⟨_, rfl⟩
  have hg' : g = fun y ↦ h1 y • ((1 / 2 : ℝ) • sopathDiv T0 y) +
      h0 y • ((1 / 2 : ℝ) • sopathDiv T1 y) := by
    rw [hg]; funext y; rw [hh0, hh1]; module
  rw [← hg'] at hgs hgn
  have hgL : MemLp g 2 (volume.restrict (cube (0 : Vec d) 0)) := by
    rw [hg']; exact hPaL.add hPbL
  -- the comparison
  have hmix := sopath_step_mixed hU11.1 hT0 hT1 hk0 hk1 h01 h10 h01' h10' e hz00 hz01 hz10 hz11
  rw [← hg] at hmix
  obtain ⟨w0, hw0f, hw0g⟩ := sodir_h10 g
  have hc := (Hc A00 hU00 ν hν (Filter.Eventually.of_forall hs00) E hE00 g hgL hgs
    ((1 / 4 : ℝ) • ((z00 - z01) - (z10 - z11))) w0 hmix hw0g).2 e he
  -- `∇𝓡 g_*` through the skew identity
  obtain ⟨Gt, hGt⟩ : ∃ Gt : Vec d → Vec d, Gt = fun y ↦ R1 y • ((1 / 2 : ℝ) • sopathDiv T0 y) +
      R0 y • ((1 / 2 : ℝ) • sopathDiv T1 y) := ⟨_, rfl⟩
  obtain ⟨Dg, hDg⟩ : ∃ Dg : Vec d → Vec d, Dg = fun y ↦ dd1 y • ((1 / 2 : ℝ) • sopathDiv T0 y) +
      dd0 y • ((1 / 2 : ℝ) • sopathDiv T1 y) := ⟨_, rfl⟩
  have hRaL := sopath_memLp_smul hR1L hb0
  have hRbL := sopath_memLp_smul hR0L hb1
  have hGtL : MemLp Gt 2 (volume.restrict (cube (0 : Vec d) 0)) := by
    rw [hGt]; exact hRaL.add hRbL
  have hDgL : MemLp Dg 2 (volume.restrict (cube (0 : Vec d) 0)) := by
    rw [hDg]; exact hQaL.add hQbL
  rw [← hDg] at hDs hDn
  have hgsplit : g = fun y ↦ Gt y + Dg y := by
    rw [hg', hGt, hDg]; funext y; simp only [hdd0, hdd1]; module
  have hsrgG : shellResponseGrad g =ᵐ[volume.restrict (cube (0 : Vec d) 0)]
      fun y ↦ shellResponseGrad Gt y + shellResponseGrad Dg y := by
    rw [hgsplit]; exact sodir_add hGtL hDgL
  have hρ0 := sodir_memLp_grad (fun y ↦ T0 y *ᵥ e)
  have hρ1 := sodir_memLp_grad (fun y ↦ T1 y *ᵥ e)
  have hX0L := sopath_memLp_mulVec hT0 hρ1
  have hX1L := sopath_memLp_mulVec hT1 hρ0
  have hsrgGs := sodir_add hX0L hX1L
  have hQa : shellResponseGrad (fun y ↦ R1 y • ((1 / 2 : ℝ) • sopathDiv T0 y)) =ᵐ[
      volume.restrict (cube (0 : Vec d) 0)] fun y ↦ shellResponseGrad
        (fun x ↦ T0 x *ᵥ shellResponseGrad (fun y ↦ T1 y *ᵥ e) x) y := by
    have e1 : (fun y ↦ R1 y • ((1 / 2 : ℝ) • sopathDiv T0 y)) =
        fun y ↦ (1 / 2 : ℝ) • (R1 y • sopathDiv T0 y) := funext fun y ↦ smul_comm _ _ _
    rw [e1]
    have s1 := sodir_smul (1 / 2 : ℝ) (sopath_memLp_mul_div hT0 hR1L)
    have s2 := sopath_skew_R hT0 hk0 hT1 e
    rw [← hR1] at s2
    filter_upwards [s1, s2] with y a b
    rw [a, b, smul_smul]; norm_num
  have hQb : shellResponseGrad (fun y ↦ R0 y • ((1 / 2 : ℝ) • sopathDiv T1 y)) =ᵐ[
      volume.restrict (cube (0 : Vec d) 0)] fun y ↦ shellResponseGrad
        (fun x ↦ T1 x *ᵥ shellResponseGrad (fun y ↦ T0 y *ᵥ e) x) y := by
    have e1 : (fun y ↦ R0 y • ((1 / 2 : ℝ) • sopathDiv T1 y)) =
        fun y ↦ (1 / 2 : ℝ) • (R0 y • sopathDiv T1 y) := funext fun y ↦ smul_comm _ _ _
    rw [e1]
    have s1 := sodir_smul (1 / 2 : ℝ) (sopath_memLp_mul_div hT1 hR0L)
    have s2 := sopath_skew_R hT1 hk1 hT0 e
    rw [← hR0] at s2
    filter_upwards [s1, s2] with y a b
    rw [a, b, smul_smul]; norm_num
  have hsrgGt : shellResponseGrad Gt =ᵐ[volume.restrict (cube (0 : Vec d) 0)] fun y ↦
      shellResponseGrad (fun x ↦ T0 x *ᵥ shellResponseGrad (fun y ↦ T1 y *ᵥ e) x +
        T1 x *ᵥ shellResponseGrad (fun y ↦ T0 y *ᵥ e) x) y := by
    have hadd := sodir_add hRaL hRbL
    rw [hGt]
    filter_upwards [hadd, hQa, hQb, hsrgGs] with y a b c d'
    rw [a, b, c, d']
  have hrem : (fun y ↦ w0.toH1Function.grad y - shellResponseGrad (fun x ↦
      T0 x *ᵥ shellResponseGrad (fun y ↦ T1 y *ᵥ e) x +
        T1 x *ᵥ shellResponseGrad (fun y ↦ T0 y *ᵥ e) x) y) =ᵐ[
      volume.restrict (cube (0 : Vec d) 0)] shellResponseGrad Dg := by
    filter_upwards [hw0g, hsrgG, hsrgGt] with y a b c
    rw [a, b, c]; abel
  -- the two dual bounds
  have hu0 : 0 ≤ 1 + E := by linarith
  have hu1 : 1 ≤ (1 + E) ^ 4 := one_le_pow₀ (by linarith)
  have hEu : E * (1 + E) ^ 3 ≤ (1 + E) ^ 4 :=
    (mul_le_mul_of_nonneg_right (by linarith : E ≤ 1 + E) (by positivity)).trans_eq (by ring)
  have hnorm : ∀ {a : ℝ}, a ≤ 2 * (C1 * (Θ * (E * (1 + E) ^ 3)) + KR * (2 * Θ)) →
      a ≤ 2 * (C1 + 2 * KR) * Θ * (1 + E) ^ 4 := fun {a} h ↦ by
    have t1 : C1 * (Θ * (E * (1 + E) ^ 3)) ≤ C1 * (Θ * (1 + E) ^ 4) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEu hΘ) hC1.le
    have t2 : KR * (2 * Θ) ≤ KR * (2 * Θ * (1 + E) ^ 4) := mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by positivity) hu1) hKR.le
    linarith
  have hn0 := hnorm (hs0.2.trans (by linarith [hf0n, hR0n']))
  have hn1 := hnorm (hs1.2.trans (by linarith [hf1n, hR1n']))
  have hKΘ0 : 0 ≤ K1 * Θ := by positivity
  have hP : 0 ≤ Θ ^ 2 * (E * (1 + E) ^ 5) := by positivity
  have hgb : fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) g ≤
      4 * K1 * Θ * (2 * (C1 + 2 * KR) * Θ * (1 + E) ^ 4) := by
    have q1 := hPan.trans (mul_le_mul_of_nonneg_left hn1 hKΘ0)
    have q2 := hPbn.trans (mul_le_mul_of_nonneg_left hn0 hKΘ0)
    linarith
  have ha : Cc * (E * (1 + E)) * fracFullNorm (1 / 4) 0 (cube (0 : Vec d) 0) g ≤
      8 * Cc * K1 * (C1 + 2 * KR) * (Θ ^ 2 * (E * (1 + E) ^ 5)) :=
    calc _ ≤ Cc * (E * (1 + E)) * (4 * K1 * Θ * (2 * (C1 + 2 * KR) * Θ * (1 + E) ^ 4)) :=
          mul_le_mul_of_nonneg_left hgb (by positivity)
      _ = _ := by ring
  have hu35 : (1 + E) ^ 3 ≤ (1 + E) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hb : sobolevNegNorm (1 / 4) (sopathFunctional (fun y ↦ w0.toH1Function.grad y -
      shellResponseGrad (fun x ↦ T0 x *ᵥ shellResponseGrad (fun y ↦ T1 y *ᵥ e) x +
        T1 x *ᵥ shellResponseGrad (fun y ↦ T0 y *ᵥ e) x) y) e) ≤
      ENNReal.ofReal (4 * K1 * C1 * (Θ ^ 2 * (E * (1 + E) ^ 5))) := by
    rw [sopath_functional_congr hrem e]
    refine (sopath_negNorm_le (sodir_memLp_grad Dg) he).trans (ENNReal.ofReal_le_ofReal ?_)
    refine (Real.sqrt_le_sqrt (sodir_energy hDgL)).trans ((sopath_sqrt_le_fullNorm (1 / 4) Dg).trans ?_)
    have q1 := hQan.trans (mul_le_mul_of_nonneg_left hf1n hKΘ0)
    have q2 := hQbn.trans (mul_le_mul_of_nonneg_left hf0n hKΘ0)
    have t := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu35 hE0)
      (by positivity : 0 ≤ K1 * C1 * Θ ^ 2)
    linarith
  -- assembly
  obtain ⟨w, hw⟩ : ∃ w : H10Function (cube (0 : Vec d) 0),
      w = (1 / 4 : ℝ) • ((z00 - z01) - (z10 - z11)) := ⟨_, rfl⟩
  rw [← hw] at hc
  have hwg : ∀ y, w.toH1Function.grad y = (1 / 4 : ℝ) • ((z00.grad y - z01.grad y) -
      (z10.grad y - z11.grad y)) := fun y ↦ by
    have e1 : w.toH1Function = (1 / 4 : ℝ) • ((z00.toH1Function - z01.toH1Function) -
        (z10.toH1Function - z11.toH1Function)) := by rw [hw]; rfl
    rw [e1]; simp only [H1Function.smul_grad, H1Function.sub_grad]
  have hf1L : MemLp (fun y ↦ w.toH1Function.grad y - w0.toH1Function.grad y) 2
      (volume.restrict (cube (0 : Vec d) 0)) :=
    (memLp_pi_iff.2 w.toH1Function.gradMemL2).sub (memLp_pi_iff.2 w0.toH1Function.gradMemL2)
  have hf2L : MemLp (fun y ↦ w0.toH1Function.grad y - shellResponseGrad (fun x ↦
      T0 x *ᵥ shellResponseGrad (fun y ↦ T1 y *ᵥ e) x +
        T1 x *ᵥ shellResponseGrad (fun y ↦ T0 y *ᵥ e) x) y) 2
      (volume.restrict (cube (0 : Vec d) 0)) :=
    (memLp_pi_iff.2 w0.toH1Function.gradMemL2).sub (sodir_memLp_grad _)
  have hsum : (fun y ↦ (1 / 4 : ℝ) • ((z00.grad y - z01.grad y) - (z10.grad y - z11.grad y)) -
      shellResponseGrad (fun x ↦ T0 x *ᵥ shellResponseGrad (fun y ↦ T1 y *ᵥ e) x +
        T1 x *ᵥ shellResponseGrad (fun y ↦ T0 y *ᵥ e) x) y) = fun y ↦
      (w.toH1Function.grad y - w0.toH1Function.grad y) + (w0.toH1Function.grad y -
        shellResponseGrad (fun x ↦ T0 x *ᵥ shellResponseGrad (fun y ↦ T1 y *ᵥ e) x +
          T1 x *ᵥ shellResponseGrad (fun y ↦ T0 y *ᵥ e) x) y) :=
    funext fun y ↦ by rw [← hwg y]; abel
  rw [hsum, sopath_functional_add hf1L hf2L e]
  refine (sobolevNegNorm_add_le _ _ _).trans ((add_le_add (hc.trans (ENNReal.ofReal_le_ofReal ha)) hb).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  linarith

end IntermittentField
