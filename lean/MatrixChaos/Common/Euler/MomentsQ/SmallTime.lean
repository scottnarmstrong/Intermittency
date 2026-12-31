module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.TendstoInL2
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Euler.MomentsQ.Product
import MatrixChaos.Common.Euler.MomentsQ.Limit
import MatrixChaos.Common.Euler.MomentsQ.Taylor
import MatrixChaos.Common.Law.Convergence
import Mathlib.Analysis.Matrix.Normed

/-! # Small-time moment estimates for Euler products and their limits -/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ} {Λ : ℝ≥0} {C₀ : ℝ}
  {L : Ω → Matrix (Fin d) (Fin d) ℝ}

private noncomputable def centeredMoment (d : ℕ) (q s : ℝ) (X : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  1 + (frobNorm (X - 1) / s) ^ q

private theorem centeredMoment_nonneg {q s : ℝ} (hs : 0 ≤ s) (X : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ centeredMoment d q s X :=
  add_nonneg zero_le_one (Real.rpow_nonneg (div_nonneg (frobNorm_nonneg _) hs) _)

private theorem centeredMoment_continuous {q s : ℝ} (hq : 0 ≤ q) :
    Continuous (centeredMoment d q s) := by
  have hc : Continuous (fun X : Matrix (Fin d) (Fin d) ℝ => frobNorm X) := by
    simpa only [Real.rpow_one] using continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one
  have hf : Continuous (fun X : Matrix (Fin d) (Fin d) ℝ => frobNorm (X - 1) / s) :=
    (hc.comp (continuous_id.sub continuous_const)).div_const s
  exact continuous_const.add (hf.rpow_const (fun _ => Or.inr hq))

private theorem scaled_rpow_le {q z w H : ℝ} (hq : 2 ≤ q) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (hH : 0 ≤ H) :
    (1 + z) ^ (q - 2) * (1 + H * w) ^ (q - 2) * ((1 + z) * H * w) ^ 2 ≤
      ((2 : ℝ) ^ q * (1 + H) ^ (q - 2) * H ^ 2) * (1 + z ^ q) * (w ^ 2 + w ^ q) := by
  have hz' : (1 + z) ^ q ≤ 2 ^ q * (1 + z ^ q) := by
    rcases le_or_gt z 1 with h | h
    · exact (Real.rpow_le_rpow (by positivity) (show 1 + z ≤ 2 by linarith) (by linarith)).trans
        (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.rpow_nonneg hz _)))
    · have h₁ := Real.rpow_le_rpow (show 0 ≤ 1 + z by positivity)
        (show 1 + z ≤ 2 * z by linarith) (show 0 ≤ q by linarith)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hz] at h₁
      exact h₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  have hw' : (1 + H * w) ^ (q - 2) * w ^ 2 ≤ (1 + H) ^ (q - 2) * (w ^ 2 + w ^ q) := by
    rcases le_or_gt w 1 with h | h
    · have h₁ := Real.rpow_le_rpow (show 0 ≤ 1 + H * w by positivity)
        (show 1 + H * w ≤ 1 + H by nlinarith only [mul_le_mul_of_nonneg_left h hH]) (sub_nonneg.mpr hq)
      exact (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg hw _)) (by positivity))
    · have h₁ := Real.rpow_le_rpow (show 0 ≤ 1 + H * w by positivity)
        (show 1 + H * w ≤ (1 + H) * w by linarith) (sub_nonneg.mpr hq)
      rw [Real.mul_rpow (by positivity) hw] at h₁
      refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans ?_
      rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_add (zero_lt_one.trans h),
        show q - 2 + 2 = q by ring, Real.rpow_two]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
  have he : (1 + z) ^ (q - 2) * (1 + z) ^ 2 = (1 + z) ^ q := by
    rw [← Real.rpow_two, ← Real.rpow_add (by positivity : 0 < 1 + z)]
    rw [show q - 2 + 2 = q by ring]
  calc
    _ = H ^ 2 * (1 + z) ^ q * ((1 + H * w) ^ (q - 2) * w ^ 2) := by rw [← he]; ring
    _ ≤ H ^ 2 * (2 ^ q * (1 + z ^ q)) * ((1 + H) ^ (q - 2) * (w ^ 2 + w ^ q)) := by gcongr
    _ = _ := by ring

private theorem centeredMoment_sym_bound {q s H : ℝ} (hq : 2 ≤ q) (hs : 0 < s) (hH : 0 ≤ H)
    (hd : Real.sqrt d ≤ H) (hHs : s ≤ H) (X D : Matrix (Fin d) (Fin d) ℝ) :
    (centeredMoment d q s ((1 + D) * X) + centeredMoment d q s ((1 - D) * X)) / 2 ≤
      centeredMoment d q s X *
        (1 + (q * (q - 1) / 2 * (2 ^ q * (1 + H) ^ (q - 2) * H ^ 2)) *
          ((frobNorm D / s) ^ 2 + (frobNorm D / s) ^ q)) := by
  let Z := s⁻¹ • (X - 1)
  let Y := s⁻¹ • (D * X)
  let z := frobNorm Z
  let y := frobNorm Y
  let w := frobNorm D / s
  have hz : 0 ≤ z := frobNorm_nonneg _
  have hy : 0 ≤ y := frobNorm_nonneg _
  have hw : 0 ≤ w := div_nonneg (frobNorm_nonneg _) hs.le
  have hs' (A : Matrix (Fin d) (Fin d) ℝ) : frobNorm (s⁻¹ • A) = frobNorm A / s := by
    rw [frobNorm_smul_eq, abs_of_nonneg (inv_nonneg.mpr hs.le), div_eq_inv_mul]
  have hZ : frobNorm (X - 1) = s * z := by
    dsimp only [z, Z]
    rw [hs']
    field_simp [hs.ne']
  have hX : frobNorm X ≤ (1 + z) * H := by
    calc
      _ = frobNorm ((X - 1) + 1) := by rw [sub_add_cancel]
      _ ≤ frobNorm (X - 1) + frobNorm (1 : Matrix (Fin d) (Fin d) ℝ) := frobNorm_add_le _ _
      _ ≤ _ := by
        rw [frobNorm_one_eq, hZ]
        nlinarith only [hd, mul_le_mul_of_nonneg_right hHs hz]
  have hy' : y ≤ (1 + z) * H * w := by
    dsimp only [y, Y, w]
    rw [hs']
    calc
      _ ≤ (frobNorm D * frobNorm X) / s :=
        div_le_div_of_nonneg_right (frobNorm_mul_le _ _) hs.le
      _ ≤ _ := by
        rw [← mul_div_assoc, mul_comm ((1 + z) * H)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hX (frobNorm_nonneg _)) hs.le
  have hzY : z + y ≤ (1 + z) * (1 + H * w) := by linarith only [hy']
  have hTaylor := frobNorm_rpow_add_sub_le hq Z Y
  have hBound : (z + y) ^ (q - 2) * y ^ 2 ≤
      (2 ^ q * (1 + H) ^ (q - 2) * H ^ 2) * (1 + z ^ q) * (w ^ 2 + w ^ q) := by
    refine le_trans ?_ (scaled_rpow_le hq hz hw hH)
    rw [← Real.mul_rpow (by positivity : 0 ≤ 1 + z) (by positivity : 0 ≤ 1 + H * w)]
    exact mul_le_mul (Real.rpow_le_rpow (add_nonneg hz hy) hzY (sub_nonneg.mpr hq))
      (pow_le_pow_left₀ hy hy' 2) (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hadd : Z + Y = s⁻¹ • ((1 + D) * X - 1) := by
    dsimp only [Z, Y]
    rw [← smul_add, add_mul, one_mul]
    abel_nf
  have hsub : Z - Y = s⁻¹ • ((1 - D) * X - 1) := by
    dsimp only [Z, Y]
    rw [← smul_sub, sub_mul, one_mul]
    abel_nf
  rw [hadd, hsub, hs', hs'] at hTaylor
  change _ ≤ z ^ q + q * (q - 1) / 2 * (z + y) ^ (q - 2) * y ^ 2 at hTaylor
  have hcoef : 0 ≤ q * (q - 1) / 2 := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hle := mul_le_mul_of_nonneg_left hBound hcoef
  dsimp only [centeredMoment]
  rw [← hs' (X - 1)]
  change _ ≤ (1 + z ^ q) * _
  linarith only [hTaylor, hle]

private theorem scaled_increment_integral {q C : ℝ} {a b : ℝ≥0} (hq : 2 ≤ q) (hC : 0 ≤ C)
    (hΛ : 0 < Λ) (hab : a ≤ b) (hb : b ≤ Λ)
    (hi : Integrable (fun ω => frobNorm (B b ω - B a ω) ^ q) P)
    (hI : (∫ ω, frobNorm (B b ω - B a ω) ^ q ∂P) ≤ C * ((b : ℝ) - a) ^ (q / 2)) :
    Integrable (fun ω => (frobNorm (B b ω - B a ω) / Real.sqrt (Λ : ℝ)) ^ q) P ∧
      (∫ ω, (frobNorm (B b ω - B a ω) / Real.sqrt (Λ : ℝ)) ^ q ∂P) ≤
        C * (((b : ℝ) - a) / (Λ : ℝ)) := by
  have hΛ' : 0 < (Λ : ℝ) := NNReal.coe_pos.mpr hΛ
  have hs := Real.sqrt_pos_of_pos hΛ'
  have hδ : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  simp_rw [Real.div_rpow (frobNorm_nonneg _) hs.le]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div]
  calc
    _ ≤ (C * ((b : ℝ) - a) ^ (q / 2)) / Real.sqrt (Λ : ℝ) ^ q :=
      div_le_div_of_nonneg_right hI (Real.rpow_nonneg hs.le _)
    _ = C * (((b : ℝ) - a) / (Λ : ℝ)) ^ (q / 2) := by
      rw [Real.div_rpow hδ hΛ'.le, Real.rpow_div_two_eq_sqrt q hΛ'.le, mul_div_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      have hh : ((b : ℝ) - a) / (Λ : ℝ) ≤ 1 :=
        (div_le_one hΛ').mpr ((sub_le_self _ a.coe_nonneg).trans (NNReal.coe_le_coe.mpr hb))
      rw [← Real.rpow_one (((b : ℝ) - a) / (Λ : ℝ))] at ⊢
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' (div_nonneg hδ hΛ'.le) hh zero_le_one (by linarith : 1 ≤ q / 2)

namespace IsEulerDriver

private theorem centered_step (h : IsEulerDriver P Λ C₀ B Sig) {a b : ℝ≥0}
    {π : List ℝ≥0} (hπ : IsPartition a π) (hab : a ≤ b) (hb : b ≤ Λ)
    {q s H A : ℝ} (hq : 2 ≤ q) (hs : 0 < s) (hH : 0 ≤ H) (hd : Real.sqrt d ≤ H)
    (hHs : s ≤ H)
    (hi : Integrable (fun ω => centeredMoment d q s (eulerProd B π ω)) P)
    (hw : Integrable (fun ω => (frobNorm (B b ω - B a ω) / s) ^ 2 +
      (frobNorm (B b ω - B a ω) / s) ^ q) P)
    (hwI : (∫ ω, (frobNorm (B b ω - B a ω) / s) ^ 2 +
      (frobNorm (B b ω - B a ω) / s) ^ q ∂P) ≤ A) :
    Integrable (fun ω => centeredMoment d q s (eulerProd B (π ++ [b]) ω)) P ∧
      (∫ ω, centeredMoment d q s (eulerProd B (π ++ [b]) ω) ∂P) ≤
        (1 + (q * (q - 1) / 2 * (2 ^ q * (1 + H) ^ (q - 2) * H ^ 2)) * A) *
          ∫ ω, centeredMoment d q s (eulerProd B π ω) ∂P := by
  have := h.isProbabilityMeasure
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let D := fun ω => B b ω - B a ω
  let ψ := centeredMoment d q s
  let K := q * (q - 1) / 2 * (2 ^ q * (1 + H) ^ (q - 2) * H ^ 2)
  have hK : 0 ≤ K := mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
    (by positivity)
  have hψ := (centeredMoment_continuous (d := d) (by linarith : 0 ≤ q) (s := s)).measurable
  have hmD : Measurable D := (h.measurable b).sub (h.measurable a)
  let φ := fun X R : Matrix (Fin d) (Fin d) ℝ => ψ ((1 + R) * X)
  have hmφ : Measurable (Function.uncurry φ) :=
    hψ.comp ((measurable_snd.const_add 1).mul measurable_fst)
  have hstep (X : Matrix (Fin d) (Fin d) ℝ) :
      Integrable (φ X ∘ D) P ∧ (∫ ω, φ X (D ω) ∂P) ≤ (1 + K * A) * ψ X := by
    have H₁ := integrable_integral_le_of_symmetrized hmD (h.identDistrib_neg_increment (hab.trans hb) hb)
      (hψ.comp ((measurable_id.const_add 1).mul_const X))
      (fun _ => centeredMoment_nonneg hs.le _)
      (((integrable_const (1 : ℝ)).fun_add (hw.const_mul K)).const_mul (ψ X)) fun ω => by
        simpa only [Function.comp_def, id_eq, ← sub_eq_add_neg] using centeredMoment_sym_bound hq hs hH hd hHs X (D ω)
    refine ⟨H₁.1, H₁.2.trans ?_⟩
    change (∫ ω, ψ X * (1 + K * ((frobNorm (D ω) / s) ^ 2 +
        (frobNorm (D ω) / s) ^ q)) ∂P) ≤ _
    rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) (hw.const_mul K),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul, mul_comm (ψ X)]
    exact mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hwI hK)) (centeredMoment_nonneg hs.le X)
  have hmX : Measurable (eulerProd B π) :=
    measurable_eulerProd B fun u _ => (h.measurable u.2).sub (h.measurable u.1)
  have hres := integrable_integral_le_of_indepFun hmX hmD
    (h.indepFun_eulerProd_increment hπ hab hb) hmφ
    (fun _ _ => centeredMoment_nonneg hs.le _) (hψ.const_mul (1 + K * A))
    (hi.const_mul (1 + K * A)) hstep
  rw [integral_const_mul] at hres
  simpa only [φ, D, ← eulerProd_concat B hπ.2.1 b, K, ψ] using hres

private theorem frobNorm_rpow_eulerProd_sub_one_le (q : ℝ) (hq : 2 ≤ q) (C₀ : ℝ) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : Measure Ω} {Λ : ℝ≥0}
      {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
      {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ},
      Λ ≤ T → IsEulerDriver P Λ C₀ B Sig → ∀ π : List ℝ≥0, IsPartition Λ π →
      Integrable (fun ω => frobNorm (eulerProd B π ω - 1) ^ q) P ∧
        (∫ ω, frobNorm (eulerProd B π ω - 1) ^ q ∂P) ≤ C * (Λ : ℝ) ^ (q / 2) := by
  obtain ⟨C₂, hC₂, H₂⟩ := integral_frobNorm_rpow_increment_le (Ω := Ω) (d := d) 2 le_rfl C₀
  obtain ⟨Cq, hCq, Hq⟩ := integral_frobNorm_rpow_increment_le (Ω := Ω) (d := d) q hq C₀
  let H := Real.sqrt d + Real.sqrt T
  let K := q * (q - 1) / 2 * (2 ^ q * (1 + H) ^ (q - 2) * H ^ 2)
  let M := K * (C₂ + Cq)
  have hH : 0 ≤ H := by positivity
  have hqd : 0 < q := by linarith
  refine ⟨Real.exp M, Real.exp_nonneg _, ?_⟩
  intro P Λ B Sig hT h π hπ
  have := h.isProbabilityMeasure
  by_cases hΛ : Λ = 0
  · subst Λ
    have he : π = [0] := by
      refine IsPartition.induction (motive := fun a l => a = 0 → l = [0]) (fun _ => rfl) ?_ hπ rfl
      rintro a b l _ hab _ rfl
      exact False.elim (not_lt_of_ge zero_le hab)
    subst π
    simp [eulerProd_singleton, frobNorm, frob, Real.zero_rpow hqd.ne']
    positivity
  have hΛp : 0 < Λ := lt_of_le_of_ne zero_le (Ne.symm hΛ)
  let s := Real.sqrt (Λ : ℝ)
  let ψ := centeredMoment d q s
  have hs : 0 < s := Real.sqrt_pos_of_pos (NNReal.coe_pos.mpr hΛp)
  have hHs : s ≤ H := (Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr hT)).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hd : Real.sqrt d ≤ H := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have bound : ∀ {b : ℝ≥0} {l : List ℝ≥0}, IsPartition b l → b ≤ Λ →
      Integrable (fun ω => ψ (eulerProd B l ω)) P ∧
        (∫ ω, ψ (eulerProd B l ω) ∂P) ≤ Real.exp (M * ((b : ℝ) / Λ)) := by
    intro b l hl
    refine IsPartition.induction (motive := fun b l => b ≤ Λ →
        Integrable (fun ω => ψ (eulerProd B l ω)) P ∧
        (∫ ω, ψ (eulerProd B l ω) ∂P) ≤ Real.exp (M * ((b : ℝ) / Λ))) ?_ ?_ hl
    · intro _
      simp [ψ, centeredMoment, frobNorm, frob, Real.zero_rpow hqd.ne']
    · intro a b l hla hab ih hb
      obtain ⟨hi, hI⟩ := ih (hab.le.trans hb)
      obtain ⟨hi₂, hI₂⟩ := H₂ h hab.le hb
      obtain ⟨hiq, hIq⟩ := Hq h hab.le hb
      obtain ⟨hj₂, hJ₂⟩ := scaled_increment_integral le_rfl hC₂ hΛp hab.le hb hi₂ hI₂
      obtain ⟨hjq, hJq⟩ := scaled_increment_integral hq hCq hΛp hab.le hb hiq hIq
      simp only [Real.rpow_two] at hj₂ hJ₂
      let δ := ((b : ℝ) - a) / (Λ : ℝ)
      have hsum : (∫ ω, (frobNorm (B b ω - B a ω) / s) ^ 2 +
          (frobNorm (B b ω - B a ω) / s) ^ q ∂P) ≤ (C₂ + Cq) * δ := by
        rw [integral_add hj₂ hjq, add_mul]
        exact add_le_add hJ₂ hJq
      obtain ⟨hint, hprod⟩ := h.centered_step hla hab.le hb hq hs hH hd hHs hi (hj₂.fun_add hjq) hsum
      refine ⟨hint, hprod.trans ?_⟩
      change (1 + K * ((C₂ + Cq) * δ)) * _ ≤ _
      have hstep : 1 + K * ((C₂ + Cq) * δ) ≤ Real.exp (M * δ) := by
        rw [← mul_assoc, add_comm 1]
        exact Real.add_one_le_exp _
      calc
        _ ≤ Real.exp (M * δ) * (∫ ω, ψ (eulerProd B l ω) ∂P) :=
          mul_le_mul_of_nonneg_right hstep (integral_nonneg fun _ => centeredMoment_nonneg hs.le _)
        _ ≤ Real.exp (M * δ) * Real.exp (M * ((a : ℝ) / Λ)) :=
          mul_le_mul_of_nonneg_left hI (Real.exp_nonneg _)
        _ = _ := by
          rw [← Real.exp_add]
          congr 1
          dsimp [δ]
          ring
  obtain ⟨hi, hI⟩ := bound hπ le_rfl
  have hpow : 0 < s ^ q := Real.rpow_pos_of_pos hs _
  have he (ω : Ω) : frobNorm (eulerProd B π ω - 1) ^ q = s ^ q * (ψ (eulerProd B π ω) - 1) := by
    dsimp only [ψ, centeredMoment]
    rw [add_sub_cancel_left, Real.div_rpow (frobNorm_nonneg _) hs.le]
    field_simp [hpow.ne']
  have hf : Integrable (fun ω => frobNorm (eulerProd B π ω - 1) ^ q) P := by
    simp_rw [he]
    exact (hi.sub (integrable_const _)).const_mul _
  refine ⟨hf, ?_⟩
  have hI' : (∫ ω, ψ (eulerProd B π ω) ∂P) ≤ Real.exp M := by
    simpa only [div_self (NNReal.coe_pos.mpr hΛp).ne', mul_one] using hI
  simp_rw [he]
  rw [integral_const_mul, integral_sub hi (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
    one_mul, Real.rpow_div_two_eq_sqrt q (NNReal.coe_nonneg Λ), mul_comm (Real.exp M)]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ zero_le_one).trans hI') hpow.le

/-- For every `q ≥ 2` the `q`-th moment of the limit's displacement from the identity is
bounded by a constant times `Λ^(q/2)`, uniformly up to a fixed maximum horizon. -/
theorem integral_frobNorm_rpow_limit_sub_one_le (q : ℝ) (hq : 2 ≤ q) (C₀ : ℝ) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : Measure Ω} {Λ : ℝ≥0}
      {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
      {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}
      {L : Ω → Matrix (Fin d) (Fin d) ℝ},
      Λ ≤ T → IsEulerDriver P Λ C₀ B Sig →
      TendstoInL2 P (fun n : ℕ => eulerProd B (uniformPartition Λ (2 ^ n))) atTop L →
      Integrable (fun ω => frobNorm (L ω - 1) ^ q) P ∧
        (∫ ω, frobNorm (L ω - 1) ^ q ∂P) ≤ C * (Λ : ℝ) ^ (q / 2) := by
  obtain ⟨C, hC, HC⟩ := frobNorm_rpow_eulerProd_sub_one_le (Ω := Ω) (d := d) q hq C₀ T
  refine ⟨C, hC, ?_⟩
  intro P Λ B Sig L hΛ h hL
  have := h.isProbabilityMeasure
  obtain ⟨φ, _, hconv⟩ := hL.exists_seq_ae_tendsto
  have hp := continuous_frobNorm_rpow (d := d) (by linarith : 0 ≤ q)
  have hp' : Continuous (fun X : Matrix (Fin d) (Fin d) ℝ => frobNorm (X - 1) ^ q) :=
    hp.comp (continuous_id.sub continuous_const)
  have hb (n : ℕ) : Integrable (fun ω => frobNorm (eulerProd B (uniformPartition Λ (2 ^ n)) ω - 1) ^ q) P ∧
      (∫ ω, frobNorm (eulerProd B (uniformPartition Λ (2 ^ n)) ω - 1) ^ q ∂P) ≤ C * (Λ : ℝ) ^ (q / 2) := by
    by_cases hz : Λ = 0
    · subst Λ
      simp [frobNorm, frob, Real.zero_rpow (show q ≠ 0 by linarith)]
      positivity
    · exact HC hΛ h _ (isPartition_uniformPartition (lt_of_le_of_ne zero_le (Ne.symm hz)) (by positivity))
  exact integrable_integral_le_of_ae_tendsto (fun n => (hb (φ n)).1)
    (fun _ => .of_forall fun _ => Real.rpow_nonneg (frobNorm_nonneg _) _)
    (hp'.measurable.aestronglyMeasurable.comp_aemeasurable hL.aemeasurable)
    (.of_forall fun _ => Real.rpow_nonneg (frobNorm_nonneg _) _)
    (hconv.mono fun _ hw => hp'.continuousAt.tendsto.comp hw) (fun n => (hb (φ n)).2) tendsto_const_nhds

private theorem sq_residual_step (h : IsEulerDriver P Λ C₀ B Sig)
    {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ Λ) {l : List ℝ≥0} (hl : IsPartition a l)
    (hi : Integrable (fun ω => frobNorm (eulerProd B l ω - 1 - (B a ω - B 0 ω)) ^ 2) P)
    (hi' : Integrable (fun ω => frobNorm (eulerProd B l ω - 1) ^ 2) P) :
    Integrable (fun ω => frobNorm (eulerProd B (l ++ [b]) ω - 1 - (B b ω - B 0 ω)) ^ 2) P ∧
      (∫ ω, frobNorm (eulerProd B (l ++ [b]) ω - 1 - (B b ω - B 0 ω)) ^ 2 ∂P) ≤
        (∫ ω, frobNorm (eulerProd B l ω - 1 - (B a ω - B 0 ω)) ^ 2 ∂P) +
        ((d : ℝ) ^ 2 * max C₀ 0) * ((b : ℝ) - a) * (∫ ω, frobNorm (eulerProd B l ω - 1) ^ 2 ∂P) := by
  have := h.isProbabilityMeasure
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  let D := fun ω => B b ω - B a ω
  let X := fun ω => (eulerProd B l ω, B a ω - B 0 ω)
  let κδ := ((d : ℝ) ^ 2 * max C₀ 0) * ((b : ℝ) - a)
  have hD : Measurable D := (h.measurable b).sub (h.measurable a)
  have hmX : Measurable (eulerProd B l) :=
    measurable_eulerProd B fun u _ => (h.measurable u.2).sub (h.measurable u.1)
  have hX : Measurable X := hmX.prodMk ((h.measurable a).sub (h.measurable 0))
  have hind : IndepFun X D P := by
    let past : Ω → Set.Iic a → Matrix (Fin d) (Fin d) ℝ := fun ω t => B t ω - B 0 ω
    let future : Ω → Set.Icc a Λ → Matrix (Fin d) (Fin d) ℝ := fun ω t => B t ω - B a ω
    have hm : Measurable[MeasurableSpace.comap past inferInstance] X :=
      (measurable_eulerProd_past fun _ ht => hl.le_of_mem ht).prodMk
        ((measurable_pi_apply (⟨a, le_rfl⟩ : Set.Iic a)).comp (comap_measurable past))
    have hm' : Measurable[MeasurableSpace.comap future inferInstance] D :=
      (measurable_pi_apply (⟨b, hab, hb⟩ : Set.Icc a Λ)).comp (comap_measurable future)
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right
      (indep_of_indep_of_le_left (h.indepFun_past_future (hab.trans hb)) hm.comap_le) hm'.comap_le
  obtain ⟨_, _, H₂⟩ := integral_frobNorm_rpow_increment_le (Ω := Ω) (d := d) 2 le_rfl C₀
  have hd₂ := (H₂ h hab hb).1
  simp only [Real.rpow_two] at hd₂
  let E := Matrix (Fin d) (Fin d) ℝ
  let φ := fun (x : E × E) (W : E) => frobNorm (x.1 - 1 - x.2 + W * (x.1 - 1)) ^ 2
  let g := fun x : E × E => frobNorm (x.1 - 1 - x.2) ^ 2 + κδ * frobNorm (x.1 - 1) ^ 2
  have hm : Measurable (fun Z : E => frobNorm Z ^ 2) := by
    simpa only [Real.rpow_two] using (continuous_frobNorm_rpow (d := d) (by norm_num : (0 : ℝ) ≤ 2)).measurable
  have hmφ : Measurable (Function.uncurry φ) :=
    hm.comp ((((measurable_fst.fst).sub_const 1).sub measurable_fst.snd).add
      (measurable_snd.mul (measurable_fst.fst.sub_const 1)))
  have hmg : Measurable g :=
    (hm.comp ((measurable_fst.sub_const 1).sub measurable_snd)).add
      ((hm.comp (measurable_fst.sub_const 1)).const_mul κδ)
  have hstep (x : E × E) : Integrable (φ x ∘ D) P ∧ (∫ ω, φ x (D ω) ∂P) ≤ g x := by
    let Z := x.1 - 1 - x.2
    let Y := x.1 - 1
    have hiY : Integrable (fun ω => frobNorm (D ω * Y) ^ 2) P := by
      exact (hd₂.mul_const (frobNorm Y ^ 2)).mono' (hm.comp (hD.mul_const Y)).aestronglyMeasurable
        (.of_forall fun ω => by
          change ‖frobNorm (D ω * Y) ^ 2‖ ≤ frobNorm (D ω) ^ 2 * frobNorm Y ^ 2
          rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
          exact pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_mul_le _ _) 2)
    have hφx : Measurable (φ x) := hm.comp ((measurable_id.mul_const Y).const_add Z)
    have hres := integrable_integral_le_of_symmetrized hD (h.identDistrib_neg_increment (hab.trans hb) hb)
      hφx (fun _ => sq_nonneg _) ((integrable_const (frobNorm Z ^ 2)).fun_add hiY) fun ω => by
        change (frobNorm (Z + D ω * Y) ^ 2 + frobNorm (Z + (-D ω) * Y) ^ 2) / 2 ≤ _
        rw [neg_mul, ← sub_eq_add_neg]
        have ht := frobNorm_rpow_add_sub_le (q := 2) le_rfl Z (D ω * Y)
        norm_num [Real.rpow_two] at ht
        exact ht
    refine ⟨hres.1, hres.2.trans ?_⟩
    change (∫ ω, frobNorm Z ^ 2 + frobNorm (D ω * Y) ^ 2 ∂P) ≤ _
    rw [integral_add (integrable_const _) hiY, integral_const, probReal_univ, smul_eq_mul, one_mul]
    refine add_le_add le_rfl ((h.integral_frobNorm_sq_increment_mul_le hab hb Y).2.trans ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
        (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))) (sq_nonneg _)
  have hres := integrable_integral_le_of_indepFun hX hD hind hmφ (fun _ _ => sq_nonneg _) hmg
    (hi.fun_add (hi'.const_mul κδ)) hstep
  have he (ω : Ω) : φ (X ω) (D ω) = frobNorm (eulerProd B (l ++ [b]) ω - 1 - (B b ω - B 0 ω)) ^ 2 := by
    dsimp only [φ, X, D]
    rw [eulerProd_concat B hl.2.1 b, add_mul, one_mul, mul_sub, mul_one]
    congr 2
    abel
  simp_rw [he] at hres
  have hI := hres.2
  change _ ≤ (∫ ω, frobNorm (eulerProd B l ω - 1 - (B a ω - B 0 ω)) ^ 2 +
      κδ * frobNorm (eulerProd B l ω - 1) ^ 2 ∂P) at hI
  rw [integral_add hi (hi'.const_mul κδ), integral_const_mul] at hI
  exact ⟨hres.1, hI⟩

/-- After subtracting the first-order driver increment, the limit has a second moment of
order `Λ²`, uniformly up to a fixed maximum horizon. -/
theorem integral_frobNorm_sq_limit_sub_one_sub_le (C₀ : ℝ) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : Measure Ω} {Λ : ℝ≥0}
      {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
      {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}
      {L : Ω → Matrix (Fin d) (Fin d) ℝ},
      Λ ≤ T → IsEulerDriver P Λ C₀ B Sig →
      TendstoInL2 P (fun n : ℕ => eulerProd B (uniformPartition Λ (2 ^ n))) atTop L →
      Integrable (fun ω => frobNorm (L ω - 1 - B Λ ω) ^ 2) P ∧
        (∫ ω, frobNorm (L ω - 1 - B Λ ω) ^ 2 ∂P) ≤ C * (Λ : ℝ) ^ 2 := by
  obtain ⟨Cq, hCq, HC⟩ := frobNorm_rpow_eulerProd_sub_one_le (Ω := Ω) (d := d) 2 le_rfl C₀ T
  simp only [Real.rpow_two, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] at HC
  let K := ((d : ℝ) ^ 2 * max C₀ 0) * Cq / 2
  have hK : 0 ≤ K := by positivity
  refine ⟨K, hK, ?_⟩
  intro P Λ B Sig L hΛ h hL
  have := h.isProbabilityMeasure
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  let R := fun t l ω => eulerProd B l ω - 1 - (B t ω - B 0 ω)
  have bound : ∀ {b : ℝ≥0} {l : List ℝ≥0}, IsPartition b l → b ≤ Λ →
      Integrable (fun ω => frobNorm (R b l ω) ^ 2) P ∧
        (∫ ω, frobNorm (R b l ω) ^ 2 ∂P) ≤ K * (b : ℝ) ^ 2 := by
    intro b l hl
    refine IsPartition.induction (motive := fun b l => b ≤ Λ →
        Integrable (fun ω => frobNorm (R b l ω) ^ 2) P ∧
        (∫ ω, frobNorm (R b l ω) ^ 2 ∂P) ≤ K * (b : ℝ) ^ 2) ?_ ?_ hl
    · intro _
      simp [R, frobNorm, frob]
    · intro a b l hla hab ih hb
      obtain ⟨hi, hI⟩ := ih (hab.le.trans hb)
      obtain ⟨hi', hI'⟩ := HC ((hab.le.trans hb).trans hΛ) (h.mono (hab.le.trans hb)) l hla
      obtain ⟨hint, hprod⟩ := h.sq_residual_step hab.le hb hla hi hi'
      refine ⟨hint, hprod.trans ?_⟩
      have hδ : 0 ≤ (b : ℝ) - a := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab.le)
      have hbound := add_le_add hI
        (mul_le_mul_of_nonneg_left hI' (show 0 ≤ (d : ℝ) ^ 2 * max C₀ 0 * ((b : ℝ) - a) by positivity))
      refine hbound.trans ?_
      dsimp only [K]
      have hsq := mul_nonneg (show 0 ≤ (d : ℝ) ^ 2 * max C₀ 0 * Cq / 2 by positivity) (sq_nonneg ((b : ℝ) - a))
      linarith only [hsq]
  obtain ⟨φ, _, hconv⟩ := hL.exists_seq_ae_tendsto
  let A := fun n ω => frobNorm (R Λ (uniformPartition Λ (2 ^ n)) ω) ^ 2
  have hA (n : ℕ) : Integrable (A n) P ∧ (∫ ω, A n ω ∂P) ≤ K * (Λ : ℝ) ^ 2 := by
    by_cases hz : Λ = 0
    · subst Λ
      simp [A, R, frobNorm, frob]
    · exact bound (isPartition_uniformPartition (lt_of_le_of_ne zero_le (Ne.symm hz)) (by positivity)) le_rfl
  have hp : Continuous (fun X : Matrix (Fin d) (Fin d) ℝ => frobNorm X ^ 2) := by
    simpa only [Real.rpow_two] using (continuous_frobNorm_rpow (d := d) (by norm_num : (0 : ℝ) ≤ 2))
  have hg : AEStronglyMeasurable (fun ω => frobNorm (L ω - 1 - B Λ ω) ^ 2) P :=
    hp.measurable.aestronglyMeasurable.comp_aemeasurable
      ((hL.aemeasurable.sub aemeasurable_const).sub (h.measurable Λ).aemeasurable)
  refine integrable_integral_le_of_ae_tendsto (fun n => (hA (φ n)).1)
    (fun _ => .of_forall fun _ => sq_nonneg _) hg (.of_forall fun _ => sq_nonneg _) ?_
    (fun n => (hA (φ n)).2) tendsto_const_nhds
  filter_upwards [hconv, h.zero] with ω hw h0
  have hh : Continuous (fun X : Matrix (Fin d) (Fin d) ℝ => frobNorm (X - 1 - B Λ ω) ^ 2) :=
    hp.comp ((continuous_id.sub continuous_const).sub continuous_const)
  have hh' : Tendsto (fun n => frobNorm (eulerProd B (uniformPartition Λ (2 ^ φ n)) ω - 1 - B Λ ω) ^ 2)
      atTop (𝓝 (frobNorm (L ω - 1 - B Λ ω) ^ 2)) := hh.continuousAt.tendsto.comp hw
  simpa only [A, R, h0, sub_zero] using hh'

end IsEulerDriver
end MatrixChaos
