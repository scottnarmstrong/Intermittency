module

public import Mathlib.Probability.Process.Filtration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MatrixChaos.Common.Euler.MomentsQ.Taylor
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # A discrete moment inequality for martingale differences -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open Finset

namespace MatrixChaos

private theorem abs_rpow_tangent {p : ℝ} (hp : 1 < p) (a x : ℝ) :
    |a| ^ p + p * |a| ^ (p - 2) * a * (x - a) ≤ |x| ^ p := by
  let f : ℝ → ℝ := fun x => |x| ^ p
  have hc : ConvexOn ℝ Set.univ f := by
    have ha : ConvexOn ℝ Set.univ (fun x : ℝ => |x|) := by
      simpa only [show (norm : ℝ → ℝ) = abs from funext Real.norm_eq_abs] using convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))
    have himage : (fun x : ℝ => |x|) '' Set.univ = Set.Ici 0 := by
      ext y
      constructor
      · rintro ⟨z, -, rfl⟩
        exact abs_nonneg z
      · intro hy
        exact ⟨y, Set.mem_univ _, abs_of_nonneg hy⟩
    exact ConvexOn.comp (by rw [himage]; exact convexOn_rpow hp.le) ha
      (fun x hx _ _ hxy => by
        rw [himage] at hx
        exact Real.rpow_le_rpow hx hxy (zero_le_one.trans hp.le))
  have hd : HasDerivAt f (p * |a| ^ (p - 2) * a) a := hasDerivAt_abs_rpow a hp
  rcases lt_trichotomy a x with h | rfl | h
  · have hs := hc.le_slope_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr h)] at hs
    dsimp only [f] at hs
    linarith only [hs]
  · simp
  · have hs := hc.slope_le_of_hasDerivAt (Set.mem_univ _) (Set.mem_univ _) h hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hs
    dsimp only [f] at hs
    rw [show x - a = -(a - x) by ring, mul_neg]
    linarith only [hs]

private theorem abs_rpow_add_le {p : ℝ} (hp : 2 ≤ p) (a b : ℝ) :
    |a + b| ^ p ≤ |a| ^ p + p * |a| ^ (p - 2) * a * b +
      (p * (p - 1) * 2 ^ (p - 2)) * (|a| ^ (p - 2) * b ^ 2 + |b| ^ p) := by
  let M (x : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => x
  have hM (x : ℝ) : frobNorm (M x) = |x| := by
    rw [frobNorm, frob_eq_sum_entries]
    simp only [M, Fin.sum_univ_one, ← sq, Real.sqrt_sq_eq_abs]
  have hs := frobNorm_rpow_add_sub_le hp (M a) (M b)
  change (frobNorm (M (a + b)) ^ p + frobNorm (M (a - b)) ^ p) / 2 ≤ _ at hs
  simp only [hM, sq_abs] at hs
  have ht := abs_rpow_tangent (lt_of_lt_of_le one_lt_two hp) a (a - b)
  rw [show a - b - a = -b by ring, mul_neg] at ht
  have hsum : (|a| + |b|) ^ (p - 2) ≤ 2 ^ (p - 2) * (|a| ^ (p - 2) + |b| ^ (p - 2)) := by
    have aux (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ y) :
        (x + y) ^ (p - 2) ≤ 2 ^ (p - 2) * (x ^ (p - 2) + y ^ (p - 2)) := calc
      _ ≤ (2 * y) ^ (p - 2) := Real.rpow_le_rpow (add_nonneg hx hy) (by linarith)
        (sub_nonneg.mpr hp)
      _ = 2 ^ (p - 2) * y ^ (p - 2) := Real.mul_rpow (by norm_num) hy
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left (Real.rpow_nonneg hx _)
    rcases le_total |a| |b| with h | h
    · exact aux _ _ (abs_nonneg _) (abs_nonneg _) h
    · simpa only [add_comm] using aux _ _ (abs_nonneg _) (abs_nonneg _) h
  have hb : |b| ^ (p - 2) * b ^ 2 = |b| ^ p := by
    rw [← sq_abs b, ← Real.rpow_two, ← Real.rpow_add' (abs_nonneg _)
      (show p - 2 + 2 ≠ 0 by linarith)]
    congr 1
    ring
  have hrem := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsum (show 0 ≤ p * (p - 1) from mul_nonneg (by linarith) (by linarith))) (sq_nonneg b)
  have hrem' : p * (p - 1) * (|a| + |b|) ^ (p - 2) * b ^ 2 ≤
      p * (p - 1) * 2 ^ (p - 2) * (|a| ^ (p - 2) * b ^ 2 + |b| ^ p) := by
    rw [← hb, ← add_mul]
    convert hrem using 1
    ring
  linarith only [hs, ht, hrem']

section Moments

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

omit [IsFiniteMeasure P] in
private theorem memLp_abs_rpow_div {f : Ω → ℝ} {p q : ℝ} (hf : MemLp f (ENNReal.ofReal p) P)
    (hq : 0 < q) :
    MemLp (fun ω => |f ω| ^ q) (ENNReal.ofReal (p / q)) P := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le, ENNReal.ofReal_div_of_pos hq] using
    hf.norm_rpow_div (ENNReal.ofReal q)

private theorem integrable_abs_rpow {f : Ω → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hf : MemLp f (ENNReal.ofReal p) P) : Integrable (fun ω => |f ω| ^ p) P := by
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp] using hf.integrable_norm_rpow'

private theorem integral_mul_condExp_eq {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {w z : Ω → ℝ} (hw : StronglyMeasurable[m] w) (hprod : Integrable (fun ω => w ω * z ω) P)
    (hz : Integrable z P) :
    ∫ ω, w ω * z ω ∂P = ∫ ω, w ω * (P[z | m]) ω ∂P := by
  rw [← integral_condExp (μ := P) (f := fun ω => w ω * z ω) hm]
  exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hw hprod hz)

private theorem mixed_moment {p : ℝ} (hp : 2 ≤ p) {a z : Ω → ℝ}
    (ha : MemLp a (ENNReal.ofReal p) P) (hz : MemLp z (ENNReal.ofReal (p / 2)) P)
    (hz₀ : ∀ ω, 0 ≤ z ω) :
    Integrable (fun ω => |a ω| ^ (p - 2) * z ω) P ∧
      ∫ ω, |a ω| ^ (p - 2) * z ω ∂P ≤
        (∫ ω, |a ω| ^ p ∂P) ^ ((p - 2) / p) * (∫ ω, z ω ^ (p / 2) ∂P) ^ (2 / p) := by
  by_cases he : p = 2
  · subst p
    have hz' : Integrable z P := (by simpa using hz : MemLp z 1 P).integrable le_rfl
    norm_num [hz']
  have hp' : 2 < p := lt_of_le_of_ne hp (Ne.symm he)
  have hc : (p / (p - 2)).HolderConjugate (p / 2) := by
    refine Real.holderConjugate_iff.mpr ⟨(one_lt_div (sub_pos.mpr hp')).2 (by linarith), ?_⟩
    rw [inv_div, inv_div, ← add_div]
    simp [ne_of_gt (by linarith : 0 < p)]
  have hw := memLp_abs_rpow_div ha (sub_pos.mpr hp')
  let := hc.ennrealOfReal
  refine ⟨hw.integrable_mul hz, ?_⟩
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg (a ω)) (p - 2))
    (ae_of_all _ hz₀) hw hz
  have hpow (x : ℝ) : (|x| ^ (p - 2)) ^ (p / (p - 2)) = |x| ^ p := by
    rw [← Real.rpow_mul (abs_nonneg _)]
    congr 1
    field_simp [he]
  simp_rw [hpow, one_div, inv_div] at hh
  exact hh

private theorem integral_linear_eq_zero {p : ℝ} (hp : 2 ≤ p)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {a b : Ω → ℝ}
    (ha : StronglyMeasurable[m] a) (haLp : MemLp a (ENNReal.ofReal p) P)
    (hb : MemLp b (ENNReal.ofReal p) P) (hc : P[b | m] =ᵐ[P] 0) :
    Integrable (fun ω => (|a ω| ^ (p - 2) * a ω) * b ω) P ∧
      ∫ ω, (|a ω| ^ (p - 2) * a ω) * b ω ∂P = 0 := by
  let _ : MeasurableSpace Ω := mΩ
  let w : Ω → ℝ := fun ω => |a ω| ^ (p - 2) * a ω
  have hw : StronglyMeasurable[m] w :=
    ((Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp continuous_abs
      |>.comp_stronglyMeasurable ha).mul ha
  have hwLp : MemLp w (ENNReal.ofReal (p / (p - 1))) P := by
    refine (memLp_abs_rpow_div haLp (q := p - 1) (by linarith)).mono'
      (hw.mono hm).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    change ‖|a ω| ^ (p - 2) * a ω‖ ≤ |a ω| ^ (p - 1)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_add_one' (abs_nonneg _) (by linarith : p - 2 + 1 ≠ 0),
      show p - 2 + 1 = p - 1 by ring]
  have hconj : (p / (p - 1)).HolderConjugate p := by
    exact ((Real.holderConjugate_iff_eq_conjExponent (by linarith : 1 < p)).2 rfl).symm
  let := hconj.ennrealOfReal
  have hprod : Integrable (fun ω => w ω * b ω) P := hwLp.integrable_mul hb
  have hb₁ : Integrable b P := hb.integrable (by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith))
  refine ⟨hprod, (integral_mul_condExp_eq hm hw hprod hb₁).trans ?_⟩
  calc
    _ = ∫ ω, (0 : ℝ) ∂P := integral_congr_ae (hc.mono fun ω hω => by
      change P[b | m] ω = 0 at hω
      rw [hω, mul_zero])
    _ = 0 := integral_zero _ _

private theorem integral_abs_rpow_step {p K : ℝ} (hp : 2 ≤ p)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {a b v : Ω → ℝ}
    (ha : StronglyMeasurable[m] a)
    (haLp : MemLp a (ENNReal.ofReal p) P) (hb : MemLp b (ENNReal.ofReal p) P)
    (hv : MemLp v (ENNReal.ofReal (p / 2)) P) (hv₀ : ∀ ω, 0 ≤ v ω)
    (hc : P[b | m] =ᵐ[P] 0) (h₂ : P[fun ω => b ω ^ 2 | m] ≤ᵐ[P] v)
    (hₚ : P[fun ω => |b ω| ^ p | m] ≤ᵐ[P] fun ω => K * v ω ^ (p / 2)) :
    ∫ ω, |a ω + b ω| ^ p ∂P ≤ (∫ ω, |a ω| ^ p ∂P) +
      (p * (p - 1) * 2 ^ (p - 2)) *
        ((∫ ω, |a ω| ^ p ∂P) ^ ((p - 2) / p) * (∫ ω, v ω ^ (p / 2) ∂P) ^ (2 / p) +
          K * (∫ ω, v ω ^ (p / 2) ∂P)) := by
  let _ : MeasurableSpace Ω := mΩ
  have hp₀ : 0 ≤ p := by linarith
  let T : ℝ := p * (p - 1) * 2 ^ (p - 2)
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg hp₀ (by linarith)) (by positivity)
  have haI := integrable_abs_rpow hp₀ haLp
  have hbI := integrable_abs_rpow hp₀ hb
  have hsumI := integrable_abs_rpow hp₀ (haLp.add hb)
  have hvI : Integrable (fun ω => v ω ^ (p / 2)) P := by
    simpa only [abs_of_nonneg (hv₀ _)] using integrable_abs_rpow (by positivity) hv
  have hb₂ : MemLp (fun ω => b ω ^ 2) (ENNReal.ofReal (p / 2)) P := by
    simpa only [Real.rpow_two, sq_abs] using memLp_abs_rpow_div hb (q := 2) (by norm_num)
  have hb₂I := hb₂.integrable (by rw [← ENNReal.ofReal_one]; gcongr; linarith)
  obtain ⟨hlI, hl⟩ := integral_linear_eq_zero hp hm ha haLp hb hc
  have hquadI := (mixed_moment hp haLp hb₂ (fun ω => sq_nonneg (b ω))).1
  obtain ⟨hvarI, hvar⟩ := mixed_moment hp haLp hv hv₀
  have hquad : ∫ ω, |a ω| ^ (p - 2) * b ω ^ 2 ∂P ≤ ∫ ω, |a ω| ^ (p - 2) * v ω ∂P := by
    have hw : StronglyMeasurable[m] (fun ω => |a ω| ^ (p - 2)) :=
      ((Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp continuous_abs)
        |>.comp_stronglyMeasurable ha
    rw [integral_mul_condExp_eq hm hw hquadI hb₂I]
    refine integral_mono_ae ?_ hvarI (h₂.mono fun ω hω => ?_)
    · exact integrable_condExp.congr (condExp_mul_of_stronglyMeasurable_left hw hquadI hb₂I)
    · exact mul_le_mul_of_nonneg_left hω (Real.rpow_nonneg (abs_nonneg _) _)
  have hpow : ∫ ω, |b ω| ^ p ∂P ≤ K * ∫ ω, v ω ^ (p / 2) ∂P := by
    rw [← integral_const_mul, ← integral_condExp (μ := P) (f := fun ω => |b ω| ^ p) hm]
    exact integral_mono_ae integrable_condExp (hvI.const_mul K) hₚ
  have hstep := integral_mono hsumI ((haI.add (hlI.const_mul p)).add
    ((hquadI.add hbI).const_mul T)) (fun ω => by
      simpa only [Pi.add_apply, ← mul_assoc] using abs_rpow_add_le hp (a ω) (b ω))
  rw [integral_add' (haI.add (hlI.const_mul p)) ((hquadI.add hbI).const_mul T),
    integral_add' haI (hlI.const_mul p), integral_const_mul, hl, mul_zero, add_zero,
    integral_const_mul, integral_add' hquadI hbI] at hstep
  exact hstep.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add (hquad.trans hvar) hpow) hT))

end Moments

-- Close the recurrence at a time attaining the largest moment up to n.
private theorem close_moment_recurrence {r T K : ℝ} (hr : 1 ≤ r) (hT : 0 ≤ T) (hK : 0 ≤ K)
    {M b : ℕ → ℝ} (hM : ∀ j, 0 ≤ M j) (hb : ∀ j, 0 ≤ b j) (hM₀ : M 0 = 0)
    (hstep : ∀ j, M (j + 1) ≤ M j + T * (M j ^ ((r - 1) / r) * b j + K * b j ^ r))
    (n : ℕ) :
    M n ≤ (1 + T * (1 + K)) ^ r * (∑ j ∈ range n, b j) ^ r := by
  let A := ∑ j ∈ range n, b j
  let D := 1 + T * (1 + K)
  have hD : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg hT (by positivity))
  have hA : 0 ≤ A := sum_nonneg fun j _ => hb j
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hnonempty : (range (n + 1)).Nonempty := ⟨0, mem_range.mpr (Nat.zero_lt_succ n)⟩
  let U := (range (n + 1)).sup' hnonempty M
  obtain ⟨k, hk, hUk⟩ : ∃ k ∈ range (n + 1), U = M k := exists_mem_eq_sup' hnonempty M
  have hkn : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  have hMU (j : ℕ) (hj : j ≤ n) : M j ≤ U :=
    le_sup' (f := M) (mem_range.mpr (Nat.lt_succ_of_le hj))
  have hU : 0 ≤ U := hUk ▸ hM k
  let Y := U ^ r⁻¹
  have hY : 0 ≤ Y := Real.rpow_nonneg hU _
  have hUr : Y ^ r = U := Real.rpow_inv_rpow hU hr₀.ne'
  suffices h : Y ≤ D * A by
    calc
      M n ≤ U := hMU n le_rfl
      _ = Y ^ r := hUr.symm
      _ ≤ (D * A) ^ r := Real.rpow_le_rpow hY h hr₀.le
      _ = D ^ r * A ^ r := Real.mul_rpow (zero_le_one.trans hD) hA
  rcases le_or_gt Y A with hYA | hAY
  · exact hYA.trans (le_mul_of_one_le_left hA hD)
  have hY₀ : 0 < Y := hA.trans_lt hAY
  have hbY (j : ℕ) (hj : j < n) : b j ≤ Y :=
    (single_le_sum (f := b) (fun i _ => hb i) (mem_range.mpr hj)).trans hAY.le
  have hYr : Y ^ (r - 1) = U ^ ((r - 1) / r) := by
    dsimp only [Y]
    rw [← Real.rpow_mul hU]
    congr 1
    ring
  have hinc (j : ℕ) (hj : j < k) :
      M (j + 1) ≤ M j + (T * (1 + K) * Y ^ (r - 1)) * b j := by
    have hMj := Real.rpow_le_rpow (hM j) (hMU j (le_trans hj.le hkn)) (by positivity :
      0 ≤ (r - 1) / r)
    rw [← hYr] at hMj
    have hbj : b j ^ r ≤ Y ^ (r - 1) * b j := calc
      _ = b j ^ (r - 1) * b j := by
        rw [← Real.rpow_add_one' (hb j) (by linarith : r - 1 + 1 ≠ 0)]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hb j) (hbY j (lt_of_lt_of_le hj hkn)) (sub_nonneg.mpr hr)) (hb j)
    calc
      _ ≤ M j + T * (M j ^ ((r - 1) / r) * b j + K * b j ^ r) := hstep j
      _ ≤ M j + T * (Y ^ (r - 1) * b j + K * (Y ^ (r - 1) * b j)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right hMj (hb j)) (mul_le_mul_of_nonneg_left hbj hK)) hT)
      _ = _ := by ring
  let L := T * (1 + K) * Y ^ (r - 1)
  have hL : 0 ≤ L := mul_nonneg (mul_nonneg hT (by positivity)) (Real.rpow_nonneg hY _)
  have hsum (l : ℕ) (hl : l ≤ k) : M l ≤ L * ∑ j ∈ range l, b j := by
    induction l with
    | zero => simp [hM₀]
    | succ l ih =>
      rw [sum_range_succ, mul_add]
      exact (hinc l (by omega)).trans (add_le_add (ih (by omega)) le_rfl)
  have hbound : Y ^ r ≤ L * A := by
    rw [hUr, hUk]
    exact (hsum k le_rfl).trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
      (range_mono hkn) (fun j _ _ => hb j)) hL)
  have hre : Y ^ r = Y ^ (r - 1) * Y := by
    rw [← Real.rpow_add_one' hY (by linarith : r - 1 + 1 ≠ 0)]
    congr 1
    ring
  rw [hre] at hbound
  have hcancel : Y ≤ (T * (1 + K)) * A := by
    refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hY₀ (r - 1))
    calc
      _ ≤ L * A := hbound
      _ = _ := by
        dsimp only [L]
        ring
  exact hcancel.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hA)

/-- A discrete martingale moment bound in terms of predictable bounds on the
conditional second and absolute p-th moments of its increments. -/
theorem integral_abs_sum_rpow_le_of_condMoments {p K : ℝ} (hp : 2 ≤ p) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (𝓕 : MeasureTheory.Filtration ℕ ‹MeasurableSpace Ω›) (ξ v : ℕ → Ω → ℝ),
      (∀ j, StronglyMeasurable[𝓕 (j + 1)] (ξ j)) → (∀ j, StronglyMeasurable[𝓕 j] (v j)) →
      (∀ j, MemLp (ξ j) (ENNReal.ofReal p) P) → (∀ j, MemLp (v j) (ENNReal.ofReal (p / 2)) P) →
      (∀ j ω, 0 ≤ v j ω) → (∀ j, P[ξ j | 𝓕 j] =ᵐ[P] 0) →
      (∀ j, P[fun ω => ξ j ω ^ 2 | 𝓕 j] ≤ᵐ[P] v j) →
      (∀ j, P[fun ω => |ξ j ω| ^ p | 𝓕 j] ≤ᵐ[P] fun ω => K * v j ω ^ (p / 2)) →
      ∀ n, ∫ ω, |∑ j ∈ Finset.range n, ξ j ω| ^ p ∂P ≤
        C * (∑ j ∈ Finset.range n, (∫ ω, v j ω ^ (p / 2) ∂P) ^ (2 / p)) ^ (p / 2) := by
  have hp₀ : 0 < p := by linarith
  let T : ℝ := p * (p - 1) * 2 ^ (p - 2)
  have hT : 0 ≤ T := mul_nonneg (mul_nonneg hp₀.le (by linarith)) (by positivity)
  refine ⟨(1 + T * (1 + K)) ^ (p / 2), Real.rpow_nonneg (by positivity) _, ?_⟩
  intro Ω mΩ P _ 𝓕 ξ v hξ hvm hξLp hvLp hv₀ hc h₂ hₚ n
  let S (j : ℕ) (ω : Ω) : ℝ := ∑ i ∈ range j, ξ i ω
  have hSm (j : ℕ) : StronglyMeasurable[𝓕 j] (S j) :=
    (range j).stronglyMeasurable_fun_sum fun i hi =>
      (hξ i).mono (𝓕.mono (Nat.succ_le_of_lt (mem_range.mp hi)))
  have hSLp (j : ℕ) : MemLp (S j) (ENNReal.ofReal p) P :=
    memLp_finsetSum (range j) (fun i _ => hξLp i)
  let M (j : ℕ) := ∫ ω, |S j ω| ^ p ∂P
  let B (j : ℕ) := ∫ ω, v j ω ^ (p / 2) ∂P
  let b (j : ℕ) := B j ^ (2 / p)
  have hM (j : ℕ) : 0 ≤ M j := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hB (j : ℕ) : 0 ≤ B j := integral_nonneg fun ω => Real.rpow_nonneg (hv₀ j ω) _
  have hb (j : ℕ) : 0 ≤ b j := Real.rpow_nonneg (hB j) _
  have hbpow (j : ℕ) : b j ^ (p / 2) = B j := by
    dsimp only [b]
    rw [← Real.rpow_mul (hB j), show 2 / p * (p / 2) = 1 by field_simp, Real.rpow_one]
  have hM₀ : M 0 = 0 := by
    simp [M, S, Real.zero_rpow hp₀.ne']
  have hstep (j : ℕ) :
      M (j + 1) ≤ M j + T * (M j ^ ((p / 2 - 1) / (p / 2)) * b j + K * b j ^ (p / 2)) := by
    rw [hbpow, show (p / 2 - 1) / (p / 2) = (p - 2) / p by ring]
    simpa only [M, S, sum_range_succ, T, b, B] using
      integral_abs_rpow_step hp (𝓕.le j) (hSm j) (hSLp j) (hξLp j) (hvLp j)
        (hv₀ j) (hc j) (h₂ j) (hₚ j)
  exact close_moment_recurrence (by linarith) hT hK hM hb hM₀ hstep n

end MatrixChaos
