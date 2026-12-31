module

public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Frozen.Defs.frobNorm
public import Mathlib.Analysis.SpecialFunctions.Exp
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Common.Euler.MomentsQ.Taylor
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-! # Higher moments of discrete Euler products

The moment recursion uses the centred Gaussian symmetry of each increment and its independence
from the product up to the preceding time.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ} {Λ : ℝ≥0} {C₀ : ℝ}

/-- A pointwise bound on the integral in the second variable bounds the joint integral of
a nonnegative function of two independent random variables. -/
theorem integrable_integral_le_of_indepFun
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [IsFiniteMeasure P]
    {X : Ω → α} {Y : Ω → β} (hmX : Measurable X) (hmY : Measurable Y)
    (hind : IndepFun X Y P) {φ : α → β → ℝ} (hmφ : Measurable (Function.uncurry φ))
    (hφ : ∀ x y, 0 ≤ φ x y) {g : α → ℝ} (hmg : Measurable g)
    (hg : Integrable (g ∘ X) P)
    (h : ∀ x, Integrable (φ x ∘ Y) P ∧ (∫ ω, φ x (Y ω) ∂P) ≤ g x) :
    Integrable (fun ω => φ (X ω) (Y ω)) P ∧
      (∫ ω, φ (X ω) (Y ω) ∂P) ≤ ∫ ω, g (X ω) ∂P := by
  let μ := P.map X
  let ν := P.map Y
  have : IsFiniteMeasure μ := P.isFiniteMeasure_map X
  have : IsFiniteMeasure ν := P.isFiniteMeasure_map Y
  have hs (x : α) : Measurable (φ x) := hmφ.comp (measurable_const.prodMk measurable_id)
  have heq (x : α) : ∫ y, φ x y ∂ν = ∫ ω, φ x (Y ω) ∂P :=
    integral_map hmY.aemeasurable (hs x).aestronglyMeasurable
  have hint (x : α) : Integrable (φ x) ν :=
    (integrable_map_measure (hs x).aestronglyMeasurable hmY.aemeasurable).2 (h x).1
  have hg' : Integrable g μ :=
    (integrable_map_measure hmg.aestronglyMeasurable hmX.aemeasurable).2 hg
  have hi : Integrable (Function.uncurry φ) (μ.prod ν) := by
    refine (integrable_prod_iff hmφ.aestronglyMeasurable).2 ⟨.of_forall hint, ?_⟩
    refine hg'.mono' hmφ.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun x => ?_)
    simp only [Function.uncurry, Real.norm_of_nonneg (hφ _ _)]
    rw [Real.norm_of_nonneg (integral_nonneg (hφ x)), heq]
    exact (h x).2
  have hm := hmX.prodMk hmY
  have hmap := hind.map_prod_eq_prod_map_map hmX.aemeasurable hmY.aemeasurable
  change P.map (fun ω => (X ω, Y ω)) = μ.prod ν at hmap
  refine ⟨(integrable_map_measure hmφ.aestronglyMeasurable hm.aemeasurable).1 (hmap ▸ hi), ?_⟩
  change (∫ ω, Function.uncurry φ (X ω, Y ω) ∂P) ≤ (∫ ω, g (X ω) ∂P)
  rw [← integral_map hm.aemeasurable hmφ.aestronglyMeasurable, hmap, integral_prod _ hi,
    ← integral_map hmX.aemeasurable hmg.aestronglyMeasurable]
  exact integral_mono hi.integral_prod_left hg' fun x => (heq x).trans_le (h x).2

private theorem rpow_increment_remainder {q r : ℝ} (hr : 0 ≤ r) :
    ((1 + r) ^ (q - 2) - 1) * r ^ 2 ≤
      (2 : ℝ) ^ max (q - 2) 1 * (r ^ (3 : ℝ) + r ^ (max (q - 2) 1 + 2)) := by
  let p := max (q - 2) 1
  have hp : 1 ≤ p := le_max_right _ _
  have hx := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + r by linarith) (le_max_left (q - 2) 1)
  have h₃ : r ^ (3 : ℝ) = r ^ (3 : ℕ) := by exact Real.rpow_natCast r 3
  by_cases hr₁ : r ≤ 1
  · have hc := (convexOn_rpow hp).2 (x := (1 : ℝ)) (y := 2) zero_le_one (by norm_num)
      (sub_nonneg.mpr hr₁) hr (by ring : 1 - r + r = 1)
    simp only [smul_eq_mul, Real.one_rpow, mul_one] at hc
    rw [show (1 - r : ℝ) + r * 2 = 1 + r by ring] at hc
    have hsmall : (1 + r) ^ (q - 2) - 1 ≤ 2 ^ p * r := by linarith only [hx, hc, hr]
    calc
      _ ≤ (2 ^ p * r) * r ^ 2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
      _ ≤ _ := by
        rw [h₃]
        have hpow : 0 ≤ (2 : ℝ) ^ p * r ^ (p + 2) := by positivity
        linarith only [hpow]
  · have hr' : 1 ≤ r := (lt_of_not_ge hr₁).le
    have hlarge : (1 + r) ^ p ≤ 2 ^ p * r ^ p := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    calc
      _ ≤ (2 ^ p * r ^ p) * r ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hx, hlarge]) (sq_nonneg _)
      _ ≤ _ := by
        rw [mul_assoc, ← Real.rpow_two r, ← Real.rpow_add (by linarith : 0 < r)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg hr _)) (by positivity)

private theorem sym_step_bound {q : ℝ} (hq : 2 ≤ q) (Z D : Matrix (Fin d) (Fin d) ℝ) :
    (frobNorm (Z + D * Z) ^ q + frobNorm (Z - D * Z) ^ q) / 2 ≤
      frobNorm Z ^ q + q * (q - 1) / 2 * frobNorm Z ^ (q - 2) * frobNorm (D * Z) ^ 2 +
      (q * (q - 1) / 2 * 2 ^ max (q - 2) 1) * frobNorm Z ^ q *
        (frobNorm D ^ (3 : ℝ) + frobNorm D ^ (max (q - 2) 1 + 2)) := by
  let z := frobNorm Z
  let r := frobNorm D
  let y := frobNorm (D * Z)
  let A := q * (q - 1) / 2
  have hz : 0 ≤ z := frobNorm_nonneg _
  have hr : 0 ≤ r := frobNorm_nonneg _
  have hy : 0 ≤ y := frobNorm_nonneg _
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hyz : y ≤ r * z := frobNorm_mul_le _ _
  have hsum : z + y ≤ z * (1 + r) := by linarith only [hyz]
  have hpow := Real.rpow_le_rpow (add_nonneg hz hy) hsum (sub_nonneg.mpr hq)
  rw [Real.mul_rpow hz (by positivity)] at hpow
  have hfac : 0 ≤ (1 + r) ^ (q - 2) - 1 := by
    apply sub_nonneg.mpr
    calc
      1 = (1 : ℝ) ^ (q - 2) := (Real.one_rpow _).symm
      _ ≤ _ := Real.rpow_le_rpow zero_le_one (by linarith) (sub_nonneg.mpr hq)
  have hysq : y ^ 2 ≤ r ^ 2 * z ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hy hyz 2
  have hzpow : z ^ (q - 2) * z ^ 2 = z ^ q := by
    rw [← Real.rpow_two, ← Real.rpow_add' hz (by linarith : q - 2 + 2 ≠ 0)]
    rw [show q - 2 + 2 = q by ring]
  refine (frobNorm_rpow_add_sub_le hq Z (D * Z)).trans ?_
  change z ^ q + A * (z + y) ^ (q - 2) * y ^ 2 ≤ _
  calc
    _ ≤ z ^ q + A * (z ^ (q - 2) * (1 + r) ^ (q - 2)) * y ^ 2 := by gcongr
    _ = z ^ q + A * z ^ (q - 2) * y ^ 2 +
        (A * z ^ (q - 2) * ((1 + r) ^ (q - 2) - 1)) * y ^ 2 := by ring
    _ ≤ z ^ q + A * z ^ (q - 2) * y ^ 2 +
        (A * z ^ (q - 2) * ((1 + r) ^ (q - 2) - 1)) * (r ^ 2 * z ^ 2) := by gcongr
    _ = z ^ q + A * z ^ (q - 2) * y ^ 2 +
        A * z ^ q * (((1 + r) ^ (q - 2) - 1) * r ^ 2) := by
      rw [← hzpow]
      ring
    _ ≤ _ := by
      have hh := rpow_increment_remainder (q := q) hr
      change _ ≤ z ^ q + A * z ^ (q - 2) * y ^ 2 +
        (A * 2 ^ max (q - 2) 1) * z ^ q * (r ^ (3 : ℝ) + r ^ (max (q - 2) 1 + 2))
      have h := mul_le_mul_of_nonneg_left hh (mul_nonneg hA (Real.rpow_nonneg hz q))
      linarith only [h]

/-- For a symmetric random matrix, a bound on the symmetrized integrand bounds its integral. -/
theorem integrable_integral_le_of_symmetrized
    {D : Ω → Matrix (Fin d) (Fin d) ℝ} (hD : Measurable D)
    (hsym : IdentDistrib (fun ω => -D ω) D P P)
    {φ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hm : Measurable φ) (hn : ∀ Z, 0 ≤ φ Z)
    {g : Ω → ℝ} (hg : Integrable g P) (hφ : ∀ ω, (φ (D ω) + φ (-D ω)) / 2 ≤ g ω) :
    Integrable (fun ω => φ (D ω)) P ∧ (∫ ω, φ (D ω) ∂P) ≤ ∫ ω, g ω ∂P := by
  have hm' : Measurable (fun ω => φ (-D ω)) := hm.comp hD.neg
  have hmean : Integrable (fun ω => (φ (D ω) + φ (-D ω)) / 2) P := by
    refine hg.mono' (((hm.comp hD).add hm').div_const _).aestronglyMeasurable (.of_forall fun ω => ?_)
    change ‖(φ (D ω) + φ (-D ω)) / 2‖ ≤ _
    rw [Real.norm_of_nonneg (div_nonneg (add_nonneg (hn _) (hn _)) (by norm_num))]
    exact hφ ω
  have hpos : Integrable (fun ω => φ (D ω)) P := by
    refine (hmean.const_mul 2).mono' (hm.comp hD).aestronglyMeasurable (.of_forall fun ω => ?_)
    change ‖φ (D ω)‖ ≤ 2 * ((φ (D ω) + φ (-D ω)) / 2)
    rw [Real.norm_of_nonneg (hn _)]
    linarith only [hn (-D ω)]
  have hid := hsym.comp hm
  have hneg : Integrable (fun ω => φ (-D ω)) P := hid.integrable_iff.mpr hpos
  refine ⟨hpos, ?_⟩
  have hle := integral_mono hmean hg hφ
  rw [integral_div, integral_add hpos hneg,
    show (∫ ω, φ (-D ω) ∂P) = ∫ ω, φ (D ω) ∂P from hid.integral_eq] at hle
  linarith only [hle]

private theorem integral_frobNorm_step_le [IsProbabilityMeasure P]
    {D : Ω → Matrix (Fin d) (Fin d) ℝ} (hD : Measurable D)
    (hsym : IdentDistrib (fun ω => -D ω) D P P)
    {q : ℝ} (hq : 2 ≤ q) (Z : Matrix (Fin d) (Fin d) ℝ)
    (h₂ : Integrable (fun ω => frobNorm (D ω) ^ 2) P)
    (h₃ : Integrable (fun ω => frobNorm (D ω) ^ (3 : ℝ)) P)
    (hp : Integrable (fun ω => frobNorm (D ω) ^ (max (q - 2) 1 + 2)) P) :
    Integrable (fun ω => frobNorm (Z + D ω * Z) ^ q) P ∧
    (∫ ω, frobNorm (Z + D ω * Z) ^ q ∂P) ≤
      frobNorm Z ^ q + q * (q - 1) / 2 * frobNorm Z ^ (q - 2) *
        (∫ ω, frobNorm (D ω * Z) ^ 2 ∂P) +
      (q * (q - 1) / 2 * 2 ^ max (q - 2) 1) * frobNorm Z ^ q *
        ((∫ ω, frobNorm (D ω) ^ (3 : ℝ) ∂P) +
          ∫ ω, frobNorm (D ω) ^ (max (q - 2) 1 + 2) ∂P) := by
  let A := q * (q - 1) / 2
  let z := frobNorm Z
  let K := A * 2 ^ max (q - 2) 1
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hc := (continuous_frobNorm_rpow (d := d) (by linarith : 0 ≤ q)).measurable
  have hmat : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hm : Measurable (fun M : Matrix (Fin d) (Fin d) ℝ => frobNorm (Z + M * Z) ^ q) :=
    hc.comp ((measurable_id.mul_const Z).const_add Z)
  have hi₂ : Integrable (fun ω => frobNorm (D ω * Z) ^ 2) P := by
    have hm₂ : AEStronglyMeasurable (fun ω => frobNorm (D ω * Z) ^ (2 : ℝ)) P :=
      ((continuous_frobNorm_rpow (by norm_num : (0 : ℝ) ≤ 2)).measurable.comp
        (hD.mul_const Z)).aestronglyMeasurable
    simp only [Real.rpow_two] at hm₂
    exact (h₂.mul_const (z ^ 2)).mono' hm₂ (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_mul_le _ _) 2)
  have hi := ((integrable_const (z ^ q)).add (hi₂.const_mul (A * z ^ (q - 2)))).add
    ((h₃.add hp).const_mul (K * z ^ q))
  have hres := integrable_integral_le_of_symmetrized hD hsym hm
    (fun _ => Real.rpow_nonneg (frobNorm_nonneg _) _) hi fun ω => by
      simpa only [neg_mul, ← sub_eq_add_neg, Pi.add_apply, A, z, K] using sym_step_bound hq Z (D ω)
  refine ⟨hres.1, hres.2.trans_eq ?_⟩
  change (∫ ω, z ^ q + A * z ^ (q - 2) * frobNorm (D ω * Z) ^ 2 +
      K * z ^ q * (frobNorm (D ω) ^ (3 : ℝ) + frobNorm (D ω) ^ (max (q - 2) 1 + 2)) ∂P) = _
  rw [integral_add (((integrable_const (z ^ q)).fun_add (hi₂.const_mul (A * z ^ (q - 2)))))
    ((h₃.fun_add hp).const_mul (K * z ^ q)),
    integral_add (integrable_const (z ^ q)) (hi₂.const_mul (A * z ^ (q - 2))),
    integral_const_mul, integral_const_mul, integral_add h₃ hp]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, A, z, K]

namespace IsEulerDriver

private theorem abs_step_size_le {a b Λ : ℝ≥0} (hab : a ≤ b) (hb : b ≤ Λ) {p : ℝ}
    (hp : 3 ≤ p) :
    ((b : ℝ) - a) ^ (p / 2) ≤ (max (Λ : ℝ) 1) ^ (p / 2 - 3 / 2) * ((b : ℝ) - a) ^ (3 / 2 : ℝ) := by
  let δ : ℝ := b - a
  have hδ : 0 ≤ δ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab)
  have hδΛ : δ ≤ max (Λ : ℝ) 1 :=
    (sub_le_self _ a.coe_nonneg).trans ((NNReal.coe_le_coe.mpr hb).trans (le_max_left _ _))
  have he : 0 ≤ p / 2 - 3 / 2 := by linarith
  change δ ^ (p / 2) ≤ _
  calc
    _ = δ ^ (p / 2 - 3 / 2) * δ ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_add' hδ (by linarith : p / 2 - 3 / 2 + 3 / 2 ≠ 0)]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hδ hδΛ he) (by positivity)

private theorem prod_rpow_step (h : IsEulerDriver P Λ C₀ B Sig) {a b : ℝ≥0}
    (hab : a ≤ b) (hb : b ≤ Λ) {π : List ℝ≥0} (hπ : IsPartition a π)
    {q κ m : ℝ} (hq : 2 ≤ q)
    (hsq : ∀ Z : Matrix (Fin d) (Fin d) ℝ,
      (∫ ω, frobNorm ((B b ω - B a ω) * Z) ^ 2 ∂P) ≤
        κ * ((b : ℝ) - a) * frobNorm Z ^ 2)
    (h₃ : Integrable (fun ω => frobNorm (B b ω - B a ω) ^ (3 : ℝ)) P)
    (hp : Integrable (fun ω => frobNorm (B b ω - B a ω) ^ (max (q - 2) 1 + 2)) P)
    (hmom : (∫ ω, frobNorm (B b ω - B a ω) ^ (3 : ℝ) ∂P) +
      (∫ ω, frobNorm (B b ω - B a ω) ^ (max (q - 2) 1 + 2) ∂P) ≤
        m * ((b : ℝ) - a) ^ (3 / 2 : ℝ))
    (hi : Integrable (fun ω => frobNorm (eulerProd B π ω) ^ q) P) :
    Integrable (fun ω => frobNorm (eulerProd B (π ++ [b]) ω) ^ q) P ∧
    (∫ ω, frobNorm (eulerProd B (π ++ [b]) ω) ^ q ∂P) ≤
      (1 + q * (q - 1) / 2 * κ * ((b : ℝ) - a) +
        (q * (q - 1) / 2 * 2 ^ max (q - 2) 1 * m) * ((b : ℝ) - a) ^ (3 / 2 : ℝ)) *
        ∫ ω, frobNorm (eulerProd B π ω) ^ q ∂P := by
  have := h.isProbabilityMeasure
  let A := q * (q - 1) / 2
  let K := A * 2 ^ max (q - 2) 1
  let δ : ℝ := b - a
  let M := 1 + A * κ * δ + (K * m) * δ ^ (3 / 2 : ℝ)
  let D : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω => B b ω - B a ω
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have : MeasurableSub₂ (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (MeasurableSub₂ (Fin d → Fin d → ℝ))
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hmD : Measurable D := (h.measurable b).sub (h.measurable a)
  obtain ⟨_, _, h₂⟩ := integral_frobNorm_rpow_increment_le (Ω := Ω) (d := d) 2 le_rfl C₀
  have hi₂ := (h₂ h hab hb).1
  simp only [Real.rpow_two] at hi₂
  let φ := fun Z W : Matrix (Fin d) (Fin d) ℝ => frobNorm (Z + W * Z) ^ q
  have hc := (continuous_frobNorm_rpow (d := d) (by linarith : 0 ≤ q)).measurable
  have hmφ : Measurable (Function.uncurry φ) :=
    hc.comp (measurable_fst.add (measurable_snd.mul measurable_fst))
  have hstep (Z : Matrix (Fin d) (Fin d) ℝ) :
      Integrable (φ Z ∘ D) P ∧ (∫ ω, φ Z (D ω) ∂P) ≤ M * frobNorm Z ^ q := by
    obtain ⟨hint, hbound⟩ := integral_frobNorm_step_le hmD
      (h.identDistrib_neg_increment (hab.trans hb) hb) hq Z hi₂ h₃ hp
    refine ⟨hint, hbound.trans ?_⟩
    let z := frobNorm Z
    have hz : 0 ≤ z := frobNorm_nonneg Z
    have hzpow : z ^ (q - 2) * z ^ 2 = z ^ q := by
      rw [← Real.rpow_two, ← Real.rpow_add' hz (by linarith : q - 2 + 2 ≠ 0)]
      rw [show q - 2 + 2 = q by ring]
    calc
      _ ≤ z ^ q + A * z ^ (q - 2) * (κ * δ * z ^ 2) +
          K * z ^ q * (m * δ ^ (3 / 2 : ℝ)) := by
        have h₁ := mul_le_mul_of_nonneg_left (hsq Z)
          (mul_nonneg hA (Real.rpow_nonneg hz (q - 2)))
        have h₂' := mul_le_mul_of_nonneg_left hmom
          (show 0 ≤ K * z ^ q from mul_nonneg (mul_nonneg hA (by positivity)) (Real.rpow_nonneg hz _))
        exact add_le_add (add_le_add le_rfl h₁) h₂'
      _ = _ := by
        change _ = (1 + A * κ * δ + K * m * δ ^ (3 / 2 : ℝ)) * z ^ q
        rw [← hzpow]
        ring
  have hres := integrable_integral_le_of_indepFun (measurable_eulerProd B fun u _ => (h.measurable u.2).sub (h.measurable u.1)) hmD
    (h.indepFun_eulerProd_increment hπ hab hb) hmφ
    (fun _ _ => Real.rpow_nonneg (frobNorm_nonneg _) _)
    (hc.const_mul M) (hi.const_mul M) hstep
  rw [integral_const_mul] at hres
  simpa only [φ, D, ← one_add_mul, ← eulerProd_concat B hπ.2.1 b, M, A, K, δ] using hres

private theorem concat_mesh_eq {a b : ℝ≥0} {π : List ℝ≥0} (ha : π.getLast? = some a) :
    mesh (π ++ [b]) = max (mesh π) (b - a) := by
  obtain ⟨l, rfl⟩ := List.getLast?_eq_some_iff.mp ha
  rw [List.append_assoc, List.singleton_append, mesh_append_cons]
  simp only [mesh_cons_cons, mesh_singleton, max_eq_left (zero_le : 0 ≤ b - a)]

private theorem mesh_le_endpoint {a : ℝ≥0} {π : List ℝ≥0} (hπ : IsPartition a π) :
    mesh π ≤ a :=
  mesh_le_iff.mpr fun _ hp => (tsub_le_self).trans
    (hπ.le_of_mem (List.mem_of_mem_tail (List.of_mem_zip hp).2))

/-- The covariance bound gives the general one-step constant `κ = d² C₀`. -/
theorem integral_frobNorm_sq_increment_mul_le (h : IsEulerDriver P Λ C₀ B Sig)
    {a b : ℝ≥0} (hab : a ≤ b) (hb : b ≤ Λ) (Z : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun ω => frobNorm ((B b ω - B a ω) * Z) ^ 2) P ∧
      (∫ ω, frobNorm ((B b ω - B a ω) * Z) ^ 2 ∂P) ≤
        ((d : ℝ) ^ 2 * C₀) * ((b : ℝ) - a) * frobNorm Z ^ 2 := by
  let D := fun ω => B b ω - B a ω
  have hm := (h.hasGaussianLaw_increment (hab.trans hb) hb).aemeasurable
  have htop : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hi (i j : Fin d) : Integrable (fun ω => D ω i j ^ 2) P := by
    simpa only [Real.rpow_two, sq_abs] using
      (h.integral_abs_rpow_increment_le hab hb (by norm_num : (0 : ℝ) ≤ 2) i j).1
  have hi₂ : Integrable (fun ω => frobNorm (D ω) ^ 2) P := by
    simpa only [frobNorm_sq_eq_sum_entries] using
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j)
  have hc : AEStronglyMeasurable (fun ω => frobNorm (D ω * Z) ^ 2) P := by
    have hh : AEStronglyMeasurable (fun ω => frobNorm (D ω * Z) ^ (2 : ℝ)) P :=
      (continuous_frobNorm_rpow (by norm_num : (0 : ℝ) ≤ 2)).measurable.aestronglyMeasurable
        |>.comp_aemeasurable (hm.mul_const Z)
    simpa only [Real.rpow_two] using hh
  have hiZ : Integrable (fun ω => frobNorm (D ω * Z) ^ 2) P :=
    (hi₂.mul_const (frobNorm Z ^ 2)).mono' hc (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
      exact pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_mul_le _ _) 2)
  refine ⟨hiZ, ?_⟩
  change (∫ ω, frobNorm (D ω * Z) ^ 2 ∂P) ≤ _
  calc
    _ ≤ (∫ ω, frobNorm (D ω) ^ 2 ∂P) * frobNorm Z ^ 2 := by
      rw [← integral_mul_const]
      exact integral_mono hiZ (hi₂.mul_const _) fun ω => by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (frobNorm_nonneg _) (frobNorm_mul_le _ _) 2
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      simp_rw [frobNorm_sq_eq_sum_entries]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
      simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]
      calc
        _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, C₀ * ((b : ℝ) - a) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            simp only [pow_two, D]
            exact (le_abs_self _).trans (h.abs_integral_increment_mul_le hab hb i j i j)
        _ = _ := by simp [pow_two, mul_assoc]

/-- For every real `q ≥ 2`, the Euler product has the Step 1 moment bound with the
sharp quadratic coefficient and a mesh error uniform over drivers with the given bounds. -/
theorem integral_frobNorm_rpow_eulerProd_le (q : ℝ) (hq : 2 ≤ q) (C₀ : ℝ) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : Measure Ω} {Λ : ℝ≥0}
      {B : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
      {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ},
      Λ ≤ T → IsEulerDriver P Λ C₀ B Sig → ∀ {κ : ℝ}, 0 ≤ κ →
      (∀ a b : ℝ≥0, a ≤ b → b ≤ Λ → ∀ Z : Matrix (Fin d) (Fin d) ℝ,
        (∫ ω, frobNorm ((B b ω - B a ω) * Z) ^ 2 ∂P) ≤
          κ * ((b : ℝ) - a) * frobNorm Z ^ 2) →
      ∀ π : List ℝ≥0, IsPartition Λ π →
      Integrable (fun ω => frobNorm (eulerProd B π ω) ^ q) P ∧
        (∫ ω, frobNorm (eulerProd B π ω) ^ q ∂P) ≤
          (d : ℝ) ^ (q / 2) * Real.exp (q * (q - 1) / 2 * κ * Λ) *
            (1 + C * Real.sqrt (mesh π : ℝ)) := by
  let p := max (q - 2) 1 + 2
  have hp : 3 ≤ p := by dsimp [p]; linarith [le_max_right (q - 2) 1]
  obtain ⟨C₃, hC₃, H₃⟩ := integral_frobNorm_rpow_increment_le (Ω := Ω) (d := d) 3 (by norm_num) C₀
  obtain ⟨Cp, hCp, Hp⟩ := integral_frobNorm_rpow_increment_le (Ω := Ω) (d := d) p (by linarith) C₀
  let m := C₃ + Cp * (max (T : ℝ) 1) ^ (p / 2 - 3 / 2)
  let A := q * (q - 1) / 2
  let K := A * 2 ^ max (q - 2) 1 * m
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have hm : 0 ≤ m := add_nonneg hC₃ (mul_nonneg hCp (Real.rpow_nonneg (le_max_right _ _ |>.trans' zero_le_one) _))
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hA (by positivity)) hm
  let s := Real.sqrt (max (T : ℝ) 1)
  have hs : 0 < s := Real.sqrt_pos_of_pos (zero_lt_one.trans_le (le_max_right _ _))
  have hT : 0 ≤ (T : ℝ) := T.coe_nonneg
  let C := (Real.exp (K * T * s) - 1) / s
  have hC : 0 ≤ C :=
    div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) hs.le
  refine ⟨C, hC, ?_⟩
  intro P Λ B Sig hΛ h κ _ hsq π hπ
  have := h.isProbabilityMeasure
  let D := (d : ℝ) ^ (q / 2)
  let η := mesh π
  let k := A * κ + K * Real.sqrt (η : ℝ)
  have hD : 0 ≤ D := by positivity
  have bound : ∀ {b : ℝ≥0} {l : List ℝ≥0}, IsPartition b l → b ≤ Λ → mesh l ≤ η →
      Integrable (fun ω => frobNorm (eulerProd B l ω) ^ q) P ∧
        (∫ ω, frobNorm (eulerProd B l ω) ^ q ∂P) ≤ D * Real.exp (k * b) := by
    intro b l hl
    refine IsPartition.induction (motive := fun b l => b ≤ Λ → mesh l ≤ η →
        Integrable (fun ω => frobNorm (eulerProd B l ω) ^ q) P ∧
        (∫ ω, frobNorm (eulerProd B l ω) ^ q ∂P) ≤ D * Real.exp (k * b)) ?_ ?_ hl
    · intro _ _
      simp only [eulerProd_singleton, frobNorm_one_eq, ← Real.rpow_div_two_eq_sqrt q (Nat.cast_nonneg d)]
      exact ⟨integrable_const _, by simp [D]⟩
    · intro a b l hla hab ih hb hmesh
      have hmax : max (mesh l) (b - a) ≤ η := (concat_mesh_eq hla.2.1).symm ▸ hmesh
      have ha := hab.le.trans hb
      obtain ⟨hi, hI⟩ := ih ha ((le_max_left _ _).trans hmax)
      obtain ⟨hi₃, hI₃⟩ := H₃ h hab.le hb
      obtain ⟨hip, hIp⟩ := Hp h hab.le hb
      have hbT := hb.trans hΛ
      have hsum : (∫ ω, frobNorm (B b ω - B a ω) ^ (3 : ℝ) ∂P) +
          (∫ ω, frobNorm (B b ω - B a ω) ^ p ∂P) ≤ m * ((b : ℝ) - a) ^ (3 / 2 : ℝ) := by
        have hIpp := hIp.trans (mul_le_mul_of_nonneg_left (abs_step_size_le hab.le hbT hp) hCp)
        dsimp only [m]
        rw [add_mul, mul_assoc]
        exact add_le_add hI₃ hIpp
      obtain ⟨hint, hprod⟩ := prod_rpow_step h hab.le hb hla hq (hsq a b hab.le hb) hi₃ hip hsum hi
      let δ := (b : ℝ) - a
      have hδ : 0 ≤ δ := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab.le)
      have hdη : δ ≤ (η : ℝ) := by
        change (b : ℝ) - a ≤ _
        rw [← NNReal.coe_sub hab.le]
        exact NNReal.coe_le_coe.mpr ((le_max_right _ _).trans hmax)
      have hd₃ : δ ^ (3 / 2 : ℝ) ≤ δ * Real.sqrt (η : ℝ) := by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          Real.rpow_add' hδ (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdη) hδ
      have hstep : 1 + A * κ * δ + K * δ ^ (3 / 2 : ℝ) ≤ Real.exp (k * δ) := by
        refine le_trans ?_ ((add_comm 1 _).le.trans (Real.add_one_le_exp _))
        dsimp only [k]
        linarith only [mul_le_mul_of_nonneg_left hd₃ hK]
      refine ⟨hint, hprod.trans ?_⟩
      change (1 + A * κ * δ + K * δ ^ (3 / 2 : ℝ)) * _ ≤ _
      calc
        _ ≤ Real.exp (k * δ) * (∫ ω, frobNorm (eulerProd B l ω) ^ q ∂P) :=
          mul_le_mul_of_nonneg_right hstep
            (integral_nonneg fun _ => Real.rpow_nonneg (frobNorm_nonneg _) _)
        _ ≤ Real.exp (k * δ) * (D * Real.exp (k * a)) :=
          mul_le_mul_of_nonneg_left hI (Real.exp_nonneg _)
        _ = _ := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          dsimp [δ]
          ring
  obtain ⟨hi, hv⟩ := bound hπ le_rfl le_rfl
  have hη : Real.sqrt (η : ℝ) ≤ s :=
    Real.sqrt_le_sqrt ((NNReal.coe_le_coe.mpr ((mesh_le_endpoint hπ).trans hΛ)).trans (le_max_left _ _))
  let u := Real.sqrt (η : ℝ) / s
  have hu : 0 ≤ u := div_nonneg (Real.sqrt_nonneg _) hs.le
  have hu' : u ≤ 1 := (div_le_one hs).mpr hη
  have hu_eq : u * s = Real.sqrt (η : ℝ) := div_mul_cancel₀ _ hs.ne'
  have hexp : Real.exp (K * Λ * Real.sqrt (η : ℝ)) ≤ 1 + C * Real.sqrt (η : ℝ) := by
    have hc := convexOn_exp.2 (x := (0 : ℝ)) (y := K * T * s) (Set.mem_univ _)
      (Set.mem_univ _) (sub_nonneg.mpr hu') hu (by ring : 1 - u + u = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
    have hmul : 0 ≤ K * Real.sqrt (η : ℝ) := mul_nonneg hK (Real.sqrt_nonneg _)
    have harg : K * (Λ : ℝ) * Real.sqrt (η : ℝ) ≤ u * (K * T * s) := by
      calc
        _ ≤ K * (T : ℝ) * Real.sqrt (η : ℝ) := by
          have hh := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hΛ) hmul
          linarith only [hh]
        _ = _ := by rw [← hu_eq]; ring
    refine (Real.exp_le_exp.mpr harg).trans (hc.trans_eq ?_)
    dsimp only [C, u]
    ring
  refine ⟨hi, hv.trans ?_⟩
  change D * Real.exp (k * Λ) ≤ D * Real.exp (A * κ * Λ) * _
  rw [show k * (Λ : ℝ) = A * κ * Λ + K * Λ * Real.sqrt (η : ℝ) by dsimp [k]; ring, Real.exp_add,
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hexp (mul_nonneg hD (Real.exp_nonneg _))

end IsEulerDriver
end MatrixChaos
