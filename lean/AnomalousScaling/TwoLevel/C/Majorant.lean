module

public import AnomalousScaling.Root.Algebra.Calculus
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The expansion of the grandchild variable

AZ proof of Theorem 9.2(c) (`09-two-levels.tex:586-592`): the expansion of
`Y' = (a√γ + Y^♯ + K Y^♭ χ)(Y₁ + 𝔇) + C_δ (a√γ 𝔇 + 𝔇'(Y^♭(Y₁ + 𝔇) + 𝔇))`, where
`χ = e + 2e²` is a polynomial in the error `e` of the grandchild. The factors `Y₁`, `𝔇`, `𝔇'` have
rate at most one and `Y^♭`, `Y^♯`, `e` rate zero, so the products have rate at most two. All
factors are bounded at one order `4q`, and the product is bounded at the order `q`.
-/

public section

open MeasureTheory AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

/-- An index of the sixteenth power of an expansion repeats any given index sixteen times, so the
bounds on the sixteenth power bound the rate and the degree of each index. -/
theorem two_c_index_of_power {Ω Atom ι : Type*} {m : MeasurableSpace Ω} [Countable ι]
    {μ : @Measure Ω m} {outside : MeasurableSpace Ω} {ce : Ω → ℝ≥0∞}
    {err : Atom × ℕ → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞} (E : Expansion ι μ outside ce err Y) (n : ℕ)
    (i : ι) : ∃ j : Expansion.PowerIndex ι n,
      ((E.power n).index j).rate = (n + 1) * (E.index i).rate ∧
        ((E.power n).index j).factors.length = (n + 1) * (E.index i).factors.length := by
  induction n with
  | zero =>
    refine ⟨i, ?_, ?_⟩
    · change (E.index i).rate = (0 + 1) * (E.index i).rate
      rw [Nat.zero_add, one_mul]
    · change (E.index i).factors.length = (0 + 1) * (E.index i).factors.length
      rw [Nat.zero_add, one_mul]
  | succ n ih =>
    obtain ⟨j, hr, hl⟩ := ih
    refine ⟨(j, i), ?_, ?_⟩
    · change ((E.power n).index j).rate + (E.index i).rate = _
      rw [hr, Nat.succ_mul (n + 1)]
    · change (((E.power n).index j).factors ++ (E.index i).factors).length = _
      rw [List.length_append, hl, Nat.succ_mul (n + 1)]

/-- The expansion of the grandchild variable: rate at most two, degree at most `2δ_A + δ_f + 6`,
and norm of order `s²` at the order `q` from factors of orders `s` or one at the order `4q`. -/
theorem two_c_majorant {Ω Atom : Type*} {ι₁ ι₂ ι₃ ι₄ ι₅ ι₆ : Type} {m : MeasurableSpace Ω}
    [Countable ι₁] [Countable ι₂] [Countable ι₃] [Countable ι₄] [Countable ι₅] [Countable ι₆]
    {μ : @Measure Ω m} [IsProbabilityMeasure μ] {outside : MeasurableSpace Ω} (hout : outside ≤ m)
    {ce : Ω → ℝ≥0∞} {err : Atom × ℕ → Ω → ℝ≥0∞} {Y₁ DD DD' Yf Ys e : Ω → ℝ≥0∞}
    (E₁ : Expansion ι₁ μ outside ce err Y₁) (ED : Expansion ι₂ μ outside ce err DD)
    (E' : Expansion ι₃ μ outside ce err DD') (Ef : Expansion ι₄ μ outside ce err Yf)
    (Es : Expansion ι₅ μ outside ce err Ys) (Ee : Expansion ι₆ μ outside ce err e)
    {δA δf D : ℕ} (hD : 2 * δA + δf + 6 ≤ D)
    (h₁ : ∀ i, (E₁.index i).Admissible δA 1) (hDD : ∀ i, (ED.index i).Admissible δA 1)
    (h' : ∀ i, (E'.index i).Admissible δA 1) (hf : ∀ i, (Ef.index i).Admissible δf 0)
    (hs : ∀ i, (Es.index i).Admissible δf 0) (he : ∀ i, (Ee.index i).Admissible 3 0)
    (CX : ℝ) (rad : ℕ → ℝ≥0∞) {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤)
    {a K Cδ A F G s : ℝ} (ha : 0 ≤ a) (hK : 0 ≤ K) (hCδ : 0 ≤ Cδ) (hA : 0 ≤ A) (hF : 0 ≤ F)
    (hG : 0 ≤ G) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) {t : ℝ} (ht : t ≤ s) (ht0 : 0 ≤ t)
    (n₁ : E₁.norm CX rad (4 * q) ≤ ENNReal.ofReal (A * s))
    (nD : ED.norm CX rad (4 * q) ≤ ENNReal.ofReal (A * s))
    (n' : E'.norm CX rad (4 * q) ≤ ENNReal.ofReal (A * s))
    (nf : Ef.norm CX rad (4 * q) ≤ ENNReal.ofReal F)
    (ns : Es.norm CX rad (4 * q) ≤ ENNReal.ofReal (F * s))
    (ne : Ee.norm CX rad (4 * (2 * q)) ≤ ENNReal.ofReal (G * s))
    (ne' : Ee.norm CX rad (4 * q) ≤ ENNReal.ofReal (G * s)) :
    ∃ (ι : Type) (_ : Countable ι)
      (E : Expansion ι μ outside ce err (fun ω ↦
        (ENNReal.ofReal (a * t) + Ys ω + ENNReal.ofReal K * (Yf ω * (e ω + 2 * (e ω * e ω)))) *
            (Y₁ ω + DD ω) +
          ENNReal.ofReal Cδ *
            (ENNReal.ofReal (a * t) * DD ω + DD' ω * (Yf ω * (Y₁ ω + DD ω) + DD ω)))),
      (∀ i, (E.index i).Admissible D 2) ∧
        E.norm CX rad q ≤ ENNReal.ofReal
          ((2 * A * (a + F + K * F * (G + 2 * G ^ 2)) +
            Cδ * (a * A + A * (2 * A * F + A))) * s ^ 2) := by
  have h2q : 1 ≤ 2 * q := hq.trans (le_mul_of_one_le_left (zero_le) one_le_two)
  have h2qt : 2 * q ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hqt
  have h4 : 2 * (2 * q) = 4 * q := by rw [← mul_assoc]; norm_num
  have le2 : 2 * q ≤ 4 * q := by gcongr; norm_num
  -- the constant term, the cubic polynomial `χ` and the sum `Y₁ + 𝔇`
  let Ec : Expansion Unit μ outside ce err (fun _ ↦ ENNReal.ofReal (a * t)) :=
    Expansion.ofOutside measurable_const
  let Eee := Ee.mul Ee le_rfl le_rfl
  let Eχ := Ee.add (Eee.mulOutside (Z := fun _ ↦ (2 : ℝ≥0∞)) measurable_const)
  let Efχ := (Ef.mul Eχ le_rfl le_rfl).mulOutside (Z := fun _ ↦ ENNReal.ofReal K) measurable_const
  let EM := (Ec.add Es).add Efχ
  let EZ := E₁.add ED
  let EU := (Ef.mul EZ le_rfl le_rfl).add ED
  let ET := (ED.mulOutside (Z := fun _ ↦ ENNReal.ofReal (a * t)) measurable_const).add
    (E'.mul EU le_rfl le_rfl)
  let E := (EM.mul EZ le_rfl le_rfl).add
    (ET.mulOutside (Z := fun _ ↦ ENNReal.ofReal Cδ) measurable_const)
  refine ⟨_, inferInstance, E, ?_, ?_⟩
  · -- degrees and rates
    have mulA : ∀ {Y Z : Ω → ℝ≥0∞} {κ₁ κ₂ : Type _} [Countable κ₁] [Countable κ₂]
        (P : Expansion κ₁ μ outside ce err Y) (Q : Expansion κ₂ μ outside ce err Z)
        {d₁ d₂ r₁ r₂ : ℕ}, (∀ i, (P.index i).Admissible d₁ r₁) →
        (∀ i, (Q.index i).Admissible d₂ r₂) →
        ∀ k, ((P.mul Q le_rfl le_rfl).index k).Admissible (d₁ + d₂) (r₁ + r₂) :=
      fun P Q _ _ _ _ hP hQ k ↦ P.admissible_mul Q le_rfl le_rfl
        (add_le_add (hP k.1).1 (hQ k.2).1) (add_le_add (hP k.1).2.1 (hQ k.2).2.1)
        (hP k.1).2.2 (hQ k.2).2.2
    have mono : ∀ {j : PureIndex Atom} {d₁ d₂ r₁ r₂ : ℕ}, j.Admissible d₁ r₁ → d₁ ≤ d₂ → r₁ ≤ r₂ →
        j.Admissible d₂ r₂ := fun h hd hr ↦ ⟨h.1.trans hd, h.2.1.trans hr, h.2.2⟩
    have hc : ∀ i, (Ec.index i).Admissible 0 0 := fun _ ↦
      ⟨le_rfl, le_rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
    have hχ : ∀ i, (Eχ.index i).Admissible 6 0 :=
      Ee.admissible_add _ (fun i ↦ mono (he i) (by omega) le_rfl) (mulA Ee Ee he he)
    have hfχ : ∀ i, (Efχ.index i).Admissible (δf + 6) 0 := mulA Ef Eχ hf hχ
    have hM : ∀ i, (EM.index i).Admissible (δf + 6) 0 :=
      (Ec.add Es).admissible_add Efχ
        (Ec.admissible_add Es (fun i ↦ mono (hc i) (by omega) le_rfl)
          (fun i ↦ mono (hs i) (by omega) le_rfl)) hfχ
    have hZ : ∀ i, (EZ.index i).Admissible δA 1 := E₁.admissible_add ED h₁ hDD
    have hU : ∀ i, (EU.index i).Admissible (δf + δA) 1 :=
      (Ef.mul EZ le_rfl le_rfl).admissible_add ED
        (fun i ↦ mono (mulA Ef EZ hf hZ i) le_rfl (by omega))
        (fun i ↦ mono (hDD i) (by omega) le_rfl)
    have hT : ∀ i, (ET.index i).Admissible D 2 :=
      (ED.mulOutside (Z := fun _ ↦ ENNReal.ofReal (a * t)) measurable_const).admissible_add
        (E'.mul EU le_rfl le_rfl) (fun i ↦ mono (hDD i) (by omega) (by omega))
        (fun i ↦ mono (mulA E' EU h' hU i) (by omega) le_rfl)
    exact (EM.mul EZ le_rfl le_rfl).admissible_add _
      (fun i ↦ mono (mulA EM EZ hM hZ i) (by omega) (by omega)) hT
  -- norms
  have mulN : ∀ {Y Z : Ω → ℝ≥0∞} {κ₁ κ₂ : Type _} [Countable κ₁] [Countable κ₂]
      (P : Expansion κ₁ μ outside ce err Y) (Q : Expansion κ₂ μ outside ce err Z)
      (r : ℝ≥0∞), 1 ≤ r → r ≠ ⊤ → ∀ {x y : ℝ}, 0 ≤ x → P.norm CX rad (2 * r) ≤ ENNReal.ofReal x →
      Q.norm CX rad (2 * r) ≤ ENNReal.ofReal y →
      (P.mul Q le_rfl le_rfl).norm CX rad r ≤ ENNReal.ofReal (x * y) :=
    fun P Q r hr hrt _ _ hx hP hQ ↦ (P.norm_mul_le Q le_rfl le_rfl hout CX rad hr hrt).trans
      ((mul_le_mul' hP hQ).trans_eq (ENNReal.ofReal_mul hx).symm)
  have addN : ∀ {Y Z : Ω → ℝ≥0∞} {κ₁ κ₂ : Type _} [Countable κ₁] [Countable κ₂]
      (P : Expansion κ₁ μ outside ce err Y) (Q : Expansion κ₂ μ outside ce err Z)
      (r : ℝ≥0∞) {x y : ℝ}, 0 ≤ x → 0 ≤ y → P.norm CX rad r ≤ ENNReal.ofReal x →
      Q.norm CX rad r ≤ ENNReal.ofReal y →
      (P.add Q).norm CX rad r ≤ ENNReal.ofReal (x + y) :=
    fun P Q r _ _ hx hy hP hQ ↦ by
      rw [P.norm_add Q, ENNReal.ofReal_add hx hy]
      exact add_le_add hP hQ
  have constN : ∀ {Y : Ω → ℝ≥0∞} {κ : Type _} [Countable κ] (P : Expansion κ μ outside ce err Y)
      (r : ℝ≥0∞) {c x : ℝ}, 0 ≤ c → P.norm CX rad r ≤ ENNReal.ofReal x →
      (P.mulOutside (Z := fun _ ↦ ENNReal.ofReal c) measurable_const).norm CX rad r ≤
        ENNReal.ofReal (c * x) :=
    fun P r _ _ hc hP ↦ (P.norm_mulOutside_const_le hout _ CX rad r).trans
      ((mul_le_mul' le_rfl hP).trans_eq (ENNReal.ofReal_mul hc).symm)
  have mon : ∀ {Y : Ω → ℝ≥0∞} {κ : Type _} [Countable κ] (P : Expansion κ μ outside ce err Y)
      {r r' : ℝ≥0∞} {x : ℝ≥0∞}, r ≤ r' → P.norm CX rad r' ≤ x → P.norm CX rad r ≤ x :=
    fun P _ _ _ hr h ↦ (P.norm_mono CX rad hr).trans h
  have has : 0 ≤ a * s := mul_nonneg ha hs0
  have hAs : 0 ≤ A * s := mul_nonneg hA hs0
  have hFs : 0 ≤ F * s := mul_nonneg hF hs0
  have hGs : 0 ≤ G * s := mul_nonneg hG hs0
  -- `χ` at the order `4q`
  have nee : Eee.norm CX rad (4 * q) ≤ ENNReal.ofReal (G * s * (G * s)) := by
    have h : 2 * (4 * q) = 4 * (2 * q) := mul_left_comm ..
    exact mulN Ee Ee (4 * q) (h2q.trans le2) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hqt) hGs
      (h ▸ ne) (h ▸ ne)
  have nχ : Eχ.norm CX rad (4 * q) ≤ ENNReal.ofReal ((G + 2 * G ^ 2) * s) := by
    have h2 := constN Eee (4 * q) (c := 2) zero_le_two nee
    rw [ENNReal.ofReal_ofNat] at h2
    refine (addN Ee _ _ hGs (by positivity) ne' h2).trans (ENNReal.ofReal_le_ofReal ?_)
    have h := mul_nonneg (mul_nonneg (sq_nonneg G) hs0) (sub_nonneg.2 hs1)
    linear_combination 2 * h
  have hχ0 : 0 ≤ G + 2 * G ^ 2 := by positivity
  -- the factor `M` at the order `2q`
  have nfχ : Efχ.norm CX rad (2 * q) ≤ ENNReal.ofReal (K * (F * ((G + 2 * G ^ 2) * s))) :=
    constN _ _ hK (mulN Ef Eχ (2 * q) h2q h2qt hF (h4 ▸ nf) (h4 ▸ nχ))
  have nc : Ec.norm CX rad (2 * q) ≤ ENNReal.ofReal (a * s) := by
    rw [show Ec.norm CX rad (2 * q) = _ from Expansion.norm_ofOutside _ _ _ _,
      eLpNorm_const _ (zero_lt_one.trans_le h2q).ne' (IsProbabilityMeasure.ne_zero μ),
      measure_univ, ENNReal.one_rpow, mul_one, enorm_eq_self]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ht ha)
  have nM : EM.norm CX rad (2 * q) ≤
      ENNReal.ofReal ((a + F + K * F * (G + 2 * G ^ 2)) * s) := by
    refine (addN _ _ _ (add_nonneg has hFs) (by positivity)
      (addN _ _ _ has hFs nc (mon Es le2 ns)) nfχ).trans_eq (congrArg _ (by ring))
  have nZ : EZ.norm CX rad (4 * q) ≤ ENNReal.ofReal (2 * A * s) :=
    (addN _ _ _ hAs hAs n₁ nD).trans_eq (congrArg _ (by ring))
  have hM0 : 0 ≤ (a + F + K * F * (G + 2 * G ^ 2)) * s := by positivity
  have n1 := mulN EM EZ q hq hqt hM0 nM (mon EZ le2 nZ)
  -- the factor `U` at the order `2q`
  have nU : EU.norm CX rad (2 * q) ≤ ENNReal.ofReal ((2 * A * F + A) * s) := by
    have h := mulN Ef EZ (2 * q) h2q h2qt hF (h4 ▸ nf) (h4 ▸ nZ)
    refine (addN _ _ _ (by positivity) hAs h (mon ED le2 nD)).trans_eq (congrArg _ (by ring))
  have hqle : q ≤ 4 * q := le_mul_of_one_le_left (zero_le) (by norm_num)
  have n2 := constN ED q (c := a * t) (mul_nonneg ha ht0) (mon ED hqle nD)
  have n3 := mulN E' EU q hq hqt hAs (mon E' le2 n') nU
  have nT : ET.norm CX rad q ≤ ENNReal.ofReal ((a * A + A * (2 * A * F + A)) * s ^ 2) := by
    refine (addN _ _ _ (mul_nonneg (mul_nonneg ha ht0) hAs) (by positivity) n2 n3).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht ha) hAs
    linear_combination h
  refine (addN _ _ _ (by positivity) (by positivity) n1 (constN ET q hCδ nT)).trans_eq
    (congrArg _ (by ring))

end AnomalousScaling.TwoLevel
