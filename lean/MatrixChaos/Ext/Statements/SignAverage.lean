module

public import MatrixChaos.Ext.Statements.ListComposition
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-! # The mixed second variation in two signs

Step 3 of the proof of Lemma 3.5: averaging over two signs with the weight `s₀ s₁` removes the identity and
every first-order increment, and keeps from the second-order field only the pair of the two marked factors.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MatrixChaos

/-- The value `±1` of a sign; `true` is the sign `+`. -/
@[expose] def signValue (s : Bool) : ℝ := if s then 1 else -1

/-- The sign carried by the factor `k`: `s₀` at `i₀`, `s₁` at `i₁` and `+` elsewhere. -/
@[expose] def markedSign {n : ℕ} (i₀ i₁ : Fin n) (s₀ s₁ : Bool) (k : Fin n) : Bool :=
  if k = i₀ then s₀ else if k = i₁ then s₁ else true

theorem markedSign_eq_true_or {n : ℕ} (i₀ i₁ : Fin n) (s₀ s₁ : Bool) (k : Fin n) :
    markedSign i₀ i₁ s₀ s₁ k = true ∨ k = i₀ ∨ k = i₁ := by
  by_cases h0 : k = i₀
  · exact Or.inr (Or.inl h0)
  by_cases h1 : k = i₁
  · exact Or.inr (Or.inr h1)
  · simp [markedSign, h0, h1]

/-- The composition `Φ 0 ∘ ⋯ ∘ Φ (n-1)` in which the factors `i₀` and `i₁` carry the signs `s₀`, `s₁`. -/
@[expose] def markedComp {E : Type*} {n : ℕ} (Φ : Fin n → Bool → E → E) (i₀ i₁ : Fin n)
    (s₀ s₁ : Bool) : E → E :=
  listComp (fun k => Φ k (markedSign i₀ i₁ s₀ s₁ k)) (List.finRange n)

/-- The mixed second variation `¼ ∑ s₀ s₁ U^{s₀,s₁}` of the composition in the factors `i₀`, `i₁`. -/
@[expose] noncomputable def mixedVariation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    (Φ : Fin n → Bool → E → E) (i₀ i₁ : Fin n) (x : E) : E :=
  (1 / 4 : ℝ) • ∑ s₀ : Bool, ∑ s₁ : Bool,
    (signValue s₀ * signValue s₁) • markedComp Φ i₀ i₁ s₀ s₁ x

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {i₀ i₁ : Fin n}

private noncomputable def avg (h : Bool → Bool → E) : E :=
  (1 / 4 : ℝ) • ∑ s₀ : Bool, ∑ s₁ : Bool, (signValue s₀ * signValue s₁) • h s₀ s₁

private theorem avg_add (g h : Bool → Bool → E) :
    avg (fun s₀ s₁ => g s₀ s₁ + h s₀ s₁) = avg g + avg h := by
  simp only [avg, smul_add, Finset.sum_add_distrib]

private theorem avg_sub (g h : Bool → Bool → E) :
    avg (fun s₀ s₁ => g s₀ s₁ - h s₀ s₁) = avg g - avg h := by
  simp only [avg, smul_sub, Finset.sum_sub_distrib]

private theorem avg_smul (c : ℝ) (h : Bool → Bool → E) :
    avg (fun s₀ s₁ => c • h s₀ s₁) = c • avg h := by
  simp only [avg, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  module

private theorem avg_const (v : E) : avg (fun _ _ => v) = 0 := by
  simp [avg, signValue]

private theorem avg_marked (hi : i₀ ≠ i₁) (k : Fin n) (f : Bool → E) :
    avg (fun s₀ s₁ => f (markedSign i₀ i₁ s₀ s₁ k)) = 0 := by
  by_cases h0 : k = i₀
  · simp [avg, signValue, markedSign, h0]
  by_cases h1 : k = i₁
  · simp only [avg, signValue, markedSign, h1, hi.symm, Fintype.sum_bool]
    simp only [ite_true, ite_false, Bool.false_eq_true]
    module
  · simpa [markedSign, h0, h1] using avg_const (f true)

private theorem avg_marked_sum (hi : i₀ ≠ i₁) (l : List (Fin n)) (f : Fin n → Bool → E) :
    avg (fun s₀ s₁ => (l.map fun k => f k (markedSign i₀ i₁ s₀ s₁ k)).sum) = 0 := by
  induction l with
  | nil => simpa using avg_const (0 : E)
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [avg_add, ih, avg_marked hi, add_zero]

private theorem avg_pair {a b k m : Fin n} (hab : a < b) (hi : a = i₀ ∧ b = i₁ ∨ a = i₁ ∧ b = i₀)
    (hkm : k < m) (v : E) :
    avg (fun s₀ s₁ => (signValue (markedSign i₀ i₁ s₀ s₁ k) * signValue (markedSign i₀ i₁ s₀ s₁ m)) • v)
      = if k = a ∧ m = b then v else 0 := by
  have key (p q : Bool → Bool → ℝ) (c : ℝ)
      (h : (1 / 4 : ℝ) * ∑ s₀ : Bool, ∑ s₁ : Bool, signValue s₀ * signValue s₁ * (p s₀ s₁ * q s₀ s₁) = c) :
      avg (fun s₀ s₁ => (p s₀ s₁ * q s₀ s₁) • v) = c • v := by
    rw [← h]
    simp only [avg, Fintype.sum_bool]
    module
  rw [key _ _ (if k = a ∧ m = b then 1 else 0) ?_]
  · split_ifs <;> simp
  rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · by_cases h1 : k = a <;> by_cases h2 : m = b <;> by_cases h3 : k = b <;> by_cases h4 : m = a <;>
      first
        | (exfalso; omega)
        | (simp [markedSign, signValue, *, hab.ne, hab.ne']; try norm_num)

variable {Ω : Type*} [MeasurableSpace Ω] {c₀ : ℝ} {ψ : Fin n → Ω → E → E} {a b : Fin n}

omit [MeasurableSpace Ω] in
private theorem avg_firstField (hab : a < b) (hi : a = i₀ ∧ b = i₁ ∨ a = i₁ ∧ b = i₀) (k : Fin n)
    (l : List (Fin n)) (hl : ∀ m ∈ l, k < m) (hn : l.Nodup) (ω : Ω) (x : E) :
    avg (fun s₀ s₁ => (signValue (markedSign i₀ i₁ s₀ s₁ k) * c₀) • fderiv ℝ (ψ k ω) x
        (firstField (fun m => signValue (markedSign i₀ i₁ s₀ s₁ m)) c₀ ψ l ω x))
      = if k = a ∧ b ∈ l then c₀ ^ 2 • fderiv ℝ (ψ a ω) x (ψ b ω x) else 0 := by
  induction l with
  | nil => simpa [firstField] using avg_const (0 : E)
  | cons m l ih =>
    have e (s₀ s₁ : Bool) : (signValue (markedSign i₀ i₁ s₀ s₁ k) * c₀) • fderiv ℝ (ψ k ω) x
        (firstField (fun m => signValue (markedSign i₀ i₁ s₀ s₁ m)) c₀ ψ (m :: l) ω x)
        = (signValue (markedSign i₀ i₁ s₀ s₁ k) * signValue (markedSign i₀ i₁ s₀ s₁ m))
            • (c₀ ^ 2 • fderiv ℝ (ψ k ω) x (ψ m ω x))
          + (signValue (markedSign i₀ i₁ s₀ s₁ k) * c₀) • fderiv ℝ (ψ k ω) x
            (firstField (fun m => signValue (markedSign i₀ i₁ s₀ s₁ m)) c₀ ψ l ω x) := by
      simp only [firstField, List.map_cons, List.sum_cons, map_add, map_smul]
      module
    simp only [e]
    rw [avg_add, avg_pair hab hi (hl m List.mem_cons_self),
      ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) hn.of_cons]
    have hm : m ∉ l := (List.nodup_cons.1 hn).1
    by_cases h1 : k = a
    · subst h1
      by_cases h2 : m = b
      · subst h2; simp [hm]
      · simp [h2, Ne.symm h2]
    · simp [h1]

omit [MeasurableSpace Ω] in
private theorem avg_secondField (hab : a < b) (hi : a = i₀ ∧ b = i₁ ∨ a = i₁ ∧ b = i₀)
    (l : List (Fin n)) (hl : l.Pairwise (· < ·)) (ω : Ω) (x : E) :
    avg (fun s₀ s₁ =>
        secondField (fun m => signValue (markedSign i₀ i₁ s₀ s₁ m)) c₀ ψ l ω x)
      = if a ∈ l ∧ b ∈ l then c₀ ^ 2 • fderiv ℝ (ψ a ω) x (ψ b ω x) else 0 := by
  induction l with
  | nil => simpa [secondField] using avg_const (0 : E)
  | cons k l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    simp only [secondField]
    rw [avg_add, ih h2, avg_firstField hab hi k l h1 (h2.imp fun h => h.ne)]
    by_cases hka : a = k
    · subst hka
      have : a ∉ l := fun h => lt_irrefl _ (h1 a h)
      simp [this, hab.ne']
    · by_cases hkb : b = k
      · subst hkb
        have : a ∉ l := fun h => lt_asymm hab (h1 a h)
        simp [this, hab.ne, hab.ne']
      · simp [hka, hkb, Ne.symm hka]

/-- **The mixed second variation of a composition** in `L^p(P; C^0(K))`, for maps of a finite-dimensional
space (Lemma 3.5 (i)). Here `a < b` are the two marked indices `i₀`, `i₁` in increasing order. -/
theorem smallField_mixedVariation [FiniteDimensional ℝ E] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Set E} (hD : IsOpen D) (hDb : Bornology.IsBounded D) (hab : a < b)
    (hi : a = i₀ ∧ b = i₁ ∨ a = i₁ ∧ b = i₀) {Φ : Fin n → ℝ → Bool → Ω → E → E}
    (hΦ : ∀ k s, (s = true ∨ k = i₀ ∨ k = i₁) → ∀ ε ∈ Ioc (0 : ℝ) 1, IsRandomSelfMap D (Φ k ε s))
    (hψ : ∀ k, IsC1RandomField P D (ψ k))
    (hexp : ∀ k s, (s = true ∨ k = i₀ ∨ k = i₁) → ∀ K ⊆ D, IsCompact K → ∀ p : ℝ, 1 ≤ p →
      FirstOrderExpansion P K p (signValue s) c₀ (ψ k) (fun ε => Φ k ε s) ∨
        SecondOrderExpansion P D K p (signValue s) c₀ (ψ k) (fun ε => Φ k ε s))
    {K : Set E} (hKD : K ⊆ D) (hK : IsCompact K) {p : ℝ} (hp : 1 ≤ p) :
    SmallField P K p fun ε ω x => (ε ^ 2)⁻¹ • mixedVariation (fun k s => Φ k ε s ω) i₀ i₁ x
      - c₀ ^ 2 • fderiv ℝ (ψ a ω) x (ψ b ω x) := by
  have hne : i₀ ≠ i₁ := by
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hab.ne, hab.ne']
  have hs := markedSign_eq_true_or i₀ i₁
  have h (s₀ s₁ : Bool) := smallField_listComp_second (P := P) (c₀ := c₀) (ψ := ψ)
    (σ := fun k => signValue (markedSign i₀ i₁ s₀ s₁ k))
    (Φ := fun k ε => Φ k ε (markedSign i₀ i₁ s₀ s₁ k)) hD hDb hψ
    (by filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with ε hε k using hΦ k _ (hs s₀ s₁ k) ε hε)
    (fun k => hexp k _ (hs s₀ s₁ k)) (List.finRange n) hKD hK hp
  refine ((SmallField.sum Finset.univ hp fun s₀ _ => SmallField.sum Finset.univ hp fun s₁ _ =>
    (h s₀ s₁).const_smul hp (signValue s₀ * signValue s₁)).const_smul hp (1 / 4)).congr hp
      (Eventually.of_forall fun ε ω x _ => ?_)
  change _ = avg (fun s₀ s₁ => (ε ^ 2)⁻¹ • (markedComp (fun k s => Φ k ε s ω) i₀ i₁ s₀ s₁ x - x
    - ((List.finRange n).map fun m => Φ m ε (markedSign i₀ i₁ s₀ s₁ m) ω x - x).sum)
    - secondField (fun k => signValue (markedSign i₀ i₁ s₀ s₁ k)) c₀ ψ (List.finRange n) ω x)
  rw [avg_sub, avg_smul, avg_sub, avg_sub, avg_const,
    avg_marked_sum hne _ (fun m s => Φ m ε s ω x - x),
    avg_secondField hab hi _ (List.pairwise_lt_finRange n)]
  simp only [List.mem_finRange, and_self, ite_true, sub_zero]
  rfl

end MatrixChaos
