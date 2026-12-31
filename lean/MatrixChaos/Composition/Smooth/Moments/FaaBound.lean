module

public import MatrixChaos.Composition.Smooth.Moments.Faa

/-! # Norm bound for the Faà di Bruno term

`‖faaTerm a p g‖ ≤ K ‖g‖ (‖p_i‖ + (1 + ∑_{0<m<i} ‖p_m‖)^i)`: the top-order jet `p_i` of the inner map
enters only through the one-block partition, all other partitions involve jets of orders `< i`.
-/

public section

open Finset

namespace MatrixChaos

variable {d : ℕ}

/-- The sizes of the parts add up to `i`. -/
theorem flowJet_sum_partSize {i : ℕ} (c : OrderedFinpartition i) :
    ∑ l, c.partSize l = i := by
  have h := Fintype.card_congr c.equivSigma
  simpa [Fintype.card_sigma] using h

/-- The norms of the jets of orders `0 < m < i` of an array of jets. -/
@[expose] noncomputable def jetLow {i : ℕ} (p : JetArr d i) : ℝ :=
  ∑ m : Fin (i + 1), if 0 < (m : ℕ) ∧ (m : ℕ) < i then ‖p m‖ else 0

theorem jetLow_nonneg {i : ℕ} (p : JetArr d i) : 0 ≤ jetLow p :=
  sum_nonneg fun _ _ => by split_ifs <;> positivity

/-- The product of the norms of the jets along a partition is controlled by the top jet (one-block
partition) or by the lower jets. -/
theorem prod_norm_partSize_le {i : ℕ} (c : OrderedFinpartition i) (p : JetArr d i) :
    ∏ l, ‖p ⟨c.partSize l, Nat.lt_succ_of_le (c.partSize_le l)⟩‖ ≤
      ‖p ⟨i, Nat.lt_succ_self i⟩‖ + (1 + jetLow p) ^ i := by
  have hsum := flowJet_sum_partSize c
  by_cases hex : ∃ l₀, c.partSize l₀ = i
  · obtain ⟨l₀, hl₀⟩ := hex
    have hone : ∀ l ≠ l₀, False := fun l hl => by
      have h1 := Finset.sum_erase_add univ c.partSize (mem_univ l₀)
      have h2 : c.partSize l ≤ ∑ l' ∈ univ.erase l₀, c.partSize l' :=
        Finset.single_le_sum (f := c.partSize) (fun _ _ => Nat.zero_le _)
          (mem_erase.2 ⟨hl, mem_univ _⟩)
      have := c.partSize_pos l
      omega
    rw [Finset.prod_eq_single l₀ (fun l _ hl => (hone l hl).elim) (fun h => absurd (mem_univ _) h)]
    have e : (⟨c.partSize l₀, Nat.lt_succ_of_le (c.partSize_le l₀)⟩ : Fin (i + 1)) =
        ⟨i, Nat.lt_succ_self i⟩ := Fin.ext hl₀
    rw [e]
    exact le_add_of_nonneg_right (pow_nonneg (by linarith [jetLow_nonneg p]) _)
  · push Not at hex
    have hS := jetLow_nonneg p
    have hle : ∀ l, ‖p ⟨c.partSize l, Nat.lt_succ_of_le (c.partSize_le l)⟩‖ ≤ 1 + jetLow p :=
      fun l => by
        have hlt : c.partSize l < i := lt_of_le_of_ne (c.partSize_le l) (hex l)
        have : ‖p ⟨c.partSize l, Nat.lt_succ_of_le (c.partSize_le l)⟩‖ ≤ jetLow p := by
          refine le_of_eq_of_le ?_ (Finset.single_le_sum (f := fun m : Fin (i + 1) =>
            if 0 < (m : ℕ) ∧ (m : ℕ) < i then ‖p m‖ else 0) (fun _ _ => by split_ifs <;> positivity)
            (mem_univ ⟨c.partSize l, Nat.lt_succ_of_le (c.partSize_le l)⟩))
          simp [c.partSize_pos l, hlt]
        linarith
    calc ∏ l, ‖p ⟨c.partSize l, Nat.lt_succ_of_le (c.partSize_le l)⟩‖
        ≤ ∏ _l : Fin c.length, (1 + jetLow p) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => hle l)
      _ = (1 + jetLow p) ^ c.length := by simp
      _ ≤ (1 + jetLow p) ^ i := pow_le_pow_right₀ (by linarith) c.length_le
      _ ≤ _ := le_add_of_nonneg_left (norm_nonneg _)

/-- The Faà di Bruno term is bounded by the norm of the jets of the outer map times the top jet of
the inner map plus a power of the lower jets. -/
theorem norm_faaTerm_le {i : ℕ} (a : Fin i → Fin d) (p g : JetArr d i) :
    ‖faaTerm a p g‖ ≤ (Fintype.card (OrderedFinpartition i) * ((d : ℝ) + 1) ^ i) * ‖g‖ *
      (‖p ⟨i, Nat.lt_succ_self i⟩‖ + (1 + jetLow p) ^ i) := by
  have hcard : ∀ c : OrderedFinpartition i,
      (Fintype.card (Fin c.length → Fin d) : ℝ) ≤ ((d : ℝ) + 1) ^ i := fun c => by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _).trans
      (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]) c.length_le)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ c : OrderedFinpartition i, ‖∑ a' : Fin c.length → Fin d,
        (∏ l : Fin c.length, p ⟨c.partSize l, Nat.lt_succ_of_le (c.partSize_le l)⟩
          (a ∘ c.emb l) (a' l)) • g ⟨c.length, Nat.lt_succ_of_le c.length_le⟩ a'‖
      ≤ ∑ _c : OrderedFinpartition i, ((d : ℝ) + 1) ^ i * ‖g‖ *
          (‖p ⟨i, Nat.lt_succ_self i⟩‖ + (1 + jetLow p) ^ i) := by
        refine sum_le_sum fun c _ => ?_
        have hN := prod_norm_partSize_le c p
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ a' : Fin c.length → Fin d, ‖(∏ l : Fin c.length,
            p ⟨c.partSize l, Nat.lt_succ_of_le (c.partSize_le l)⟩ (a ∘ c.emb l) (a' l)) •
              g ⟨c.length, Nat.lt_succ_of_le c.length_le⟩ a'‖ ≤
            (∏ l : Fin c.length, ‖p ⟨c.partSize l, Nat.lt_succ_of_le (c.partSize_le l)⟩‖) * ‖g‖ :=
          fun a' => by
          rw [norm_smul, Real.norm_eq_abs, abs_prod]
          refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => ?_)
            ((norm_le_pi_norm _ _).trans (norm_le_pi_norm _ _)) (norm_nonneg _)
            (prod_nonneg fun _ _ => norm_nonneg _)
          have h1 : |p ⟨c.partSize l, Nat.lt_succ_of_le (c.partSize_le l)⟩ (a ∘ c.emb l) (a' l)| ≤
              ‖p ⟨c.partSize l, Nat.lt_succ_of_le (c.partSize_le l)⟩ (a ∘ c.emb l)‖ := by
            simpa using PiLp.norm_apply_le (p ⟨c.partSize l, Nat.lt_succ_of_le (c.partSize_le l)⟩
              (a ∘ c.emb l)) (a' l)
          exact h1.trans (norm_le_pi_norm (p ⟨c.partSize l, Nat.lt_succ_of_le (c.partSize_le l)⟩)
              (a ∘ c.emb l))
        refine (sum_le_sum fun a' _ => hterm a').trans ?_
        rw [sum_const, card_univ, nsmul_eq_mul]
        calc (Fintype.card (Fin c.length → Fin d) : ℝ) *
              ((∏ l : Fin c.length, ‖p ⟨c.partSize l, Nat.lt_succ_of_le (c.partSize_le l)⟩‖) * ‖g‖)
            ≤ ((d : ℝ) + 1) ^ i * ((‖p ⟨i, Nat.lt_succ_self i⟩‖ + (1 + jetLow p) ^ i) * ‖g‖) := by
              gcongr
              exact hcard c
          _ = _ := by ring
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

end MatrixChaos
