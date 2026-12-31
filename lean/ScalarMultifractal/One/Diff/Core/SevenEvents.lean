module

public import ScalarMultifractal.One.Diff.Core.CoreFailMoment
import ScalarMultifractal.One.Diff.Core.ShellAbsorb

/-! # The events of an address (Section 14.2, Step 5)

Source: `sections/14b-one.tex:475-490`, display `e.dif4.seven`. If more than `α T/2` super-blocks of an address have no
successful block, then one of the following occurs in more than `α T/14` of them: many density drops, a zero mask, a
large fine derivative, a large coarse derivative, or, for all large `m`, the masked core event or a large fine error at
the viscosity `ν_m`. The far part of Test 2 is contained in the coarse derivatives. -/

public section

open MeasureTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.One.Blocks
open scoped ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.One.Diff.Core

variable {d : ℕ}

/-- The failure of Test 1. -/
@[expose] def freshFail [NeZero d] (M : ABKModel d) (S : Set (EReal × EReal))
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef)
    (Z : Set (VectorMeasure (Vec d) (Mat d))) (β η : ℝ) (J s₀ : ℕ) (r : ℤ) (q ρ : Vec d) :
    Set (ℤ → ShellField d) := {ω | ¬ FreshTest M S μ hμ Z β η J s₀ r q ρ ω}

/-- The cell `(Q_j, R_j)` of the address of `x` is successful. -/
@[expose] def blockSuccess [NeZero d] (M : ABKModel d) (S : Set (EReal × EReal))
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef)
    (Z : Set (VectorMeasure (Vec d) (Mat d))) (β η ε : ℝ) (J s₀ : ℕ) (G : BlockGrid) (j : ℕ) (x : Vec d)
    (ω : ℤ → ShellField d) : Prop :=
  IsSuccessful M S μ hμ Z β η ε J s₀ G.b (G.test j) (cellCentre (G.test j) x) (cellCentre (G.test j - 1) x) ω

/-- One block which is not successful. -/
private theorem exists_block_alternative (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar η ε : ℝ} (hcstar : 0 < cstar)
    (hη : 0 < η) (hε : 0 < ε) (J s₀ : ℕ) (hJ : 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀) :
    ∃ v₀ γ₀ : ℝ, 0 < v₀ ∧ 0 < γ₀ ∧ ∀ v ≤ v₀, ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (S : Set (EReal × EReal)) (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d))
        (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef) (Z : Set (VectorMeasure (Vec d) (Mat d))) (β : ℝ)
        (G : BlockGrid) (t : ℕ) (i : ℤ) (p : Fin d → ℤ), s₀ ≤ G.s₁ → i ≤ G.buf t → ∀ j ∈ G.blocks t,
        ¬ blockSuccess M S μ hμ Z β η ε J s₀ G j (latticePt i p) ω →
        ω ∈ blockEvent G (freshFail M S μ hμ Z β η J s₀) j (latticePt i p) ∨
        ∃ k ∈ G.scales j, (ENNReal.ofReal v < xiLoc M G t k (latticePt i p) ω ∨
            ENNReal.ofReal v < psiLoc γ G t k (latticePt i p) ω) ∨
          ENNReal.ofReal v < xiFine M G t k (latticePt i p) ω ∨ ENNReal.ofReal v < psiFine γ G t k (latticePt i p) ω ∨
          ENNReal.ofReal v < psiCoarse γ G t k (latticePt i p) ω := by
  obtain ⟨tst, γ₁, htst, hγ₁, H₁⟩ := exists_claimB_one d hd hcstar hε
  obtain ⟨v₁, γ₂, hv₁, hγ₂, H₂⟩ := exists_shellTest_of_psi_le d hcstar J s₀ hJ hη
  refine ⟨min v₁ (tst / 4), min γ₁ γ₂, lt_min hv₁ (by have := htst.1; positivity), lt_min hγ₁ hγ₂,
    fun v hv γ M hM hγ ↦ ?_⟩
  simp only [le_min_iff] at hv hγ
  filter_upwards [H₁ γ M hM hγ.1] with ω hω S μ hμ Z β G t i p hsG hi j hj hfail
  set x := latticePt i p
  have hv1 : ENNReal.ofReal v ≤ ENNReal.ofReal v₁ := ENNReal.ofReal_le_ofReal hv.1
  have hv2 : ENNReal.ofReal v ≤ ENNReal.ofReal (tst / 4) := ENNReal.ofReal_le_ofReal hv.2
  by_cases h1 : FreshTest M S μ hμ Z β η J s₀ (G.test j) (cellCentre (G.test j) x) (cellCentre (G.test j - 1) x) ω
  swap
  · exact .inl h1
  refine .inr ?_
  by_cases h2 : ShellTest M η J s₀ (G.test j) (cellCentre (G.test j) x) (cellCentre (G.test j - 1) x) ω
  · -- the error test fails
    have h3 : ∃ k ∈ G.scales j, ∃ m ≥ k, ε < cubeError M m (cellCentre (G.test j) x) k (1 / 32) ω := by
      by_contra! hc
      refine hfail ⟨h1, h2, fun k hk ↦ hc k (Finset.mem_Icc.1 hk) 0 ?_, hc _ ⟨le_rfl, by lia⟩ _ le_rfl⟩
      have h4 := G.test_le_top hj
      have h5 := (Finset.mem_Icc.1 hk).2
      have h6 : G.top t ≤ 0 := by
        have : (0 : ℤ) ≤ t * G.M * G.H := by positivity
        rw [BlockGrid.top]; lia
      have h7 : (0 : ℤ) ≤ G.s₁ * G.H := by positivity
      lia
    obtain ⟨k, hk, m, hm, herr⟩ := h3
    refine ⟨k, hk, ?_⟩
    rcases hω G t i p hi j hj k hk m hm herr with h | h | h | h | h
    · exact .inl (.inl (hv2.trans_lt h))
    · exact .inl (.inr (hv2.trans_lt h))
    · exact .inr (.inl (hv2.trans_lt h))
    · exact .inr (.inr (.inl (hv2.trans_lt h)))
    · exact .inr (.inr (.inr (hv2.trans_lt h)))
  · refine ⟨G.test j + 2, Set.mem_Icc.2 ⟨le_rfl, by lia⟩, ?_⟩
    by_contra! hc
    exact h2 (H₂ γ M hM hγ.2 G hsG t j hj x _ ω (hc.1.2.trans hv1) (hc.2.2.2.trans hv1))

open Classical in
/-- One super-block without a successful block: `M'/4 + 3 M'/8 < M'`. -/
private theorem superblock_alternative [NeZero d] {M : ABKModel d} {γ v : ℝ} {G : BlockGrid} {t : ℕ} {x : Vec d}
    {ω : ℤ → ShellField d} {E : ℕ → Vec d → Set (ℤ → ShellField d)} (hcard : 0 < (G.blocks t).card) {D : ℕ → Prop}
    (h : ∀ j ∈ G.blocks t, D j ∨ ¬ G.Inner j x ∨ ω ∈ E j x ∨
      ∃ k ∈ G.scales j, (ENNReal.ofReal v < xiLoc M G t k x ω ∨ ENNReal.ofReal v < psiLoc γ G t k x ω) ∨
        ENNReal.ofReal v < xiFine M G t k x ω ∨ ENNReal.ofReal v < psiFine γ G t k x ω ∨
        ENNReal.ofReal v < psiCoarse γ G t k x ω) :
    ((G.blocks t).card : ℝ) / 4 < ((G.blocks t).filter D).card ∨ ω ∈ coreFail M γ G v E t x ∨
      (∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < xiFine M G t k x ω) ∨
      (∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < psiFine γ G t k x ω) ∨
      ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < psiCoarse γ G t k x ω := by
  by_contra! hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  simp only [coreFail, Set.mem_union, not_or] at h2
  obtain ⟨h2a, h2b, h2c⟩ := h2
  replace h2a : ((G.blocks t).filter fun j ↦ ¬ G.Inner j x).card ≤ ((G.blocks t).card : ℝ) / 8 := not_lt.1 h2a
  replace h2b : ((G.blocks t).filter fun j ↦ ω ∈ E j x).card ≤ ((G.blocks t).card : ℝ) / 8 := not_lt.1 h2b
  replace h2c : ((G.blocks t).filter fun j ↦ ∃ k ∈ G.scales j, ENNReal.ofReal v < xiLoc M G t k x ω ∨
    ENNReal.ofReal v < psiLoc γ G t k x ω).card ≤ ((G.blocks t).card : ℝ) / 8 := not_lt.1 h2c
  have hsub : G.blocks t ⊆ (G.blocks t).filter D ∪ (((G.blocks t).filter fun j ↦ ¬ G.Inner j x) ∪
      (((G.blocks t).filter fun j ↦ ω ∈ E j x) ∪ (G.blocks t).filter fun j ↦ ∃ k ∈ G.scales j,
        ENNReal.ofReal v < xiLoc M G t k x ω ∨ ENNReal.ofReal v < psiLoc γ G t k x ω)) := fun j hj ↦ by
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases h j hj with h | h | h | ⟨k, hk, h | h | h | h⟩
    · exact .inl ⟨hj, h⟩
    · exact .inr (.inl ⟨hj, h⟩)
    · exact .inr (.inr (.inl ⟨hj, h⟩))
    · exact .inr (.inr (.inr ⟨hj, k, hk, h⟩))
    · exact absurd h (not_lt.2 (h3 j hj k hk))
    · exact absurd h (not_lt.2 (h4 j hj k hk))
    · exact absurd h (not_lt.2 (h5 j hj k hk))
  have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add_right
    ((Finset.card_union_le _ _).trans (add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hle' := (Nat.cast_le (α := ℝ)).2 hle
  push_cast at hle'
  have hpos : (0 : ℝ) < (G.blocks t).card := Nat.cast_pos.2 hcard
  linarith

open Classical in
/-- **The events of an address**, display `e.dif4.seven`. Here `x` is the centre of the cell `I`, `D t j` is the event
that the density drops in the block `j`, and `Miss t` the event that no block of the super-block `t` has the property
(the common mass) which follows from the success of the block for infinitely many `m`. -/
theorem exists_seven_events (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar η ε : ℝ} (hcstar : 0 < cstar)
    (hη : 0 < η) (hε : 0 < ε) (J s₀ : ℕ) (hJ : 45 * Real.sqrt d * J ≤ (3 : ℝ) ^ s₀) :
    ∃ v₀ γ₀ : ℝ, 0 < v₀ ∧ 0 < γ₀ ∧ ∀ v ≤ v₀, ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → γ ≤ γ₀ →
      ∀ ν : ℕ → {u : ℝ // 0 < u}, ∀ᵐ ω ∂M.P.toMeasure, ∀ (S : Set (EReal × EReal))
        (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) (hμ : ∀ ω E, MeasurableSet E → (μ ω E).PosSemidef)
        (Z : Set (VectorMeasure (Vec d) (Mat d))) (β : ℝ) (G : BlockGrid), 1 ≤ G.s₁ → s₀ ≤ G.s₁ → 10 * G.s₁ ≤ G.M →
      ∀ (d₁ T : ℕ) (p : Fin d → ℤ) (α : ℝ) (Miss : ℕ → Prop) (D : ℕ → ℕ → Prop),
      let x := latticePt (G.top T - 2) p
      let Mν := fun m ↦ ({ M with nu := (ν m).1, nu_pos := (ν m).2 } : ABKModel d)
      (∀ t < T, Miss t → ∀ j ∈ G.blocks t, D t j ∨ ¬ G.Inner j x ∨
        ∀ᶠ m in atTop, ¬ blockSuccess (Mν m) S μ hμ Z β η ε J s₀ G j x ω) →
      α * T / 2 < ((Finset.range T).filter Miss).card →
      α * T / 14 < ((Finset.range T).filter fun t ↦
          ((G.blocks t).card : ℝ) / 4 < ((G.blocks t).filter (D t)).card).card ∨
        α * T / 14 < ((Finset.range T).filter fun t ↦ ¬ deepMask G d₁ t x).card ∨
        α * T / 14 < ((Finset.range T).filter fun t ↦
          ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < psiFine γ G t k x ω).card ∨
        α * T / 14 < ((Finset.range T).filter fun t ↦
          ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < psiCoarse γ G t k x ω).card ∨
        ∀ᶠ m in atTop, α * T / 14 < ((Finset.range T).filter fun t ↦ ω ∈ maskedFail G d₁
            (coreFail (Mν m) γ G v (blockEvent G (freshFail (Mν m) S μ hμ Z β η J s₀))) t x).card ∨
          α * T / 14 < ((Finset.range T).filter fun t ↦
            ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < xiFine (Mν m) G t k x ω).card := by
  obtain ⟨v₀, γ₀, hv₀, hγ₀, H⟩ := exists_block_alternative d hd hcstar hη hε J s₀ hJ
  refine ⟨v₀, γ₀, hv₀, hγ₀, fun v hv γ M hM hγ ν ↦ ?_⟩
  have hall : ∀ᵐ ω ∂M.P.toMeasure, ∀ m : ℕ, _ := ae_all_iff.2 fun m ↦
    H v hv γ ({ M with nu := (ν m).1, nu_pos := (ν m).2 } : ABKModel d) hM hγ
  filter_upwards [hall] with ω hω S μ hμ Z β G hs1 hsG hs d₁ T p α Miss D x Mν hmiss hcount
  by_contra! hc
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc
  -- the blocks fail for all large `m`
  have hev : ∀ᶠ m in atTop, ∀ t ∈ Finset.range T, ∀ j ∈ G.blocks t, Miss t → D t j ∨ ¬ G.Inner j x ∨
      ¬ blockSuccess (Mν m) S μ hμ Z β η ε J s₀ G j x ω := by
    refine (Finset.range T).eventually_all.2 fun t ht ↦ (G.blocks t).eventually_all.2 fun j hj ↦ ?_
    by_cases hM' : Miss t
    · rcases hmiss t (Finset.mem_range.1 ht) hM' j hj with h | h | h
      · exact .of_forall fun m _ ↦ .inl h
      · exact .of_forall fun m _ ↦ .inr (.inl h)
      · exact h.mono fun m hm _ ↦ .inr (.inr hm)
    · exact .of_forall fun m h ↦ absurd h hM'
  refine h5 (hev.mono fun m hm ↦ ?_)
  by_contra! hc
  obtain ⟨h6, h7⟩ := hc
  have hbuf (t : ℕ) (ht : t < T) : G.top T - 2 ≤ G.buf t := by
    have h8 := (G.top_strictAnti (by lia)).antitone (show t + 1 ≤ T from ht)
    have h9 := G.top_succ_add_le hs1 t
    lia
  have hsub : (Finset.range T).filter Miss ⊆
      ((Finset.range T).filter fun t ↦ ((G.blocks t).card : ℝ) / 4 < ((G.blocks t).filter (D t)).card) ∪
      (((Finset.range T).filter fun t ↦ ¬ deepMask G d₁ t x) ∪
      (((Finset.range T).filter fun t ↦
        ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < psiFine γ G t k x ω) ∪
      (((Finset.range T).filter fun t ↦
        ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < psiCoarse γ G t k x ω) ∪
      (((Finset.range T).filter fun t ↦ ω ∈ maskedFail G d₁
        (coreFail (Mν m) γ G v (blockEvent G (freshFail (Mν m) S μ hμ Z β η J s₀))) t x) ∪
      (Finset.range T).filter fun t ↦
        ∃ j ∈ G.blocks t, ∃ k ∈ G.scales j, ENNReal.ofReal v < xiFine (Mν m) G t k x ω)))) := fun t ht ↦ by
    obtain ⟨ht, hM'⟩ := Finset.mem_filter.1 ht
    simp only [Finset.mem_union, Finset.mem_filter, ht, true_and]
    have hcard : 0 < (G.blocks t).card := by rw [G.card_blocks]; lia
    have h8 := superblock_alternative (M := Mν m) (γ := γ) (v := v) (x := x) (ω := ω)
      (E := blockEvent G (freshFail (Mν m) S μ hμ Z β η J s₀)) hcard (D := D t) fun j hj ↦ by
        rcases hm t ht j hj hM' with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (hω m S μ hμ Z β G t _ p hsG (hbuf t (Finset.mem_range.1 ht)) j hj h))
    by_cases hmask : deepMask G d₁ t x
    · rcases h8 with h | h | h | h | h
      · exact .inl h
      · exact .inr (.inr (.inr (.inr (.inl ⟨hmask, h⟩))))
      · exact .inr (.inr (.inr (.inr (.inr h))))
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inl hmask)
  have hle := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add_right
    ((Finset.card_union_le _ _).trans (add_le_add_right ((Finset.card_union_le _ _).trans (add_le_add_right
      ((Finset.card_union_le _ _).trans (add_le_add_right (Finset.card_union_le _ _) _)) _)) _)) _))
  have hle' := (Nat.cast_le (α := ℝ)).2 hle
  push_cast at hle'
  have hα : 0 ≤ α * T := by
    have := (Nat.cast_nonneg (α := ℝ) _).trans h1
    linarith
  linarith

end ScalarMultifractal.One.Diff.Core
