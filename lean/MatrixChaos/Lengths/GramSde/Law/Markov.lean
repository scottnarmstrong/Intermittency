module

public import Mathlib.Probability.IdentDistribIndep
public import Mathlib.Probability.Independence.Basic

/-! # The law of a recursively defined chain depends only on the laws of its noises

`sections/06-pf-brownian.tex:47`. If `Y_{k+1} = F_k(Y_k, ζ_k)` with `ζ_k` independent of a
filtration `𝒢_k` to which `Y_0, …, Y_k` are adapted, then the law of `(Y_0, …, Y_N)` is determined
by the law of `Y_0` and the laws of the `ζ_k` (induction with `IdentDistrib.prodMk`).
-/

public section

open MeasureTheory ProbabilityTheory

namespace MatrixChaos

private theorem markovChain_zero_eq {M Ω : Type*} (Y : ℕ → Ω → M) :
    (fun ω (j : Fin (0 + 1)) => Y j ω) = (fun m (_ : Fin (0 + 1)) => m) ∘ Y 0 := by
  funext ω j
  have : (j : ℕ) = 0 := by omega
  simp

variable {M Z : Type*} [MeasurableSpace M] [MeasurableSpace Z]

/-- **Chains with the same noise laws have the same law.** -/
theorem identDistrib_markovChain {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {𝒢 : ℕ → MeasurableSpace Ω} (h𝒢m : Monotone 𝒢) (h𝒢 : ∀ k, 𝒢 k ≤ mΩ)
    {𝒢' : ℕ → MeasurableSpace Ω'} (h𝒢m' : Monotone 𝒢') (h𝒢' : ∀ k, 𝒢' k ≤ mΩ')
    {Y : ℕ → Ω → M} {Y' : ℕ → Ω' → M} {ζ : ℕ → Ω → Z} {ζ' : ℕ → Ω' → Z} {F : ℕ → M × Z → M}
    (hF : ∀ k, Measurable (F k)) (hY : ∀ k, Measurable[𝒢 k] (Y k))
    (hY' : ∀ k, Measurable[𝒢' k] (Y' k)) (hi : ∀ k, Indep (MeasurableSpace.comap (ζ k) inferInstance) (𝒢 k) P)
    (hi' : ∀ k, Indep (MeasurableSpace.comap (ζ' k) inferInstance) (𝒢' k) P')
    (hs : ∀ k, ∀ᵐ ω ∂P, Y (k + 1) ω = F k (Y k ω, ζ k ω))
    (hs' : ∀ k, ∀ᵐ ω ∂P', Y' (k + 1) ω = F k (Y' k ω, ζ' k ω))
    (h0 : IdentDistrib (Y 0) (Y' 0) P P') (hd : ∀ k, IdentDistrib (ζ k) (ζ' k) P P') (N : ℕ) :
    IdentDistrib (fun ω (j : Fin (N + 1)) => Y j ω) (fun ω (j : Fin (N + 1)) => Y' j ω) P P' := by
  induction N with
  | zero =>
    have hu : Measurable fun m : M => fun _ : Fin (0 + 1) => m :=
      Measurable.of_eval fun _ => measurable_id
    rw [markovChain_zero_eq Y, markovChain_zero_eq Y']; exact h0.comp hu
  | succ N ih =>
    have hV : Measurable[𝒢 N] fun ω (j : Fin (N + 1)) => Y j ω := by
      let := 𝒢 N
      exact Measurable.of_eval fun j : Fin (N + 1) => (hY j).mono (h𝒢m (Nat.lt_succ_iff.1 j.2)) le_rfl
    have hV' : Measurable[𝒢' N] fun ω (j : Fin (N + 1)) => Y' j ω := by
      let := 𝒢' N
      exact Measurable.of_eval fun j : Fin (N + 1) => (hY' j).mono (h𝒢m' (Nat.lt_succ_iff.1 j.2)) le_rfl
    have hind : IndepFun (fun ω (j : Fin (N + 1)) => Y j ω) (ζ N) P :=
      (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left (hi N).symm hV.comap_le)
    have hind' : IndepFun (fun ω (j : Fin (N + 1)) => Y' j ω) (ζ' N) P' :=
      (IndepFun_iff_Indep _ _ _).mpr (indep_of_indep_of_le_left (hi' N).symm hV'.comap_le)
    let G : (Fin (N + 1) → M) × Z → Fin (N + 2) → M := fun p =>
      Fin.snoc p.1 (F N (p.1 (Fin.last N), p.2))
    have hG : Measurable G := by
      refine Measurable.of_eval fun j => ?_
      induction j using Fin.lastCases with
      | last =>
        simp only [G, Fin.snoc_last]
        exact (hF N).comp ((measurable_pi_apply _).comp measurable_fst |>.prodMk measurable_snd)
      | cast j =>
        simp only [G, Fin.snoc_castSucc]
        exact (measurable_pi_apply _).comp measurable_fst
    have key := (ih.prodMk (hd N) hind hind').comp hG
    have e1 : (fun ω (j : Fin (N + 2)) => Y j ω) =ᵐ[P] G ∘ fun ω => ((fun (j : Fin (N + 1)) => Y j ω), ζ N ω) := by
      filter_upwards [hs N] with ω hω
      funext j
      induction j using Fin.lastCases with
      | last => simp [G, hω]
      | cast j => simp [G]
    have e2 : (fun ω (j : Fin (N + 2)) => Y' j ω) =ᵐ[P'] G ∘ fun ω => ((fun (j : Fin (N + 1)) => Y' j ω), ζ' N ω) := by
      filter_upwards [hs' N] with ω hω
      funext j
      induction j using Fin.lastCases with
      | last => simp [G, hω]
      | cast j => simp [G]
    have hm : AEMeasurable (fun ω (j : Fin (N + 2)) => Y j ω) P :=
      (Measurable.of_eval fun j : Fin (N + 2) => (hY j).mono (h𝒢 j) le_rfl).aemeasurable
    have hm' : AEMeasurable (fun ω (j : Fin (N + 2)) => Y' j ω) P' :=
      (Measurable.of_eval fun j : Fin (N + 2) => (hY' j).mono (h𝒢' j) le_rfl).aemeasurable
    exact ((IdentDistrib.of_ae_eq hm e1).trans key).trans (IdentDistrib.of_ae_eq hm' e2).symm

end MatrixChaos
